-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import EllipticCoverage.M2PlanarCubicDet.BezoutCount
public import EllipticCoverage.M2PlanarBucketUncond.SymmetricHensel

@[expose] public section

/-!
# Good primes and the unconditional planar bucket bound

This file closes the residue-class and good-prime selection leaves of the
planar cubic bucket problem.  We prove:

* the mod-`p` curve has at most `2 * p` points,
* every finite set of integral curve points is bounded by `2 * p` times the
  nonsingular same-class bucket bound,
* a dyadic Bertrand pigeonhole lemma producing a prime above a Leibniz
  threshold and below a prescribed power of two times the threshold,
* and the final power-saving assembly at `E = 30`.

The final theorem `bucket_card_le_power_saving` exposes the elementary
analytic inputs (`T` above the Leibniz threshold, `B < T ^ N`, and
`T ≤ C_H * X ^ (7667 / 16020)`) and returns the explicit constant
`748 * 2 ^ N * C_H`.
-/

namespace EllipticCoverage.M2PlanarBucketUncond

open Polynomial Finset
open EllipticCoverage.M2PlanarBucketB
open scoped BigOperators

noncomputable section

set_option linter.style.haveILetI false

/-- Casting equality in `ZMod p` gives divisibility by `p` in `ℤ`. -/
private lemma dvd_sub_of_zmod_eq {p : ℕ} {u v : ℤ}
    (h : (u : ZMod p) = (v : ZMod p)) : (p : ℤ) ∣ u - v := by
  have hm : u ≡ v [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  rw [Int.modEq_iff_dvd] at hm
  have hneg : (p : ℤ) ∣ -(v - u) := dvd_neg.mpr hm
  rwa [show -(v - u) = u - v by ring] at hneg

/-- The mod-`p` planar cubic has at most `2 * p` points when `p ∤ d`. -/
theorem card_mod_p_curve_le (p : ℕ) [Fact p.Prime] [NeZero p] (_hp : p.Prime) (d a b : ℤ)
    (hpd : ¬ (p : ℤ) ∣ d) :
    (Finset.univ.filter (fun q : ZMod p × ZMod p =>
      q.1 ^ 3 - (d : ZMod p) * q.2 ^ 2 + (a : ZMod p) * q.1 + (b : ZMod p) = 0)).card
      ≤ 2 * p := by
  classical
  let T : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun q : ZMod p × ZMod p =>
      q.1 ^ 3 - (d : ZMod p) * q.2 ^ 2 + (a : ZMod p) * q.1 + (b : ZMod p) = 0)
  have hd : (d : ZMod p) ≠ 0 := by
    intro h
    exact hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  have h1 : T.card ≤ 2 * (T.image Prod.fst).card :=
    EllipticCoverage.M2PlanarCubicDet.card_points_le_two_mul_card_image
      (d : ZMod p) (a : ZMod p) (b : ZMod p) hd T
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have h2 : (T.image Prod.fst).card ≤ p := by
    have hle : (T.image Prod.fst).card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [ZMod.card] using hle
  change T.card ≤ 2 * p
  calc T.card ≤ 2 * (T.image Prod.fst).card := h1
    _ ≤ 2 * p := Nat.mul_le_mul_left 2 h2

/-- Any finite set of integral curve points is bounded by the number of
mod-`p` classes times the nonsingular same-class bucket bound. -/
theorem bucket_card_le_of_good_prime
    (p : ℕ) (hp : p.Prime) (d a b : ℤ) (E : ℕ)
    (hE : 2 ≤ E) (hd : d ≠ 0)
    (hpd : ¬ (p : ℤ) ∣ d)
    (hbad : ¬ (p : ℤ) ∣ 2 * d * (4 * a ^ 3 + 27 * b ^ 2))
    (S : Finset (ℤ × ℤ))
    (hF : ∀ q : ℤ × ℤ, q ∈ S → q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0)
    (H : ℚ) (hH : 1 ≤ H)
    (hcoord : ∀ q : ℤ × ℤ, q ∈ S → |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H)
    (hsmall : (Nat.factorial (Fintype.card (BasisBIdx E)) : ℚ) *
        H ^ (∑ j : BasisBIdx E, basisBDeg j) <
      (p : ℚ) ^ (Fintype.card (BasisBIdx E) *
        (Fintype.card (BasisBIdx E) - 1) / 2)) :
    S.card ≤ (2 * p) * (2 * (2 * (3 * E + 2) + 3)) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let cls : ℤ × ℤ → ZMod p × ZMod p := fun q => ((q.1 : ZMod p), (q.2 : ZMod p))
  let T : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun c : ZMod p × ZMod p =>
      c.1 ^ 3 - (d : ZMod p) * c.2 ^ 2 + (a : ZMod p) * c.1 + (b : ZMod p) = 0)
  let I : Finset (ZMod p × ZMod p) := S.image cls
  have hI_sub : I ⊆ T := by
    intro c hc
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hq : q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0 := hF q hqS
    have hz : ((q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b : ℤ) : ZMod p) = 0 := by
      rw [hq]; simp
    simpa [cls] using hz
  have hTle : T.card ≤ 2 * p := card_mod_p_curve_le p hp d a b hpd
  have hIcard : I.card ≤ 2 * p := le_trans (Finset.card_le_card hI_sub) hTle
  have hfiber : ∀ c ∈ I,
      (S.filter (fun q : ℤ × ℤ => cls q = c)).card ≤ 2 * (2 * (3 * E + 2) + 3) := by
    intro c hc
    let x0 : ℤ := (c.1.val : ℤ)
    let w0 : ℤ := (c.2.val : ℤ)
    have hx0 : (x0 : ZMod p) = c.1 := by
      simp only [x0]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hw0 : (w0 : ZMod p) = c.2 := by
      simp only [w0]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcT : c ∈ T := hI_sub hc
    have heq : c.1 ^ 3 - (d : ZMod p) * c.2 ^ 2 + (a : ZMod p) * c.1 +
        (b : ZMod p) = 0 := (Finset.mem_filter.mp hcT).2
    have hF0 : (p : ℤ) ∣ x0 ^ 3 - d * w0 ^ 2 + a * x0 + b := by
      have hz : ((x0 ^ 3 - d * w0 ^ 2 + a * x0 + b : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hx0, hw0]
        exact heq
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hx' : ∀ q : ℤ × ℤ, q ∈ S.filter (fun q : ℤ × ℤ => cls q = c) →
        (p : ℤ) ∣ q.1 - x0 := by
      intro q hq
      have hclsq : cls q = c := (Finset.mem_filter.mp hq).2
      have hq1 : (q.1 : ZMod p) = (x0 : ZMod p) := by
        rw [hx0]
        simpa [cls] using congrArg Prod.fst hclsq
      exact dvd_sub_of_zmod_eq hq1
    have hw' : ∀ q : ℤ × ℤ, q ∈ S.filter (fun q : ℤ × ℤ => cls q = c) →
        (p : ℤ) ∣ q.2 - w0 := by
      intro q hq
      have hclsq : cls q = c := (Finset.mem_filter.mp hq).2
      have hq2 : (q.2 : ZMod p) = (w0 : ZMod p) := by
        rw [hw0]
        simpa [cls] using congrArg Prod.snd hclsq
      exact dvd_sub_of_zmod_eq hq2
    have hF' : ∀ q : ℤ × ℤ, q ∈ S.filter (fun q : ℤ × ℤ => cls q = c) →
        q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0 := by
      intro q hq
      exact hF q (Finset.mem_filter.mp hq).1
    have hcoord' : ∀ q : ℤ × ℤ, q ∈ S.filter (fun q : ℤ × ℤ => cls q = c) →
        |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H := by
      intro q hq
      exact hcoord q (Finset.mem_filter.mp hq).1
    exact card_basisB_le_of_same_class_nonsingular p hp d a b x0 w0 E hE hd hbad
      hF0 (S.filter (fun q : ℤ × ℤ => cls q = c)) hF' hx' hw' H hH hcoord' hsmall
  have hmain : S.card ≤ (2 * (2 * (3 * E + 2) + 3)) * I.card :=
    Finset.card_le_mul_card_image S (2 * (2 * (3 * E + 2) + 3)) hfiber
  calc S.card ≤ (2 * (2 * (3 * E + 2) + 3)) * I.card := hmain
    _ ≤ (2 * (2 * (3 * E + 2) + 3)) * (2 * p) := Nat.mul_le_mul_left _ hIcard
    _ = (2 * p) * (2 * (2 * (3 * E + 2) + 3)) := by ring

/-- Product of pairwise distinct primes, each dividing `B`, divides `B`. -/
private lemma prod_primes_dvd {s : Finset ℕ} {f : ℕ → ℕ} {B : ℕ}
    (hprime : ∀ i ∈ s, Nat.Prime (f i))
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j)
    (hdvd : ∀ i ∈ s, f i ∣ B) :
    (∏ i ∈ s, f i) ∣ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [Finset.prod_insert har]
    have ha : Nat.Prime (f a) := hprime a (Finset.mem_insert_self a r)
    have hcop : Nat.Coprime (f a) (∏ i ∈ r, f i) := by
      rw [Nat.coprime_prod_right_iff]
      intro i hi
      have hpi : Nat.Prime (f i) := hprime i (Finset.mem_insert_of_mem hi)
      have hai : a ≠ i := by
        rintro rfl
        exact har hi
      exact (Nat.coprime_primes ha hpi).mpr
        (hne a (Finset.mem_insert_self a r) i (Finset.mem_insert_of_mem hi) hai)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
      (hdvd a (Finset.mem_insert_self a r))
      (ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hne i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

/-- Dyadic Bertrand pigeonhole: a prime above `T`, below `2 ^ N * T`, avoiding
the prime factors of `B`. -/
theorem exists_good_prime_dyadic (T B N : ℕ) (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hpow : B < T ^ N) :
    ∃ p : ℕ, Nat.Prime p ∧ T < p ∧ p ≤ 2 ^ N * T ∧ ¬ (p ∣ B) := by
  classical
  have hex : ∀ i : ℕ, ∃ q : ℕ, Nat.Prime q ∧ 2 ^ i * T < q ∧ q ≤ 2 * (2 ^ i * T) := by
    intro i
    have h1 : (1 : ℕ) ≤ 2 ^ i := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
    have hn : 2 ^ i * T ≠ 0 :=
      mul_ne_zero (pow_ne_zero i (by norm_num : (2 : ℕ) ≠ 0)) (by omega)
    exact Nat.exists_prime_lt_and_le_two_mul (2 ^ i * T) hn
  choose p hp using hex
  let s : Finset ℕ := Finset.range N
  have hp_lower : ∀ i : ℕ, 2 ^ i * T < p i := fun i => (hp i).2.1
  have hp_upper : ∀ i : ℕ, p i ≤ 2 ^ (i + 1) * T := by
    intro i
    calc p i ≤ 2 * (2 ^ i * T) := (hp i).2.2
      _ = 2 ^ (i + 1) * T := by rw [pow_succ]; ring
  have hp_gt_T : ∀ i : ℕ, T < p i := by
    intro i
    have h1 : (1 : ℕ) ≤ 2 ^ i := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
    have h2 : T ≤ 2 ^ i * T := by
      simpa using Nat.mul_le_mul_right T h1
    exact lt_of_le_of_lt h2 (hp_lower i)
  have hp_lt_of_lt : ∀ i j : ℕ, i < j → p i < p j := by
    intro i j hij
    have h1 : p i ≤ 2 ^ (i + 1) * T := hp_upper i
    have h2 : 2 ^ (i + 1) ≤ 2 ^ j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.succ_le_of_lt hij)
    have h3 : 2 ^ (i + 1) * T ≤ 2 ^ j * T := Nat.mul_le_mul_right T h2
    exact lt_of_le_of_lt (le_trans h1 h3) (hp_lower j)
  by_contra hno
  push Not at hno
  have hle_N : ∀ i ∈ s, p i ≤ 2 ^ N * T := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have h2 : 2 ^ (i + 1) ≤ 2 ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.succ_le_of_lt hiN)
    exact le_trans (hp_upper i) (Nat.mul_le_mul_right T h2)
  have hdvd : ∀ i ∈ s, p i ∣ B := by
    intro i hi
    exact hno (p i) (hp i).1 (hp_gt_T i) (hle_N i hi)
  have hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i ≠ p j := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ne_of_lt (hp_lt_of_lt i j hlt)
    · exact ne_of_gt (hp_lt_of_lt j i hgt)
  have hprod_dvd : (∏ i ∈ s, p i) ∣ B :=
    prod_primes_dvd (fun i _ => (hp i).1) hne hdvd
  have hprod_ge : T ^ N ≤ ∏ i ∈ s, p i := by
    have h : (∏ _i ∈ s, T) ≤ ∏ i ∈ s, p i :=
      Finset.prod_le_prod (fun i _ => le_of_lt (hp_gt_T i))
    have hcard : s.card = N := by simp [s]
    calc T ^ N = T ^ s.card := by rw [hcard]
      _ = ∏ _i ∈ s, T := by rw [Finset.prod_const]
      _ ≤ ∏ i ∈ s, p i := h
  have hprod_le : (∏ i ∈ s, p i) ≤ B :=
    Nat.le_of_dvd (by omega) hprod_dvd
  exact (lt_irrefl B) (lt_of_lt_of_le hpow (le_trans hprod_ge hprod_le))

/-- Final power-saving assembly at `E = 30`: the bucket bound is at most
`C * X ^ (23 / 48)` whenever the threshold `T` lies below
`C_H * X ^ (7667 / 16020)` and beats the bad-prime product after `N` dyadic
Bertrand intervals. -/
theorem bucket_card_le_power_saving_cond
    (C_H : ℝ) (hC_H : 0 < C_H) (N : ℕ) :
    0 < 748 * (2 : ℝ) ^ N * C_H ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)) (H : ℚ) (T B : ℕ),
        1 ≤ X → 1 ≤ H → d ≠ 0 →
        4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
        1 ≤ T →
        B = (2 * d * (4 * a ^ 3 + 27 * b ^ 2)).natAbs →
        B < T ^ N →
        (Nat.factorial 90 : ℚ) * H ^ 1394 < (T : ℚ) ^ 4005 →
        (T : ℝ) ≤ C_H * X ^ ((7667 : ℝ) / 16020) →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H) →
        (S.card : ℝ) ≤ (748 * (2 : ℝ) ^ N * C_H) * X ^ ((23 : ℝ) / 48) := by
  constructor
  · exact mul_pos (mul_pos (by norm_num) (by positivity)) hC_H
  · intro X a b d S H T B hX hH hd hDelta hT hBval hpow hthresh hTle hF hcoord
    have hprod_ne : 2 * d * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 := by
      intro h
      have h2d : (2 : ℤ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
      have h' : (2 * d) * (4 * a ^ 3 + 27 * b ^ 2) = 0 := by
        simpa [mul_assoc] using h
      exact hDelta ((mul_eq_zero.mp h').resolve_left h2d)
    have hB1 : 1 ≤ B := by
      rw [hBval]
      exact Int.natAbs_pos.mpr hprod_ne
    obtain ⟨p, hpprime, hTp, hp_le, hpB⟩ :=
      exists_good_prime_dyadic T B N hT hB1 hpow
    have hbad : ¬ (p : ℤ) ∣ 2 * d * (4 * a ^ 3 + 27 * b ^ 2) := by
      intro hdvd
      apply hpB
      rw [hBval]
      exact (Int.natCast_dvd (m := p) (n := 2 * d * (4 * a ^ 3 + 27 * b ^ 2))).mp hdvd
    have hpd : ¬ (p : ℤ) ∣ d := by
      intro hpdvd
      apply hbad
      have h2d : (p : ℤ) ∣ 2 * d := by
        simpa [mul_comm] using dvd_mul_of_dvd_right hpdvd (2 : ℤ)
      exact dvd_mul_of_dvd_left h2d (4 * a ^ 3 + 27 * b ^ 2)
    have hsmall : (Nat.factorial 90 : ℚ) * H ^ 1394 < (p : ℚ) ^ 4005 := by
      have hTp_q : (T : ℚ) < (p : ℚ) := by exact_mod_cast hTp
      have hpowT : (T : ℚ) ^ 4005 < (p : ℚ) ^ 4005 :=
        pow_lt_pow_left₀ hTp_q (by positivity) (by norm_num : 4005 ≠ 0)
      exact lt_trans hthresh hpowT
    have hcard := bucket_card_le_of_good_prime p hpprime d a b 30 (by norm_num) hd
      hpd hbad S hF H hH hcoord hsmall
    have hcard' : (S.card : ℝ) ≤ 748 * (p : ℝ) := by
      have hnat : S.card ≤ 748 * p := by
        have h := hcard
        norm_num at h
        omega
      exact_mod_cast hnat
    have hp_le_real : (p : ℝ) ≤ (2 : ℝ) ^ N * (T : ℝ) := by
      have h : (p : ℝ) ≤ ((2 ^ N * T : ℕ) : ℝ) := Nat.cast_le.mpr hp_le
      simpa [Nat.cast_pow, Nat.cast_mul] using h
    have hTle' : (T : ℝ) ≤ C_H * X ^ ((23 : ℝ) / 48) := by
      refine le_trans hTle ?_
      exact mul_le_mul_of_nonneg_left (by
        apply Real.rpow_le_rpow_of_exponent_le hX
        norm_num) hC_H.le
    calc (S.card : ℝ) ≤ 748 * (p : ℝ) := hcard'
      _ ≤ 748 * ((2 : ℝ) ^ N * (T : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hp_le_real (by norm_num)
      _ ≤ 748 * ((2 : ℝ) ^ N * (C_H * X ^ ((23 : ℝ) / 48))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hTle' (by positivity)) (by norm_num)
      _ = (748 * (2 : ℝ) ^ N * C_H) * X ^ ((23 : ℝ) / 48) := by ring

end

/-- Fully unconditional form: for every `K ≥ 1` there is an explicit constant
`C(K)` such that the planar bucket for `|d| > X^{1/4}` is at most
`C(K) * X^{23/48}`.  The threshold, the bad-prime product and the Hensel
coordinate height are all chosen from `K` and `X` inside the proof. -/
theorem bucket_card_le_power_saving (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X →
        |(a : ℝ)| ≤ K * X ^ 2 →
        |(b : ℝ)| ≤ K * X ^ 3 →
        X ^ ((1 : ℝ) / 4) < |(d : ℝ)| →
        |(d : ℝ)| ≤ (1 + 2 * K) * X ^ 3 →
        4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ X) →
        (S.card : ℝ) ≤ C * X ^ ((23 : ℝ) / 48) := by
  let Cw : ℝ := 1 + 2 * K
  let Cb : ℝ := 2 * Cw * (4 * K ^ 3 + 27 * K ^ 2)
  let Ct : ℝ := Cb + (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 + 2
  let C_H : ℝ := Ct + 1
  refine ⟨748 * (2 : ℝ) ^ 19 * C_H, ?_, ?_⟩
  · have hCw : 0 < Cw := by dsimp only [Cw]; linarith
    have hK_nonneg : 0 ≤ K := by linarith
    have hCw1_nonneg : 0 ≤ Cw + 1 := by linarith
    have hfac0 : 0 < (Nat.factorial 90 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 90
    have hfac : 0 ≤ (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 :=
      mul_nonneg hfac0.le (pow_nonneg hCw1_nonneg 1394)
    have hK2 : 0 ≤ K ^ 2 := pow_nonneg hK_nonneg 2
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg hK_nonneg 3
    have hpoly : 0 ≤ 4 * K ^ 3 + 27 * K ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) hK3) (mul_nonneg (by norm_num) hK2)
    have hCb : 0 ≤ Cb := by
      dsimp only [Cb]
      exact mul_nonneg (mul_nonneg (by norm_num) hCw.le) hpoly
    have hsum : 0 ≤ Cb + (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 :=
      add_nonneg hCb hfac
    have hCt : 0 < Ct := by
      dsimp only [Ct]
      exact add_pos_of_nonneg_of_pos hsum (by norm_num : (0 : ℝ) < 2)
    have hCH : 0 < C_H := by
      dsimp only [C_H]
      exact add_pos_of_pos_of_nonneg hCt (by norm_num : (0 : ℝ) ≤ 1)
    exact mul_pos (mul_pos (by norm_num) (by norm_num)) hCH
  · intro X a b d S hX ha hb hd_gt hd_le hDelta hF hx
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hCw_ge1 : 1 ≤ Cw := by dsimp only [Cw]; linarith
    have hCw_pos : 0 < Cw := lt_of_lt_of_le zero_lt_one hCw_ge1
    have hfac0 : 0 < (Nat.factorial 90 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 90
    have hfac_nonneg : 0 ≤ (Nat.factorial 90 : ℝ) := hfac0.le
    have hCw1_pos : 0 < Cw + 1 := by linarith
    have hCw1_nonneg : 0 ≤ Cw + 1 := hCw1_pos.le
    have hCw1_pow_nonneg : 0 ≤ (Cw + 1) ^ 1394 := pow_nonneg hCw1_nonneg 1394
    have hK_nonneg : 0 ≤ K := by linarith
    have hK2 : 0 ≤ K ^ 2 := pow_nonneg hK_nonneg 2
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg hK_nonneg 3
    have hpoly : 0 ≤ 4 * K ^ 3 + 27 * K ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) hK3) (mul_nonneg (by norm_num) hK2)
    have hCb_nonneg : 0 ≤ Cb := by
      dsimp only [Cb]
      exact mul_nonneg (mul_nonneg (by norm_num) hCw_pos.le) hpoly
    have hfac : 0 ≤ (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 :=
      mul_nonneg hfac_nonneg hCw1_pow_nonneg
    have hCt_ge1 : 1 ≤ Ct := by
      dsimp only [Ct]
      calc (1 : ℝ) = 0 + 1 := by ring
        _ ≤ (Cb + (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394) + 2 :=
            add_le_add (add_nonneg hCb_nonneg hfac) (by norm_num)
    have hCt_pos : 0 < Ct := lt_of_lt_of_le zero_lt_one hCt_ge1
    have hCt_gt_Cb : Cb < Ct := by
      dsimp only [Ct]
      have hfpos : 0 < (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 :=
        mul_pos hfac0 (pow_pos hCw1_pos 1394)
      calc Cb < Cb + (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 :=
            lt_add_of_pos_right Cb hfpos
        _ < (Cb + (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394) + 2 :=
            lt_add_of_pos_right _ (by norm_num)
    have hCH_eq : C_H = Ct + 1 := rfl
    have hCH_pos : 0 < C_H := by
      rw [hCH_eq]
      exact add_pos_of_pos_of_nonneg hCt_pos (by norm_num : (0 : ℝ) ≤ 1)
    have hd_le' : |(d : ℝ)| ≤ Cw * X ^ 3 := by simpa [Cw] using hd_le
    have hXpow11_ge1 : (1 : ℝ) ≤ X ^ ((11 : ℝ) / 8) := by
      exact Real.one_le_rpow hX (by norm_num)
    have hXe_ge1 : (1 : ℝ) ≤ X ^ ((7667 : ℝ) / 16020) := by
      exact Real.one_le_rpow hX (by norm_num)
    have hX14pos : 0 < X ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hXpos _
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0] at hd_gt
      simp only [Int.cast_zero, abs_zero] at hd_gt
      exact (lt_asymm hX14pos) hd_gt
    let H : ℚ := (Nat.ceil (Cw * X ^ ((11 : ℝ) / 8)) : ℚ)
    let T : ℕ := Nat.ceil (Ct * X ^ ((7667 : ℝ) / 16020))
    let B : ℕ := (2 * d * (4 * a ^ 3 + 27 * b ^ 2)).natAbs
    have hH_ge_aux :
        Cw * X ^ ((11 : ℝ) / 8) ≤ (Nat.ceil (Cw * X ^ ((11 : ℝ) / 8)) : ℝ) :=
      Nat.le_ceil _
    have hH_ge : Cw * X ^ ((11 : ℝ) / 8) ≤ (H : ℝ) := by
      simpa [H] using hH_ge_aux
    have hH_lt_aux :
        (Nat.ceil (Cw * X ^ ((11 : ℝ) / 8)) : ℝ) <
          Cw * X ^ ((11 : ℝ) / 8) + 1 := by
      exact Nat.ceil_lt_add_one
        (mul_nonneg hCw_pos.le (Real.rpow_nonneg hXpos.le _))
    have hH_upper : (H : ℝ) ≤ (Cw + 1) * X ^ ((11 : ℝ) / 8) := by
      have hlt : (H : ℝ) < Cw * X ^ ((11 : ℝ) / 8) + 1 := by
        simpa [H] using hH_lt_aux
      calc (H : ℝ) ≤ Cw * X ^ ((11 : ℝ) / 8) + 1 := le_of_lt hlt
        _ ≤ Cw * X ^ ((11 : ℝ) / 8) + X ^ ((11 : ℝ) / 8) :=
            add_le_add (le_refl _) hXpow11_ge1
        _ = (Cw + 1) * X ^ ((11 : ℝ) / 8) := by
            conv_rhs => rw [add_mul, one_mul]
    have hT_ge_aux :
        Ct * X ^ ((7667 : ℝ) / 16020) ≤
          (Nat.ceil (Ct * X ^ ((7667 : ℝ) / 16020)) : ℝ) :=
      Nat.le_ceil _
    have hT_ge : Ct * X ^ ((7667 : ℝ) / 16020) ≤ (T : ℝ) := by
      simpa [T] using hT_ge_aux
    have hT_lt_aux :
        (Nat.ceil (Ct * X ^ ((7667 : ℝ) / 16020)) : ℝ) <
          Ct * X ^ ((7667 : ℝ) / 16020) + 1 := by
      exact Nat.ceil_lt_add_one
        (mul_nonneg hCt_pos.le (Real.rpow_nonneg hXpos.le _))
    have hT_le : (T : ℝ) ≤ C_H * X ^ ((7667 : ℝ) / 16020) := by
      have hlt : (T : ℝ) < Ct * X ^ ((7667 : ℝ) / 16020) + 1 := by
        simpa [T] using hT_lt_aux
      calc (T : ℝ) ≤ Ct * X ^ ((7667 : ℝ) / 16020) + 1 := le_of_lt hlt
        _ ≤ Ct * X ^ ((7667 : ℝ) / 16020) + X ^ ((7667 : ℝ) / 16020) :=
            add_le_add (le_refl _) hXe_ge1
        _ = (Ct + 1) * X ^ ((7667 : ℝ) / 16020) := by
            conv_rhs => rw [add_mul, one_mul]
        _ = C_H * X ^ ((7667 : ℝ) / 16020) := by rw [hCH_eq]
    have hH_ge1 : 1 ≤ H := by
      have h1 : (1 : ℝ) ≤ (H : ℝ) := by
        have hCwX : (1 : ℝ) ≤ Cw * X ^ ((11 : ℝ) / 8) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ Cw * X ^ ((11 : ℝ) / 8) :=
                mul_le_mul hCw_ge1 hXpow11_ge1 (by norm_num) hCw_pos.le
        exact le_trans hCwX hH_ge
      exact_mod_cast h1
    have hT1 : 1 ≤ T := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) := by
        have hCtX : (1 : ℝ) ≤ Ct * X ^ ((7667 : ℝ) / 16020) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ Ct * X ^ ((7667 : ℝ) / 16020) :=
                mul_le_mul hCt_ge1 hXe_ge1 (by norm_num) hCt_pos.le
        exact le_trans hCtX hT_ge
      exact_mod_cast h1
    have hX_le_Cw : X ≤ Cw * X ^ ((11 : ℝ) / 8) := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ ((11 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
        _ ≤ Cw * X ^ ((11 : ℝ) / 8) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hXpos.le _) hCw_ge1
    have hΔ_bound :
        |(4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2| ≤
          (4 * K ^ 3 + 27 * K ^ 2) * X ^ 6 := by
      have h1 :
          |(4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2| ≤
            4 * |(a : ℝ)| ^ 3 + 27 * |(b : ℝ)| ^ 2 := by
        calc |(4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2|
            ≤ |(4 : ℝ) * (a : ℝ) ^ 3| + |27 * (b : ℝ) ^ 2| := abs_add_le _ _
          _ = 4 * |(a : ℝ)| ^ 3 + 27 * |(b : ℝ)| ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_pos (by norm_num : (0 : ℝ) < 27), abs_pow, abs_pow]
      have ha3 : |(a : ℝ)| ^ 3 ≤ (K * X ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) ha 3
      have hb2 : |(b : ℝ)| ^ 2 ≤ (K * X ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      calc |(4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2|
          ≤ 4 * |(a : ℝ)| ^ 3 + 27 * |(b : ℝ)| ^ 2 := h1
        _ ≤ 4 * (K * X ^ 2) ^ 3 + 27 * (K * X ^ 3) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ha3 (by norm_num))
              (mul_le_mul_of_nonneg_left hb2 (by norm_num))
        _ = (4 * K ^ 3 + 27 * K ^ 2) * X ^ 6 := by ring
    have h2d : |(2 : ℝ) * (d : ℝ)| ≤ 2 * (Cw * X ^ 3) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hd_le' (by norm_num)
    have hB_le : (B : ℝ) ≤ Cb * X ^ 9 := by
      have hBcast : (B : ℝ) = |((2 * d * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : ℝ)| := by
        dsimp [B]
        rw [← Int.cast_natCast]
        rw [Int.natCast_natAbs]
        rw [Int.cast_abs]
      rw [hBcast]
      have hcast_eq :
          ((2 * d * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : ℝ) =
            (2 : ℝ) * (d : ℝ) *
              ((4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2) := by
        push_cast
        ring
      rw [hcast_eq]
      calc |(2 : ℝ) * (d : ℝ) *
              ((4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2)|
          = |(2 : ℝ) * (d : ℝ)| *
              |(4 : ℝ) * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2| := abs_mul _ _
        _ ≤ (2 * (Cw * X ^ 3)) * ((4 * K ^ 3 + 27 * K ^ 2) * X ^ 6) :=
            mul_le_mul h2d hΔ_bound (abs_nonneg _) (by positivity)
        _ = Cb * X ^ 9 := by dsimp [Cb]; ring
    have hX9pos : 0 < X ^ 9 := by positivity
    have hB_lt_Ct : (B : ℝ) < Ct ^ 19 * X ^ 9 := by
      calc (B : ℝ) ≤ Cb * X ^ 9 := hB_le
        _ < Ct * X ^ 9 := mul_lt_mul_of_pos_right hCt_gt_Cb hX9pos
        _ ≤ Ct ^ 19 * X ^ 9 := by
            have hpowCt : Ct ≤ Ct ^ 19 := by
              calc Ct = Ct ^ 1 := (pow_one Ct).symm
                _ ≤ Ct ^ 19 := pow_le_pow_right₀ hCt_ge1 (by norm_num : 1 ≤ 19)
            exact mul_le_mul_of_nonneg_right hpowCt hX9pos.le
    have hxpow19 :
        (X ^ ((7667 : ℝ) / 16020)) ^ 19 = X ^ (19 * ((7667 : ℝ) / 16020)) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      ring
    have hT_pow_ge : Ct ^ 19 * X ^ 9 ≤ (T : ℝ) ^ 19 := by
      have h9 : X ^ 9 ≤ X ^ (19 * ((7667 : ℝ) / 16020)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      calc Ct ^ 19 * X ^ 9 ≤ Ct ^ 19 * X ^ (19 * ((7667 : ℝ) / 16020)) :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = (Ct * X ^ ((7667 : ℝ) / 16020)) ^ 19 := by
            rw [mul_pow, hxpow19]
        _ ≤ (T : ℝ) ^ 19 := pow_le_pow_left₀ (by positivity) hT_ge 19
    have hpow_real : (B : ℝ) < (T : ℝ) ^ 19 := lt_of_lt_of_le hB_lt_Ct hT_pow_ge
    have hpow : B < T ^ 19 := by exact_mod_cast hpow_real
    have hH_nonneg : 0 ≤ (H : ℝ) := by
      exact_mod_cast (le_trans zero_le_one hH_ge1)
    have hH_pow_le :
        (H : ℝ) ^ 1394 ≤
          (Cw + 1) ^ 1394 * X ^ (1394 * ((11 : ℝ) / 8)) := by
      have hbase : (H : ℝ) ^ 1394 ≤ ((Cw + 1) * X ^ ((11 : ℝ) / 8)) ^ 1394 :=
        pow_le_pow_left₀ hH_nonneg hH_upper 1394
      calc (H : ℝ) ^ 1394
          ≤ ((Cw + 1) * X ^ ((11 : ℝ) / 8)) ^ 1394 := hbase
        _ = (Cw + 1) ^ 1394 * (X ^ ((11 : ℝ) / 8)) ^ 1394 := by rw [mul_pow]
        _ = (Cw + 1) ^ 1394 * X ^ (1394 * ((11 : ℝ) / 8)) := by
            congr 1
            rw [← Real.rpow_natCast]
            rw [← Real.rpow_mul hXpos.le]
            ring
    have hleft_le :
        (Nat.factorial 90 : ℝ) * (H : ℝ) ^ 1394 ≤
          (Nat.factorial 90 : ℝ) *
            ((Cw + 1) ^ 1394 * X ^ (1394 * ((11 : ℝ) / 8))) :=
      mul_le_mul_of_nonneg_left hH_pow_le hfac_nonneg
    have hCt_pow_gt : (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 < Ct ^ 4005 := by
      have hCt_ge : (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 + 1 ≤ Ct := by
        set f : ℝ := (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 with hf
        dsimp only [Ct]
        change f + 1 ≤ Cb + f + 2
        calc f + 1 ≤ f + 2 := add_le_add_right (by norm_num : (1 : ℝ) ≤ 2) f
          _ ≤ Cb + f + 2 := by
              calc f + 2 = 0 + (f + 2) := (zero_add (f + 2)).symm
                _ ≤ Cb + (f + 2) := add_le_add_left hCb_nonneg (f + 2)
                _ = Cb + f + 2 := by rw [add_assoc]
      calc (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394
          < (Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394 + 1 :=
            lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1)
        _ ≤ Ct := hCt_ge
        _ ≤ Ct ^ 4005 := by
            calc Ct = Ct ^ 1 := (pow_one Ct).symm
              _ ≤ Ct ^ 4005 := pow_le_pow_right₀ hCt_ge1 (by norm_num : 1 ≤ 4005)
    have hXe_pos : 0 < X ^ (1394 * ((11 : ℝ) / 8)) :=
      Real.rpow_pos_of_pos hXpos _
    have hleft_lt :
        (Nat.factorial 90 : ℝ) * (H : ℝ) ^ 1394 <
          Ct ^ 4005 * X ^ (1394 * ((11 : ℝ) / 8)) := by
      calc (Nat.factorial 90 : ℝ) * (H : ℝ) ^ 1394
          ≤ (Nat.factorial 90 : ℝ) *
              ((Cw + 1) ^ 1394 * X ^ (1394 * ((11 : ℝ) / 8))) := hleft_le
        _ = ((Nat.factorial 90 : ℝ) * (Cw + 1) ^ 1394) *
              X ^ (1394 * ((11 : ℝ) / 8)) := by rw [mul_assoc]
        _ < Ct ^ 4005 * X ^ (1394 * ((11 : ℝ) / 8)) :=
            mul_lt_mul_of_pos_right hCt_pow_gt hXe_pos
    have hT_pow : Ct ^ 4005 * X ^ (1394 * ((11 : ℝ) / 8)) ≤ (T : ℝ) ^ 4005 := by
      have hxpow :
          (X ^ ((7667 : ℝ) / 16020)) ^ 4005 =
            X ^ (1394 * ((11 : ℝ) / 8)) := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul hXpos.le]
        congr 1
        norm_num
      calc Ct ^ 4005 * X ^ (1394 * ((11 : ℝ) / 8))
          = (Ct * X ^ ((7667 : ℝ) / 16020)) ^ 4005 := by
              rw [mul_pow, hxpow]
        _ ≤ (T : ℝ) ^ 4005 := pow_le_pow_left₀ (by positivity) hT_ge 4005
    have hreal :
        (Nat.factorial 90 : ℝ) * (H : ℝ) ^ 1394 < (T : ℝ) ^ 4005 :=
      lt_of_lt_of_le hleft_lt hT_pow
    have hsmall : (Nat.factorial 90 : ℚ) * H ^ 1394 < (T : ℚ) ^ 4005 := by
      exact_mod_cast hreal
    have hcoord : ∀ q ∈ S, |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H := by
      intro q hq
      have hq1_nonneg : 0 ≤ (q.1 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hx q hq).1
        exact le_trans zero_le_one h1
      have hq1_le_X : (q.1 : ℝ) ≤ X := (hx q hq).2
      have hq1_le_H : (|(q.1 : ℚ)| : ℝ) ≤ (H : ℝ) := by
        rw [abs_of_nonneg]
        · exact le_trans hq1_le_X (le_trans hX_le_Cw hH_ge)
        · exact_mod_cast hq1_nonneg
      have hq1 : |(q.1 : ℚ)| ≤ H := by exact_mod_cast hq1_le_H
      have hcurveR :
          (d : ℝ) * (q.2 : ℝ) ^ 2 =
            (q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ) + (b : ℝ) := by
        have h := hF q hq
        have h' : ((q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b : ℤ) : ℝ) = 0 := by
          exact_mod_cast h
        push_cast at h'
        linarith only [h']
      have h_abs_eq :
          |(d : ℝ)| * (q.2 : ℝ) ^ 2 =
            |(q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ) + (b : ℝ)| := by
        rw [← hcurveR]
        rw [abs_mul, abs_of_nonneg (sq_nonneg (q.2 : ℝ))]
      have hx_abs : |(q.1 : ℝ)| = (q.1 : ℝ) := abs_of_nonneg hq1_nonneg
      have hterm :
          |(q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ) + (b : ℝ)| ≤ Cw * X ^ 3 := by
        have h1 :
            |(q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ) + (b : ℝ)| ≤
              |(q.1 : ℝ) ^ 3| + |(a : ℝ) * (q.1 : ℝ)| + |(b : ℝ)| := by
          have h12 := abs_add_le ((q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ)) (b : ℝ)
          have h13 := abs_add_le ((q.1 : ℝ) ^ 3) ((a : ℝ) * (q.1 : ℝ))
          linarith only [h12, h13]
        have hx3 : |(q.1 : ℝ) ^ 3| ≤ X ^ 3 := by
          rw [abs_pow, hx_abs]
          exact pow_le_pow_left₀ hq1_nonneg hq1_le_X 3
        have hax : |(a : ℝ) * (q.1 : ℝ)| ≤ K * X ^ 2 * X := by
          rw [abs_mul, hx_abs]
          exact mul_le_mul ha hq1_le_X hq1_nonneg (by positivity)
        calc |(q.1 : ℝ) ^ 3 + (a : ℝ) * (q.1 : ℝ) + (b : ℝ)|
            ≤ |(q.1 : ℝ) ^ 3| + |(a : ℝ) * (q.1 : ℝ)| + |(b : ℝ)| := h1
          _ ≤ X ^ 3 + K * X ^ 2 * X + K * X ^ 3 := by
              linarith only [hx3, hax, hb]
          _ = Cw * X ^ 3 := by dsimp [Cw]; ring
      have h_dw : |(d : ℝ)| * (q.2 : ℝ) ^ 2 ≤ Cw * X ^ 3 := by
        rw [h_abs_eq]
        exact hterm
      have hw2 : (q.2 : ℝ) ^ 2 ≤ Cw * X ^ ((11 : ℝ) / 4) := by
        have h1 : X ^ ((1 : ℝ) / 4) * (q.2 : ℝ) ^ 2 ≤ |(d : ℝ)| * (q.2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hd_gt.le (sq_nonneg _)
        have h2 : X ^ ((1 : ℝ) / 4) * (q.2 : ℝ) ^ 2 ≤ Cw * X ^ 3 :=
          le_trans h1 h_dw
        have h3 : (q.2 : ℝ) ^ 2 ≤ (Cw * X ^ 3) / X ^ ((1 : ℝ) / 4) :=
          (le_div_iff₀ hX14pos).mpr (by simpa [mul_comm] using h2)
        calc (q.2 : ℝ) ^ 2 ≤ (Cw * X ^ 3) / X ^ ((1 : ℝ) / 4) := h3
          _ = Cw * X ^ ((11 : ℝ) / 4) := by
              have hsplit : X ^ 3 = X ^ ((1 : ℝ) / 4) * X ^ ((11 : ℝ) / 4) := by
                rw [← Real.rpow_natCast (x := X) (n := 3)]
                rw [← Real.rpow_add hXpos]
                norm_num
              calc (Cw * X ^ 3) / X ^ ((1 : ℝ) / 4)
                  = Cw * (X ^ ((1 : ℝ) / 4) * X ^ ((11 : ℝ) / 4)) /
                      X ^ ((1 : ℝ) / 4) := by rw [hsplit]
                _ = Cw * X ^ ((11 : ℝ) / 4) := by
                    field_simp [ne_of_gt hX14pos]
      have hCw_le_sq : Cw ≤ Cw ^ 2 := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hCw_ge1 hCw_pos.le
      have hw_le_sq : (q.2 : ℝ) ^ 2 ≤ (Cw * X ^ ((11 : ℝ) / 8)) ^ 2 := by
        calc (q.2 : ℝ) ^ 2 ≤ Cw * X ^ ((11 : ℝ) / 4) := hw2
          _ ≤ Cw ^ 2 * X ^ ((11 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hCw_le_sq (Real.rpow_nonneg hXpos.le _)
          _ = (Cw * X ^ ((11 : ℝ) / 8)) ^ 2 := by
              rw [mul_pow]
              congr 1
              rw [← Real.rpow_natCast]
              rw [← Real.rpow_mul hXpos.le]
              norm_num
      have hw_le : |(q.2 : ℝ)| ≤ Cw * X ^ ((11 : ℝ) / 8) :=
        abs_le_of_sq_le_sq hw_le_sq
          (mul_nonneg hCw_pos.le (Real.rpow_nonneg hXpos.le _))
      have hq2_le_H : (|(q.2 : ℚ)| : ℝ) ≤ (H : ℝ) :=
        le_trans hw_le hH_ge
      have hq2 : |(q.2 : ℚ)| ≤ H := by exact_mod_cast hq2_le_H
      exact ⟨hq1, hq2⟩
    exact (EllipticCoverage.M2PlanarBucketUncond.bucket_card_le_power_saving_cond C_H hCH_pos 19).2
      X a b d S H T B hX hH_ge1 hd_ne hDelta hT1 rfl hpow hsmall hT_le hF hcoord

end EllipticCoverage.M2PlanarBucketUncond
