-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section

/-! ## ValuationAlgebra -/
section
/-
Elementary algebraic pieces for V2.
Numerical cancellation will be used by the root bound in the valuation ring.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.ValuationAlgebra

open scoped BigOperators

/-- A finite collection of pairwise nondividing prime elements, each dividing F,
has product dividing F. No UFD hypothesis is needed. -/
theorem product_primes_dvd
    {R ι : Type*} [CommMonoidWithZero R]
    (s : Finset ι) (h : ι → R) (F : R)
    (hprime : ∀ i ∈ s, Prime (h i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j)
    (hdivide : ∀ i ∈ s, h i ∣ F) :
    (∏ i ∈ s, h i) ∣ F := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨G, hFG⟩ := hdivide a (Finset.mem_insert_self a s)
    have hp : ∀ i ∈ s, Prime (h i) := by
      intro i hi
      exact hprime i (Finset.mem_insert_of_mem hi)
    have hpa : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j := by
      intro i hi j hj hij
      exact hpair i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    have hdG : ∀ i ∈ s, h i ∣ G := by
      intro i hi
      have hd : h i ∣ h a * G := by
        rw [← hFG]
        exact hdivide i (Finset.mem_insert_of_mem hi)
      rcases (hp i hi).dvd_or_dvd hd with hia | hiG
      · have hne : i ≠ a := by
          intro heq
          subst i
          exact ha hi
        exact False.elim (hpair i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) hne hia)
      · exact hiG
    obtain ⟨C, hGC⟩ := ih G hp hpa hdG
    refine ⟨C, ?_⟩
    rw [Finset.prod_insert ha, hFG, hGC, mul_assoc]

/-- Numeric cancellation valid also when the number of zero ordinates is zero.
No division or 2^(z-1) is used, avoiding a natural-subtraction boundary case. -/
theorem lift_count_le_twice_valuation
    (z R e v : ℕ)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : 2 ^ z * R ≤ 2 * e * v) :
    R ≤ 2 * v := by
  have hpow : 0 < (2 : ℕ) ^ z := pow_pos (by decide) z
  have hscaled : 2 ^ z * R ≤ 2 ^ z * (2 * v) := by
    calc
      2 ^ z * R ≤ 2 * e * v := hvaluation
      _ ≤ 2 * (2 ^ z) * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 hdegree)
      _ = 2 ^ z * (2 * v) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled hpow

/-- The arithmetic endpoint of the sign-label/ramification argument.
The local geometric and valuation facts remain explicit hypotheses. -/
theorem sign_orbit_ramification_bound
    (z R T e v : ℕ)
    (hlabels : 2 * T = 2 ^ z * R)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : T ≤ e * v) :
    R ≤ 2 * v := by
  apply lift_count_le_twice_valuation z R e v hdegree
  calc
    2 ^ z * R = 2 * T := hlabels.symm
    _ ≤ 2 * (e * v) := Nat.mul_le_mul_left 2 hvaluation
    _ = 2 * e * v := by ring





end IntervalSums.ValuationAlgebra
end

/-! ## RootMultiplicityBridge -/
section
/-
  T4 / V2: an arithmetic bridge using distinct univariate roots.
  Compiled with Lean 4.35.0. The p-adic application is in PadicRootBound.
  No extra axiom or admitted proof is declared. The second lemma receives its inputs
  from the sections PadicRootBound and EllipticV2.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.RootMultiplicityBridge

open Polynomial

/-- In a domain, T distinct roots of F congruent to x modulo π force
    π^T to divide F(x). No UFD, local scheme or separability assumption. -/
theorem pow_dvd_eval_of_distinct_roots
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i) :
    π ^ s.card ∣ F.eval x := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    have hRa : F.IsRoot (r a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨G, hFG⟩ := Polynomial.dvd_iff_isRoot.mpr hRa
    have hinj' : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j := by
      intro i hi j hj hij
      exact hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hroot' : ∀ i ∈ s, G.eval (r i) = 0 := by
      intro i hi
      have hh := hroot i (Finset.mem_insert_of_mem hi)
      rw [hFG, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hh
      have hne : r i ≠ r a := by
        intro heq
        have hia := hinj i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
    have hcongr' : ∀ i ∈ s, π ∣ x - r i := by
      intro i hi
      exact hcongr i (Finset.mem_insert_of_mem hi)
    have hGs := ih G hinj' hroot' hcongr'
    have hπ := hcongr a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, pow_succ, hFG,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_comm (π ^ s.card) π]
    exact mul_dvd_mul hπ hGs

/-- Numeric endpoint, once the elliptic construction provides the roots,
    the sign count and the normalized discrete valuation. This is explicitly
    conditional; the elliptic construction must be proved separately. -/
theorem V2_of_root_data
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (z lifts e v : ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i)
    (hlabels : 2 * s.card = 2 ^ z * lifts)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : ∀ k : ℕ, π ^ k ∣ F.eval x → k ≤ e * v) :
    lifts ≤ 2 * v := by
  have hd := pow_dvd_eval_of_distinct_roots s r F x π hinj hroot hcongr
  exact IntervalSums.ValuationAlgebra.sign_orbit_ramification_bound
    z lifts s.card e v hlabels hdegree (hvaluation s.card hd)




end IntervalSums.RootMultiplicityBridge
end

/-! ## PadicRootBound -/
section
/-!
All valuations in this file are the actual p-adic norm on the algebraic
closure. No extension degree, uniformizer or valuation inequality is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace T4.PadicBound
open Polynomial
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_int (a : ℤ) :
    ‖(a : PadicAlgCl p)‖ = ‖(a : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

theorem norm_int_le (a : ℤ) : ‖(a : PadicAlgCl p)‖ ≤ 1 := by
  rw [norm_int]
  exact Padic.norm_int_le_one _

theorem lower_of_congr {a N : ℤ} (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) a N) :
    ((p : ℝ)⁻¹) ^ (padicValNat p N.natAbs) ≤ ‖(a : PadicAlgCl p)‖ := by
  rw [norm_int]
  by_contra! hlt
  have hd : (p : ℤ) ^ (padicValNat p N.natAbs + 1) ∣ a := by
    apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
    apply (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).mpr
    rw [Nat.cast_add, Nat.cast_one]
    rw [show -(↑(padicValNat p N.natAbs) + 1 : ℤ) + 1 = -(↑(padicValNat p N.natAbs) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact hlt
  have hh := hc.dvd_iff.mp hd
  rw [← Nat.cast_pow, Int.natCast_dvd] at hh
  exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hN) hh

theorem eval_cast {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Polynomial ℤ) (x : R) :
    f ((F.map (Int.castRingHom R)).eval x) = F.eval₂ (Int.castRingHom S) (f x) := by
  rw [eval_map, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem root_bound {ι : Type*} (s : Finset ι) (r : ι → PadicAlgCl p)
    (F : Polynomial ℤ) (x N : ℤ) (z lifts : ℕ)
    (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) (F.eval x) N)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval₂ (Int.castRingHom (PadicAlgCl p)) (r i) = 0)
    (hsmall : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ < 1)
    (hpow : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ ^ (2 ^ z : ℕ) ≤ (p : ℝ)⁻¹)
    (hlabels : 2 * s.card = 2 ^ z * lifts) :
    lifts ≤ 2 * padicValNat p N.natAbs := by
  classical
  let v := (PadicAlgCl.valued p).v
  let O := v.valuationSubring
  let f := algebraMap O (PadicAlgCl p)
  have dv (a b : O) : a ∣ b ↔ ‖f b‖ ≤ ‖f a‖ := by
    exact (Valuation.valuationSubring.integers v).dvd_iff_le
  have into (a : PadicAlgCl p) (h : ‖a‖ ≤ 1) : a ∈ O :=
    (v.mem_valuationSubring_iff a).mpr (show ‖a‖₊ ≤ 1 from h)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  have hpos : 0 < (p : ℝ)⁻¹ := by positivity
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let d := (2 : ℕ) ^ z
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hd
  have ha' : ‖a‖ ^ d = (p : ℝ)⁻¹ := by
    rw [← norm_pow, ha, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_p]
  have hal : ‖a‖ ≤ 1 := (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hd.ne').mp
    (by rw [one_pow, ha']; exact hlt.le)
  let t : O := ⟨a,into a hal⟩
  have ht : f t = a := rfl
  have hf : Function.Injective f := (Valuation.valuationSubring.integers v).1
  have hle (i : ι) (hi : i ∈ s) : ‖r i‖ ≤ 1 := by
    have h := (PadicAlgCl.isNonarchimedean p (r i - x) x).trans
      (max_le (hsmall i hi).le (norm_int_le x))
    rwa [sub_add_cancel] at h
  let rr : ι → O := fun i => if h : i ∈ s then ⟨r i, into _ (hle i h)⟩ else 0
  have hrr (i : ι) (hi : i ∈ s) : f (rr i) = r i := by
    unfold rr
    rw [dite_eq_left hi]
    rfl
  refine IntervalSums.RootMultiplicityBridge.V2_of_root_data s rr
    (F.map (Int.castRingHom O)) (x : O) t z lifts d (padicValNat p N.natAbs)
    ?_ ?_ ?_ hlabels le_rfl ?_
  · intro i hi j hj hij
    exact hinj i hi j hj (by rw [← hrr i hi, ← hrr j hj, hij])
  · intro i hi
    apply hf
    rw [eval_cast, hrr i hi, hroot i hi, map_zero]
  · intro i hi
    rw [dv, map_sub, map_intCast, hrr i hi, ht, norm_sub_rev]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hd.ne').mp
      (ha'.symm ▸ hpow i hi)
  · intro k hk
    have h := (dv _ _).mp hk
    rw [map_pow, ht, norm_pow, eval_cast, map_intCast] at h
    have he : F.eval₂ (Int.castRingHom (PadicAlgCl p)) (x : PadicAlgCl p) =
        ((F.eval x : ℤ) : PadicAlgCl p) := eval₂_at_apply (Int.castRingHom (PadicAlgCl p)) x
    rw [he] at h
    have h0 := (lower_of_congr hN hc).trans h
    have h1 := pow_le_pow_left₀ (by positivity) h0 d
    rw [← pow_mul, ← pow_mul, mul_comm k, pow_mul ‖a‖, ha'] at h1
    rw [mul_comm d]
    exact (pow_le_pow_iff_right_of_lt_one₀ hpos hlt).mp h1

end T4.PadicBound
end
