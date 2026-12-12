-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Tactic
public import EllipticCoverage.M2PlanarBucketB.BezoutBasisB

@[expose] public section

/-!
# Basis B: reduced normal form and Bezout bound

Clearing the denominators introduced by `w^2 = (x^3 + a x + b)/d` gives two
polynomials `redEvenD` and `redOddD` with

`d^E * G(x,w) = redEvenD(x) + redOddD(x) * w`

on the curve, where `G` is an arbitrary Basis B form.  Both reduced
polynomials have degree at most `3E+2`, and they cannot both vanish unless the
coefficient vector `G` vanishes.  Consequently a nonzero Basis B form has at
most `2 (2 (3E+2) + 3) = 12E + 14` zeros on the curve.
-/

open Polynomial Finset
namespace EllipticCoverage.M2PlanarBucketB
open EllipticCoverage.M2PlanarCubicDet
noncomputable section

lemma eval_cubic {K : Type*} [Field K] (a b x : K) :
    (cubic a b).eval x = x ^ 3 + a * x + b := by
  unfold cubic
  simp

lemma even_term_eq {K : Type*} [Field K] (E : ℕ) (a b d x w : K) (m : ℕ)
    (hm : m ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (x ^ 0 * w ^ (2 * m)) = d ^ (E - m) * (cubic a b).eval x ^ m := by
  have hw2 : d * w ^ 2 = (cubic a b).eval x := by
    rw [eval_cubic]
    linear_combination -hcurve
  simp only [pow_zero, one_mul]
  rw [show d ^ E = d ^ (E - m) * d ^ m by
    rw [← pow_add, Nat.sub_add_cancel hm]]
  rw [show w ^ (2 * m) = (w ^ 2) ^ m by rw [pow_mul]]
  rw [mul_assoc, ← mul_pow, hw2]

lemma odd_term_eq {K : Type*} [Field K] (E : ℕ) (a b d x w : K) (m : ℕ)
    (hm : m ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (x ^ 0 * w ^ (2 * m + 1)) = d ^ (E - m) * (cubic a b).eval x ^ m * w := by
  have he := even_term_eq E a b d x w m hm hcurve
  rw [pow_succ]
  calc
    d ^ E * (x ^ 0 * (w ^ (2 * m) * w))
        = d ^ E * (x ^ 0 * w ^ (2 * m)) * w := by ring
    _ = (d ^ (E - m) * (cubic a b).eval x ^ m) * w := by rw [he]
    _ = d ^ (E - m) * (cubic a b).eval x ^ m * w := by ring

lemma even_term_pow {K : Type*} [Field K] (E : ℕ) (a b d x w : K) (i m : ℕ)
    (hm : m ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (x ^ i * w ^ (2 * m)) = x ^ i * (d ^ (E - m) * (cubic a b).eval x ^ m) := by
  have he := even_term_eq E a b d x w m hm hcurve
  calc
    d ^ E * (x ^ i * w ^ (2 * m))
        = (d ^ E * (x ^ 0 * w ^ (2 * m))) * x ^ i := by ring
    _ = (d ^ (E - m) * (cubic a b).eval x ^ m) * x ^ i := by rw [he]
    _ = x ^ i * (d ^ (E - m) * (cubic a b).eval x ^ m) := by ring

lemma odd_term_pow {K : Type*} [Field K] (E : ℕ) (a b d x w : K) (i m : ℕ)
    (hm : m ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (x ^ i * w ^ (2 * m + 1)) = x ^ i * (d ^ (E - m) * (cubic a b).eval x ^ m) * w := by
  have he := odd_term_eq E a b d x w m hm hcurve
  calc
    d ^ E * (x ^ i * w ^ (2 * m + 1))
        = (d ^ E * (x ^ 0 * w ^ (2 * m + 1))) * x ^ i := by ring
    _ = (d ^ (E - m) * (cubic a b).eval x ^ m * w) * x ^ i := by rw [he]
    _ = x ^ i * (d ^ (E - m) * (cubic a b).eval x ^ m) * w := by ring

def redEvenD {K : Type*} [Field K] (E : ℕ) (a b d : K) (v : BasisBIdx E → K) : K[X] :=
  ∑ t ∈ Finset.univ.filter (fun t => Even (bJ t)),
    C (v t * d ^ (E - bJ t / 2)) * X ^ bI t * (cubic a b) ^ (bJ t / 2)

def redOddD {K : Type*} [Field K] (E : ℕ) (a b d : K) (v : BasisBIdx E → K) : K[X] :=
  ∑ t ∈ Finset.univ.filter (fun t => Odd (bJ t)),
    C (v t * d ^ (E - bJ t / 2)) * X ^ bI t * (cubic a b) ^ (bJ t / 2)

lemma eval_redEvenD {K : Type*} [Field K] (E : ℕ) (a b d x : K) (v : BasisBIdx E → K) :
    (redEvenD E a b d v).eval x =
      ∑ t ∈ Finset.univ.filter (fun t => Even (bJ t)),
        v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) := by
  simp only [redEvenD, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro t ht
  ring

lemma eval_redOddD {K : Type*} [Field K] (E : ℕ) (a b d x : K) (v : BasisBIdx E → K) :
    (redOddD E a b d v).eval x =
      ∑ t ∈ Finset.univ.filter (fun t => Odd (bJ t)),
        v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) := by
  simp only [redOddD, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro t ht
  ring


lemma even_scaled_term {K : Type*} [Field K] (E : ℕ) (a b d x w : K)
    (v : BasisBIdx E → K) (t : BasisBIdx E)
    (hb : Even (bJ t)) (hm : bJ t / 2 ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (v t * x ^ bI t * w ^ bJ t) =
      v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) := by
  set m := bJ t / 2 with hm_def
  have hj : bJ t = 2 * m := by
    have h := Nat.div_add_mod (bJ t) 2
    rw [Nat.even_iff.mp hb] at h
    omega
  have hbase : d ^ E * (x ^ bI t * w ^ bJ t) =
      x ^ bI t * (d ^ (E - m) * (cubic a b).eval x ^ m) := by
    calc
      d ^ E * (x ^ bI t * w ^ bJ t)
          = d ^ E * (x ^ bI t * w ^ (2 * m)) := by rw [hj]
      _ = x ^ bI t * (d ^ (E - m) * (cubic a b).eval x ^ m) :=
        even_term_pow E a b d x w (bI t) m hm hcurve
  calc
    d ^ E * (v t * x ^ bI t * w ^ bJ t)
        = v t * (d ^ E * (x ^ bI t * w ^ bJ t)) := by ring
    _ = v t * (x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2))) := by rw [hbase]
    _ = v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) := by ring

lemma odd_scaled_term {K : Type*} [Field K] (E : ℕ) (a b d x w : K)
    (v : BasisBIdx E → K) (t : BasisBIdx E)
    (ho : Odd (bJ t)) (hm : bJ t / 2 ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    d ^ E * (v t * x ^ bI t * w ^ bJ t) =
      v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) * w := by
  set m := bJ t / 2 with hm_def
  have hj : bJ t = 2 * m + 1 := by
    have h := Nat.div_add_mod (bJ t) 2
    rw [Nat.odd_iff.mp ho] at h
    omega
  have hbase : d ^ E * (x ^ bI t * w ^ bJ t) =
      x ^ bI t * (d ^ (E - m) * (cubic a b).eval x ^ m) * w := by
    calc
      d ^ E * (x ^ bI t * w ^ bJ t)
          = d ^ E * (x ^ bI t * w ^ (2 * m + 1)) := by rw [hj]
      _ = x ^ bI t * (d ^ (E - m) * (cubic a b).eval x ^ m) * w :=
        odd_term_pow E a b d x w (bI t) m hm hcurve
  calc
    d ^ E * (v t * x ^ bI t * w ^ bJ t)
        = v t * (d ^ E * (x ^ bI t * w ^ bJ t)) := by ring
    _ = v t * (x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) * w) := by rw [hbase]
    _ = v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) * w := by ring

lemma redD_identity {K : Type*} [Field K] (E : ℕ) (a b d x w : K)
    (v : BasisBIdx E → K) (hE : 2 ≤ E)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) :
    (redEvenD E a b d v).eval x + (redOddD E a b d v).eval x * w =
      d ^ E * ∑ t, v t * x ^ bI t * w ^ bJ t := by
  rw [eval_redEvenD, eval_redOddD, Finset.mul_sum]
  have hterm : ∀ t : BasisBIdx E,
      d ^ E * (v t * x ^ bI t * w ^ bJ t) =
        if Even (bJ t)
        then v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2))
        else v t * x ^ bI t * (d ^ (E - bJ t / 2) * (cubic a b).eval x ^ (bJ t / 2)) * w := by
    intro t
    by_cases h : Even (bJ t)
    · simp only [h, ite_true]
      apply even_scaled_term
      · exact h
      · have := bJ_add_bI_le hE t
        omega
      · exact hcurve
    · have ho : Odd (bJ t) := Nat.not_even_iff_odd.mp h
      simp only [h, ite_false]
      apply odd_scaled_term
      · exact ho
      · have := bJ_add_bI_le hE t
        omega
      · exact hcurve
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  rw [Finset.sum_ite]
  congr 1
  rw [Finset.sum_mul]
  have hf : (Finset.univ.filter (fun t : BasisBIdx E => Odd (bJ t))) =
        (Finset.univ.filter (fun t : BasisBIdx E => ¬ Even (bJ t))) := by
      apply Finset.filter_congr
      intro t ht
      exact Nat.not_even_iff_odd.symm
  rw [hf]


theorem redEvenD_ne_zero_of_ne {K : Type*} [Field K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) (t0 : BasisBIdx E) (hd : d ≠ 0) (hv : v t0 ≠ 0)
    (heven : Even (bJ t0)) : redEvenD E a b d v ≠ 0 := by
  classical
  intro hzero
  have hsum : (∑ t ∈ Finset.univ.filter (fun t => Even (bJ t)),
      C (v t * d ^ (E - bJ t / 2)) * X ^ bI t * (cubic a b) ^ (bJ t / 2)) = 0 := by
    simpa [redEvenD] using hzero
  have hinj : ∀ x ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Even (bJ t)),
      ∀ y ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Even (bJ t)),
      bI x + 3 * (bJ x / 2) = bI y + 3 * (bJ y / 2) → x = y := by
    intro x hx y hy hxy
    apply redDeg_inj
    · rw [(Finset.mem_filter.mp hx).2 |> Nat.even_iff.mp,
          (Finset.mem_filter.mp hy).2 |> Nat.even_iff.mp]
    · exact hxy
  have hzero_all := sum_monomials_eq_zero_on K (cubic a b) (cubic_monic a b)
    (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) bI (fun t => bJ t / 2)
    (fun t => v t * d ^ (E - bJ t / 2)) (Finset.univ.filter (fun t => Even (bJ t))) hinj hsum
  have hc0 := hzero_all t0 (by simp [heven])
  have hdpow : d ^ (E - bJ t0 / 2) ≠ 0 := pow_ne_zero _ hd
  exact hv ((mul_eq_zero.mp hc0).resolve_right hdpow)

theorem redOddD_ne_zero_of_ne {K : Type*} [Field K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) (t0 : BasisBIdx E) (hd : d ≠ 0) (hv : v t0 ≠ 0)
    (hodd : Odd (bJ t0)) : redOddD E a b d v ≠ 0 := by
  classical
  intro hzero
  have hsum : (∑ t ∈ Finset.univ.filter (fun t => Odd (bJ t)),
      C (v t * d ^ (E - bJ t / 2)) * X ^ bI t * (cubic a b) ^ (bJ t / 2)) = 0 := by
    simpa [redOddD] using hzero
  have hinj : ∀ x ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Odd (bJ t)),
      ∀ y ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Odd (bJ t)),
      bI x + 3 * (bJ x / 2) = bI y + 3 * (bJ y / 2) → x = y := by
    intro x hx y hy hxy
    apply redDeg_inj
    · rw [(Finset.mem_filter.mp hx).2 |> Nat.odd_iff.mp,
          (Finset.mem_filter.mp hy).2 |> Nat.odd_iff.mp]
    · exact hxy
  have hzero_all := sum_monomials_eq_zero_on K (cubic a b) (cubic_monic a b)
    (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) bI (fun t => bJ t / 2)
    (fun t => v t * d ^ (E - bJ t / 2)) (Finset.univ.filter (fun t => Odd (bJ t))) hinj hsum
  have hc0 := hzero_all t0 (by simp [hodd])
  have hdpow : d ^ (E - bJ t0 / 2) ≠ 0 := pow_ne_zero _ hd
  exact hv ((mul_eq_zero.mp hc0).resolve_right hdpow)

theorem redD_ne_zero_or {K : Type*} [Field K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) (hd : d ≠ 0) (hv : ∃ t, v t ≠ 0) :
    redEvenD E a b d v ≠ 0 ∨ redOddD E a b d v ≠ 0 := by
  obtain ⟨t0, ht0⟩ := hv
  by_cases heven : Even (bJ t0)
  · exact Or.inl (redEvenD_ne_zero_of_ne E a b d v t0 hd ht0 heven)
  · exact Or.inr (redOddD_ne_zero_of_ne E a b d v t0 hd ht0 (Nat.not_even_iff_odd.mp heven))


lemma natDegree_redEvenD_le {K : Type*} [Field K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) : (redEvenD E a b d v).natDegree ≤ 3 * E + 2 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro t ht
  by_cases hc : v t * d ^ (E - bJ t / 2) = 0
  · simp [hc]
  · rw [natDegree_term K (cubic a b) (cubic_monic a b)
      (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) (bI t) (bJ t / 2) hc]
    have hbJ : bJ t ≤ E := by
      have := bJ_lt t
      omega
    have hm : bJ t / 2 ≤ E := by omega
    have hi : bI t < 3 := bI_lt_three t
    omega

lemma natDegree_redOddD_le {K : Type*} [Field K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) : (redOddD E a b d v).natDegree ≤ 3 * E + 2 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro t ht
  by_cases hc : v t * d ^ (E - bJ t / 2) = 0
  · simp [hc]
  · rw [natDegree_term K (cubic a b) (cubic_monic a b)
      (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) (bI t) (bJ t / 2) hc]
    have hbJ : bJ t ≤ E := by
      have := bJ_lt t
      omega
    have hm : bJ t / 2 ≤ E := by omega
    have hi : bI t < 3 := bI_lt_three t
    omega

/-- **Basis B Bezout bound.**  A nonzero Basis B form restricts to at most
`2 (2 (3E+2) + 3) = 12E + 14` points of the curve. -/
theorem card_basisB_zeros_le {K : Type*} [Field K] [DecidableEq K] (E : ℕ) (a b d : K)
    (v : BasisBIdx E → K) (hE : 2 ≤ E) (hd : d ≠ 0) (hv : ∃ t, v t ≠ 0)
    (S : Finset (K × K))
    (hF : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hG : ∀ p : K × K, p ∈ S → (∑ t, v t * p.1 ^ bI t * p.2 ^ bJ t) = 0) :
    S.card ≤ 2 * (2 * (3 * E + 2) + 3) := by
  classical
  apply card_points_le d a b (redEvenD E a b d v) (redOddD E a b d v) (3 * E + 2) hd
    (natDegree_redEvenD_le E a b d v) (natDegree_redOddD_le E a b d v)
    (redD_ne_zero_or E a b d v hd hv) S hF
  intro p hp
  rw [redD_identity E a b d p.1 p.2 v hE (hF p hp)]
  rw [hG p hp, mul_zero]


/-- At `E = 30` the Basis B Bezout bound is `374`. -/
theorem card_basisB_zeros_le_thirty {K : Type*} [Field K] [DecidableEq K]
    (a b d : K) (v : BasisBIdx 30 → K) (hd : d ≠ 0) (hv : ∃ t, v t ≠ 0)
    (S : Finset (K × K))
    (hF : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hG : ∀ p : K × K, p ∈ S → (∑ t, v t * p.1 ^ bI t * p.2 ^ bJ t) = 0) :
    S.card ≤ 374 := by
  have h := card_basisB_zeros_le 30 a b d v (by norm_num) hd hv S hF hG
  norm_num at h ⊢
  exact h

end
end EllipticCoverage.M2PlanarBucketB
