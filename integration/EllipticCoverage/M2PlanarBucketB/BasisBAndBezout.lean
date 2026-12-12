-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Roots
public import EllipticCoverage.M2PlanarCubicDet.BezoutCount

@[expose] public section

/-!
# Basis B: index combinatorics and arithmetic constants

Basis B for the planar cubic `x^3 - d w^2 + a x + b` (`d ≠ 0`) is the monomial
family

`{ x^i w^j : 0 ≤ i ≤ 2, 0 ≤ j ≤ E - i }`,  of size `3E`.

This file defines the finite index type, proves the exact size and total-degree
sum, and verifies the `E = 30` numerical constants.  The Bezout bound for a
nonzero Basis B form is proved separately in `BasisBBezoutBound.lean`.
-/

open Polynomial Finset
open scoped BigOperators

namespace EllipticCoverage.M2PlanarBucketB

noncomputable section

/-- The Basis B index set `{(i,j) : 0 ≤ i ≤ 2, 0 ≤ j ≤ E - i}`, encoded as a
sigma type over `i : Fin 3`. -/
abbrev BasisBIdx (E : ℕ) : Type := Σ i : Fin 3, Fin (E - (i : ℕ) + 1)

/-- The exponent of `x`. -/
def bI {E : ℕ} (b : BasisBIdx E) : ℕ := (b.1 : ℕ)

/-- The exponent of `w`. -/
def bJ {E : ℕ} (b : BasisBIdx E) : ℕ := (b.2 : ℕ)

/-- The basis monomial `x^i w^j` evaluated at `(x,w)`. -/
def basisBEval {E : ℕ} (b : BasisBIdx E) (x w : ℤ) : ℤ :=
  x ^ bI b * w ^ bJ b

/-- The total degree `i + j` of a Basis B monomial. -/
def basisBDeg {E : ℕ} (b : BasisBIdx E) : ℕ := bI b + bJ b

lemma bI_lt_three {E : ℕ} (b : BasisBIdx E) : bI b < 3 := b.1.2

lemma bJ_lt {E : ℕ} (b : BasisBIdx E) : bJ b < E - bI b + 1 := b.2.2

lemma bJ_add_bI_le {E : ℕ} (hE : 2 ≤ E) (b : BasisBIdx E) : bJ b + bI b ≤ E := by
  have hi : bI b < 3 := bI_lt_three b
  have hj : bJ b < E - bI b + 1 := bJ_lt b
  omega

/-- **Cardinality of Basis B.**  For `E ≥ 2`, `Basis B` has `3E` elements. -/
theorem card_basisBIdx (E : ℕ) (hE : 2 ≤ E) : Fintype.card (BasisBIdx E) = 3 * E := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  simp only [Fintype.card_fin]
  norm_num
  omega

/-- The inner sum over the `w`-exponent for a fixed `x`-exponent `i`. -/
lemma sum_fin_val (n : ℕ) : (∑ j : Fin n, (j : ℕ)) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id]

/-- **Total degree of Basis B.**  For `E ≥ 2`,
`∑_{b ∈ Basis B} (i_b + j_b) = 3 E (E+1) / 2 - 1`. -/
theorem sum_deg_basisBIdx (E : ℕ) (hE : 2 ≤ E) :
    (∑ b : BasisBIdx E, basisBDeg b) = 3 * E * (E + 1) / 2 - 1 := by
  have hinner0 : (∑ j : Fin (E - (0 : Fin 3) + 1),
      basisBDeg (⟨(0 : Fin 3), j⟩)) = (E + 1) * E / 2 := by
    simp only [basisBDeg, bI, bJ]
    rw [Finset.sum_add_distrib, sum_fin_val]
    simp
  have hinner1 : (∑ j : Fin (E - (1 : Fin 3) + 1),
      basisBDeg (⟨(1 : Fin 3), j⟩)) = E * 1 + E * (E - 1) / 2 := by
    simp only [basisBDeg, bI, bJ]
    rw [Finset.sum_add_distrib, sum_fin_val]
    have hcard : E - (1 : Fin 3) + 1 = E := by
      norm_num
      omega
    rw [hcard]
    simp
  have hinner2 : (∑ j : Fin (E - (2 : Fin 3) + 1),
      basisBDeg (⟨(2 : Fin 3), j⟩)) = (E - 1) * 2 + (E - 1) * (E - 2) / 2 := by
    simp only [basisBDeg, bI, bJ]
    rw [Finset.sum_add_distrib, sum_fin_val]
    have hcard : E - (2 : Fin 3) + 1 = E - 1 := by
      norm_num
      omega
    rw [hcard]
    simp
    rw [show E - 1 - 1 = E - 2 by omega]
  have hS : (∑ b : BasisBIdx E, basisBDeg b) =
      (E + 1) * E / 2 + (E * 1 + E * (E - 1) / 2) +
        ((E - 1) * 2 + (E - 1) * (E - 2) / 2) := by
    rw [Fintype.sum_sigma, Fin.sum_univ_three, hinner0, hinner1, hinner2]
  have hdouble : 2 * (∑ b : BasisBIdx E, basisBDeg b) = 3 * E * (E + 1) - 2 := by
    have hp0 : 2 ∣ (E+1)*E := by rw [mul_comm]; exact E.even_mul_succ_self.two_dvd
    have hp1 : 2 ∣ E*(E-1) := E.even_mul_pred_self.two_dvd
    have hp2 : 2 ∣ (E-1)*(E-2) := (E-1).even_mul_pred_self.two_dvd
    have hQ : ((2 * (∑ b : BasisBIdx E, basisBDeg b) : ℕ) : ℚ) =
        ((3*E*(E+1) - 2 : ℕ) : ℚ) := by
      rw [hS]
      push_cast
      rw [Nat.cast_div hp0 (by norm_num : ((2:ℕ):ℚ) ≠ 0),
          Nat.cast_div hp1 (by norm_num : ((2:ℕ):ℚ) ≠ 0),
          Nat.cast_div hp2 (by norm_num : ((2:ℕ):ℚ) ≠ 0)]
      have hle : 2 ≤ 3*E*(E+1) := by nlinarith
      rw [Nat.cast_sub hle]
      push_cast
      have hc1 : ((E-1:ℕ):ℚ) = (E:ℚ)-1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hc2 : ((E-2:ℕ):ℚ) = (E:ℚ)-2 := by
        rw [Nat.cast_sub hE]; norm_num
      rw [hc1, hc2]
      ring
    exact_mod_cast hQ
  have hT : 2 * (3 * E * (E + 1) / 2 - 1) = 3 * E * (E + 1) - 2 := by
    have hev : Even (3 * E * (E + 1)) := by
      have h : Even (E * (E+1)) := E.even_mul_succ_self
      have h3 : Even (3 * (E * (E+1))) := h.mul_left 3
      simpa [mul_assoc, mul_comm, mul_left_comm] using h3
    have hle : 2 ≤ 3 * E * (E + 1) := by nlinarith
    rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.mul_comm 2 (3 * E * (E+1) / 2),
        Nat.div_two_mul_two_of_even hev]
  have : 2 * (∑ b : BasisBIdx E, basisBDeg b) =
      2 * (3 * E * (E + 1) / 2 - 1) := by rw [hdouble, hT]
  exact Nat.mul_left_cancel (by norm_num) this

/-- At `E = 30`: Basis B has `90` elements. -/
theorem card_basisBIdx_thirty : Fintype.card (BasisBIdx 30) = 90 := by
  have h := card_basisBIdx 30 (by norm_num)
  norm_num at h
  exact h

/-- At `E = 30`: the valuation exponent is `4005`. -/
theorem Kval_thirty : 90 * (90 - 1) / 2 = 4005 := by norm_num

/-- At `E = 30`: the total degree is `1394`. -/
theorem sum_deg_thirty :
    (∑ b : BasisBIdx 30, basisBDeg b) = 1394 := by
  have h := sum_deg_basisBIdx 30 (by norm_num)
  norm_num at h
  exact h

/-- The decisive `E = 30` arithmetic: `11 * 1394 * 48 < 8 * 4005 * 23`. -/
theorem thirty_saving_arithmetic : 11 * 1394 * 48 < 8 * 4005 * 23 := by
  norm_num

end

end EllipticCoverage.M2PlanarBucketB
