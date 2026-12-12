-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import EllipticCoverage.M2GoodRedTorsion.GoodReductionTorsion
public import EllipticCoverage.M2GoodRedTorsion.GaloisBlocks
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain WeierstrassCurve.Affine.Point IsLocalRing IntermediateField Polynomial
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace EllipticCoverage.M4Torsion
private theorem ideal_absNorm_eq_natCard {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S] (I : Ideal S) :
    Ideal.absNorm I = Nat.card (S ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]


section Valuation

variable {K : Type*} [Field K]

def xcoord (W : Affine K) : W.Point → K
  | .zero => 0
  | .some x _ _ => x

lemma xcoord_zero (W : Affine K) : xcoord W 0 = 0 := rfl

lemma xcoord_some (W : Affine K) {x y : K} (h : W.Nonsingular x y) :
    xcoord W (.some x y h) = x := rfl

lemma xcoord_eq_xCoord (W : Affine K) (P : W.Point) :
    xcoord W P = P.xCoord := by
  cases P with
  | zero => exact (xcoord_zero W).trans Point.xCoord_zero.symm
  | some x y h => exact (xcoord_some W h).trans (Point.xCoord_some h).symm

lemma exists_int_lt_of_withTop_lt_zero {a : WithTop ℤ} (h : a < 0) :
    ∃ z : ℤ, z < 0 ∧ a = (z : WithTop ℤ) := by
  cases a with
  | top => exact (not_lt_of_ge le_top h).elim
  | coe z => exact ⟨z, by exact_mod_cast h, rfl⟩

lemma val_rhs_neg
    (v : AddValuation K (WithTop ℤ))
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ)) :
    v (x ^ 3 + A * x + B) = ((3 * z : ℤ) : WithTop ℤ) := by
  have hx3 : v (x ^ 3) = ((3 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have hAx : v (A * x) = v A + (z : WithTop ℤ) := by
    rw [v.map_mul, hx]
  have h31 : ((3 * z : ℤ) : WithTop ℤ) < (z : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h30 : ((3 * z : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (x ^ 3) < v (A * x) := by
    rw [hx3, hAx]
    exact lt_of_lt_of_le h31
      (by simpa [add_comm] using add_le_add_right hA (z : WithTop ℤ))
  have h2 : v (x ^ 3) < v B := by
    rw [hx3]
    exact lt_of_lt_of_le h30 hB
  let t1 := x ^ 3 + A * x
  let t2 := t1 + B
  have ht1 : v t1 = v (x ^ 3) := by
    dsimp [t1]
    exact v.map_add_eq_of_lt_left h1
  have ht2 : v t2 = v (x ^ 3) := by
    dsimp [t2]
    rw [v.map_add_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  change v t2 = ((3 * z : ℤ) : WithTop ℤ)
  rw [ht2, hx3]

lemma exists_neg_two_mul_of_val_neg
    (v : AddValuation K (WithTop ℤ))
    {A B x y : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    (heq : y ^ 2 = x ^ 3 + A * x + B)
    (hx : v x < 0) :
    ∃ r : ℕ, 0 < r ∧ v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  obtain ⟨z, hz, hxz⟩ := exists_int_lt_of_withTop_lt_zero hx
  have hrhs := val_rhs_neg v hA hB hz hxz
  have hvy : v (y ^ 2) = ((3 * z : ℤ) : WithTop ℤ) := by
    rw [heq, hrhs]
  rw [v.map_pow] at hvy
  cases h : v y with
  | top =>
      rw [h] at hvy
      exact (WithTop.top_ne_coe hvy).elim
  | coe w =>
      rw [h] at hvy
      simp only [← WithTop.coe_nsmul] at hvy
      rw [WithTop.coe_inj] at hvy
      rw [show (2 : ℕ) • w = 2 * w by rw [nsmul_eq_mul]; norm_num] at hvy
      have hwz : w - z < 0 := by omega
      let r : ℕ := (-(w - z)).toNat
      have hr_cast : (r : ℤ) = -(w - z) := Int.toNat_of_nonneg (by omega)
      have hrpos : 0 < r := by
        have : (0 : ℤ) < (r : ℤ) := by omega
        exact_mod_cast this
      refine ⟨r, hrpos, ?_⟩
      rw [hxz]
      have hzr : z = -(2 * (r : ℤ)) := by omega
      rw [hzr]

lemma exists_neg_two_mul_of_point
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ))
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) (hP : v (xcoord W P) < 0) :
    ∃ r : ℕ, 0 < r ∧ v (xcoord W P) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  cases P with
  | zero =>
      simp only [xcoord] at hP
      rw [v.map_zero] at hP
      exact (not_lt_of_ge le_top hP).elim
  | some x y hns =>
      have hx : v x < 0 := hP
      have heq : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
        have heq0 := hns.left
        rw [WeierstrassCurve.Affine.equation_iff, h1, h2, h3] at heq0
        simpa [mul_zero, zero_mul, add_zero, add_assoc] using heq0
      exact exists_neg_two_mul_of_val_neg v hA hB heq hx

lemma y_ne_negY_short_two
    [DecidableEq K] (W : Affine K) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x y : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ))
    (heq : y ^ 2 = x ^ 3 + A * x + B) :
    y ≠ W.negY x y := by
  intro hyneg
  have hneg : W.negY x y = -y := by
    rw [WeierstrassCurve.Affine.negY, h1, h3]
    ring
  have hy : y = -y := by
    rw [hneg] at hyneg
    exact hyneg
  have h2y : (2 : K) * y = 0 := by
    have hh : y + y = 0 := by
      nth_rewrite 2 [hy]
      ring
    simpa [two_mul] using hh
  have h2ne : (2 : K) ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hv2
    exact WithTop.top_ne_zero hv2
  have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
  have hzeroeq : (0 : K) = x ^ 3 + A * x + B := by
    simpa [hy0] using heq
  have hrhs := EllipticCoverage.M2GoodRedTorsion.val_rhs_short v hA hB hr hx
  have hv := congrArg v hzeroeq
  rw [v.map_zero, hrhs] at hv
  exact WithTop.top_ne_coe hv

lemma xcoord_add_self_short
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y : K} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    xcoord W (.some x y h + .some x y h) =
      EllipticCoverage.M2GoodRedTorsion.doubleX W.a₄ W.a₆ x := by
  rw [Point.add_self_of_Y_ne hn]
  exact EllipticCoverage.M2GoodRedTorsion.addX_self_short W h1 h2 h3 h.left hn

lemma xcoord_add_self_of_val_neg_two
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {r : ℕ} (hr : 0 < r)
    (hx : v (xcoord W P) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    xcoord W (P + P) =
      EllipticCoverage.M2GoodRedTorsion.doubleX W.a₄ W.a₆ (xcoord W P) ∧
      v (xcoord W (P + P)) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  cases P with
  | zero =>
      simp only [xcoord] at hx ⊢
      rw [v.map_zero] at hx
      exact (WithTop.top_ne_coe hx).elim
  | some x y hns =>
      have hx' : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := hx
      have heq : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
        have heq0 := hns.left
        rw [WeierstrassCurve.Affine.equation_iff, h1, h2, h3] at heq0
        simpa [mul_zero, zero_mul, add_zero, add_assoc] using heq0
      have hn : y ≠ W.negY x y :=
        y_ne_negY_short_two W h1 h3 v hv2 hA hB hr hx' heq
      have hrec := xcoord_add_self_short W h1 h2 h3 hns hn
      constructor
      · exact hrec
      · rw [hrec]
        exact EllipticCoverage.M2GoodRedTorsion.val_div_short v hv2 hA hB hr hx'

lemma iterate_add_self_xcoord_and_val_two
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {r : ℕ} (hr : 0 < r)
    (hx : v (xcoord W P) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ,
      xcoord W ((fun P => P + P)^[m] P) =
        (EllipticCoverage.M2GoodRedTorsion.doubleX W.a₄ W.a₆)^[m] (xcoord W P) ∧
      v (xcoord W ((fun P => P + P)^[m] P)) =
        (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep := xcoord_add_self_of_val_neg_two W h1 h2 h3 v hv2 hA hB _ hr ih.2
      constructor
      · rw [hstep.1, ih.1]
      · exact hstep.2

lemma iterate_add_self_ne_zero_two
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {r : ℕ} (hr : 0 < r)
    (hx : v (xcoord W P) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ, (fun P => P + P)^[m] P ≠ 0 := by
  intro m h
  have hval := (iterate_add_self_xcoord_and_val_two W h1 h2 h3 v hv2 hA hB P hr hx m).2
  rw [h] at hval
  change v (0 : K) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) at hval
  rw [v.map_zero] at hval
  exact WithTop.top_ne_coe hval

lemma pow_two_nsmul_eq_iterate_add_self
    [DecidableEq K] (W : Affine K) (P : W.Point) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P = (fun Q => Q + Q)^[m] P := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_nsmul, ih, two_nsmul, Function.iterate_succ_apply']

lemma pow_two_nsmul_ne_zero_two
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {r : ℕ} (hr : 0 < r)
    (hx : v (xcoord W P) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P ≠ 0 := by
  intro m h
  rw [pow_two_nsmul_eq_iterate_add_self] at h
  exact iterate_add_self_ne_zero_two W h1 h2 h3 v hv2 hA hB P hr hx m h

theorem kernel_no_two_power_torsion_two
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) (hP : v (xcoord W P) < 0) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P ≠ 0 := by
  obtain ⟨r, hr, hx⟩ := exists_neg_two_mul_of_point W h1 h2 h3 v hA hB P hP
  exact pow_two_nsmul_ne_zero_two W h1 h2 h3 v hv2 hA hB P hr hx

lemma xcoord_nonneg_of_two_power_torsion
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) (m : ℕ) (hm : (2 ^ m : ℕ) • P = 0) :
    (0 : WithTop ℤ) ≤ v (xcoord W P) := by
  by_contra h
  have hlt : v (xcoord W P) < 0 := lt_of_not_ge h
  obtain ⟨r, hr, hx⟩ := exists_neg_two_mul_of_point W h1 h2 h3 v hA hB P hlt
  exact pow_two_nsmul_ne_zero_two W h1 h2 h3 v hv2 hA hB P hr hx m hm

lemma yCoord_nonneg_of_two_power_torsion
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) (m : ℕ) (hm : (2 ^ m : ℕ) • P = 0) :
    (0 : WithTop ℤ) ≤ v P.yCoord := by
  have hx := xcoord_nonneg_of_two_power_torsion W h1 h2 h3 v hv2 hA hB P m hm
  cases P with
  | zero =>
      rw [← Point.zero_def, Point.yCoord_zero, v.map_zero]
      exact le_top
  | some x y hns =>
      rw [Point.yCoord_some hns]
      have hx' : (0 : WithTop ℤ) ≤ v x := hx
      have heq : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
        have heq0 := hns.left
        rw [WeierstrassCurve.Affine.equation_iff, h1, h2, h3] at heq0
        simpa [mul_zero, zero_mul, add_zero, add_assoc] using heq0
      have hx3 : (0 : WithTop ℤ) ≤ v (x ^ 3) := by
        rw [v.map_pow]
        exact nsmul_nonneg hx' 3
      have hAx : (0 : WithTop ℤ) ≤ v (W.a₄ * x) := by
        rw [v.map_mul]
        exact add_nonneg hA hx'
      have hsum : (0 : WithTop ℤ) ≤ v (x ^ 3 + W.a₄ * x) :=
        le_trans (le_min hx3 hAx) (v.map_add _ _)
      have hsumB : (0 : WithTop ℤ) ≤ v (x ^ 3 + W.a₄ * x + W.a₆) :=
        le_trans (le_min hsum hB) (v.map_add _ _)
      have hvy : (0 : WithTop ℤ) ≤ v (y ^ 2) := by
        rw [heq]
        exact hsumB
      rw [v.map_pow] at hvy
      cases h : v y with
      | top => exact le_top
      | coe w =>
          rw [h] at hvy
          simp only [← WithTop.coe_nsmul] at hvy
          rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp] at hvy
          rw [WithTop.coe_le_coe] at hvy
          rw [show (2 : ℕ) • w = 2 * w by rw [nsmul_eq_mul]; norm_num] at hvy
          exact_mod_cast (by omega : (0 : ℤ) ≤ w)

end Valuation

section PointCount

variable {k : Type*} [Field k] [Fintype k]

lemma finite_point (W : WeierstrassCurve k) [W.IsElliptic] [Finite k] :
    Finite W.toAffine.Point := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  haveI : Fintype {p : k × k // W.toAffine.Equation p.1 p.2} := by infer_instance
  haveI : Fintype (WithZero {p : k × k // W.toAffine.Equation p.1 p.2}) := by
    change Fintype (Option {p : k × k // W.toAffine.Equation p.1 p.2})
    infer_instance
  exact Finite.of_equiv _ W.toAffine.pointEquiv.symm

lemma fiber_card_le_two (c : k) : Nat.card {y : k // y ^ 2 = c} ≤ 2 := by
  classical
  by_cases h : ∃ y : k, y ^ 2 = c
  · let y0 : k := Classical.choose h
    have hy0 : y0 ^ 2 = c := Classical.choose_spec h
    have hinj : Function.Injective (fun y : {y : k // y ^ 2 = c} => decide (y.1 = y0)) := by
      intro y1 y2 heq
      have h1 : (y1.1 = y0) ↔ (y2.1 = y0) := by
        simpa only [decide_eq_decide] using heq
      by_cases h1eq : y1.1 = y0
      · have h2eq : y2.1 = y0 := h1.mp h1eq
        exact Subtype.ext (h1eq.trans h2eq.symm)
      · have h2ne : y2.1 ≠ y0 := fun hc => h1eq (h1.mpr hc)
        have hy1 : y1.1 = -y0 := by
          have hprod : (y1.1 - y0) * (y1.1 + y0) = 0 := by
            calc (y1.1 - y0) * (y1.1 + y0) = y1.1 ^ 2 - y0 ^ 2 := by ring
              _ = c - c := by rw [y1.2, hy0]
              _ = 0 := sub_self c
          rcases mul_eq_zero.mp hprod with hsub | hadd
          · exact (h1eq (sub_eq_zero.mp hsub)).elim
          · exact eq_neg_of_add_eq_zero_left hadd
        have hy2 : y2.1 = -y0 := by
          have hprod : (y2.1 - y0) * (y2.1 + y0) = 0 := by
            calc (y2.1 - y0) * (y2.1 + y0) = y2.1 ^ 2 - y0 ^ 2 := by ring
              _ = c - c := by rw [y2.2, hy0]
              _ = 0 := sub_self c
          rcases mul_eq_zero.mp hprod with hsub | hadd
          · exact (h2ne (sub_eq_zero.mp hsub)).elim
          · exact eq_neg_of_add_eq_zero_left hadd
        exact Subtype.ext (hy1.trans hy2.symm)
    calc Nat.card {y : k // y ^ 2 = c} ≤ Nat.card Bool :=
          Nat.card_le_card_of_injective _ hinj
      _ = 2 := by simp
  · have hem : IsEmpty {y : k // y ^ 2 = c} := ⟨fun y => h ⟨y.1, y.2⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hem)]
    omega

lemma sol_card_le (W : WeierstrassCurve k)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    Nat.card {p : k × k // W.toAffine.Equation p.1 p.2} ≤ 2 * Nat.card k := by
  classical
  let e : {p : k × k // W.toAffine.Equation p.1 p.2} ≃
      Sigma (fun x : k => {y : k // W.toAffine.Equation x y}) :=
    { toFun p := ⟨p.1.1, p.1.2, p.2⟩
      invFun q := ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := by intro p; cases p; rfl
      right_inv := by intro q; cases q; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  calc ∑ x : k, Nat.card {y : k // W.toAffine.Equation x y}
      ≤ ∑ _x : k, 2 := by
        apply Finset.sum_le_sum
        intro x _
        have hcard : Nat.card {y : k // W.toAffine.Equation x y} =
            Nat.card {y : k // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} := by
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro y
          rw [W.toAffine.equation_iff, h1, h2, h3]
          ring_nf
        rw [hcard]
        exact fiber_card_le_two _
    _ = 2 * Nat.card k := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [Nat.card_eq_fintype_card]
        ring

lemma point_card_le (W : WeierstrassCurve k) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    Nat.card W.toAffine.Point ≤ 2 * Nat.card k + 1 := by
  classical
  have hsol := sol_card_le W h1 h2 h3
  rw [Nat.card_congr W.toAffine.pointEquiv]
  rw [show Nat.card (WithZero {p : k × k // W.toAffine.Equation p.1 p.2}) =
      Nat.card {p : k × k // W.toAffine.Equation p.1 p.2} + 1 by
    simp [WithZero]]
  omega

end PointCount

section AdicValuationBridge

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def addValuationOf (v : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else ((-(WithZero.log (v x))) : WithTop ℤ))
    (by simp)
    (by
      rw [ite_eq_right one_ne_zero, Valuation.map_one, WithZero.log_one]
      simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · rw [ite_eq_left hxy]
        exact le_top
      · by_cases hx : x = 0
        · subst hx
          rw [zero_add, ite_eq_left rfl]
          simp
        · by_cases hy : y = 0
          · subst hy
            rw [add_zero, ite_eq_left rfl]
            simp
          · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
            have hvx : v x ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hx
            have hvy : v y ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hy
            have hvxy : v (x + y) ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hxy
            have hmaxne : max (v x) (v y) ≠ 0 := by
              rcases le_total (v x) (v y) with h | h
              · rwa [max_eq_right h]
              · rwa [max_eq_left h]
            have hmaxlog : WithZero.log (max (v x) (v y)) =
                max (WithZero.log (v x)) (WithZero.log (v y)) := by
              rcases le_total (v x) (v y) with h | h
              · rw [max_eq_right h, max_eq_right ((WithZero.log_le_log hvx hvy).mpr h)]
              · rw [max_eq_left h, max_eq_left ((WithZero.log_le_log hvy hvx).mpr h)]
            have hle : WithZero.log (v (x + y)) ≤
                max (WithZero.log (v x)) (WithZero.log (v y)) := by
              rw [← hmaxlog]
              exact (WithZero.log_le_log hvxy hmaxne).mpr (v.map_add x y)
            show ((min (-(v x).log) (-(v y).log) : ℤ) : WithTop ℤ) ≤ _
            rw [min_neg_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
              WithTop.coe_le_coe]
            exact neg_le_neg hle)
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx
        simp
      · by_cases hy : y = 0
        · subst hy
          simp
        · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
          rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
          have hvx : v x ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hx
          have hvy : v y ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hy
          rw [v.map_mul, WithZero.log_mul hvx hvy, ← WithTop.LinearOrderedAddCommGroup.coe_neg, neg_add,
            WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.LinearOrderedAddCommGroup.coe_neg])

lemma addValuationOf_apply (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    addValuationOf v x = if x = 0 then ⊤ else ((-(WithZero.log (v x))) : WithTop ℤ) :=
  rfl

lemma addValuationOf_nonneg_iff (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    (0 : WithTop ℤ) ≤ addValuationOf v x ↔ v x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [addValuationOf_apply, ite_eq_right hx]
    have hvx : v x ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hx
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) by simp,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe,
      neg_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hvx]

lemma addValuationOf_one_lt_iff (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    1 < v x ↔ addValuationOf v x < 0 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [addValuationOf_apply, ite_eq_right hx]
    have hvx : v x ≠ 0 := (Valuation.ne_zero_iff (v := v)).mpr hx
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) by simp,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_lt_coe,
      neg_lt_zero, ← WithZero.exp_zero, ← WithZero.lt_log_iff_exp_lt hvx]

lemma addValuationOf_two (v : Valuation K (WithZero (Multiplicative ℤ))) (h2 : v (2 : K) = 1) :
    addValuationOf v (2 : K) = 0 := by
  rw [addValuationOf_apply, ite_eq_right]
  · rw [h2, WithZero.log_one]
    simp
  · rintro hzero
    rw [hzero, Valuation.map_zero] at h2
    exact zero_ne_one h2

/-- **Step 1 (kernel form).** A point of an integral short Weierstrass curve
whose `x`-coordinate has a pole cannot be `2`-power torsion. -/
theorem kernel_no_two_power_torsion_of_adicValuation
    (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv2 : v (2 : K) = 1)
    (hA : v W.a₄ ≤ 1) (hB : v W.a₆ ≤ 1)
    (P : W.Point) (hP : 1 < v P.xCoord) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P ≠ 0 := by
  have hlt : addValuationOf v (xcoord W P) < 0 := by
    rw [xcoord_eq_xCoord]
    exact (addValuationOf_one_lt_iff v P.xCoord).mp hP
  have hA' : (0 : WithTop ℤ) ≤ addValuationOf v W.a₄ :=
    (addValuationOf_nonneg_iff v W.a₄).mpr hA
  have hB' : (0 : WithTop ℤ) ≤ addValuationOf v W.a₆ :=
    (addValuationOf_nonneg_iff v W.a₆).mpr hB
  exact kernel_no_two_power_torsion_two W h1 h2 h3 (addValuationOf v)
    (addValuationOf_two v hv2) hA' hB' P hlt

end AdicValuationBridge

section GoodReductionTwoPrimary

open WeierstrassCurve.Affine.Point IsLocalRing

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `2`-primary torsion subgroup of `W(F)`. -/
def twoPrimary (W : Affine F) : AddSubgroup W.Point where
  carrier := {P | ∃ m : ℕ, (2 ^ m : ℕ) • P = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro P Q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have hPa : (2 ^ (a + b) : ℕ) • P = 0 := by
      rw [pow_add, mul_nsmul, ha, nsmul_zero]
    have hQb : (2 ^ (a + b) : ℕ) • Q = 0 := by
      rw [pow_add, mul_comm (2 ^ a) (2 ^ b), mul_nsmul, hb, nsmul_zero]
    rw [nsmul_add, hPa, hQb, add_zero]
  neg_mem' := by
    rintro P ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [neg_nsmul, hm, _root_.neg_zero]

variable {W : Affine F} [W.IsElliptic]
  (v : Valuation F (WithZero (Multiplicative ℤ)))
  [IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq (ResidueField v.valuationSubring)]

/-- **Step 1 (injectivity).** At good reduction, `reductionHom` is injective on
`2`-primary torsion when the residue characteristic is odd and the curve has
integral coefficients with poles ruled out by the doubling valuation. -/
theorem reductionHom_injective_on_twoPrimary
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hv2 : v (2 : F) = 1)
    (hA : v W.a₄ ≤ 1) (hB : v W.a₆ ≤ 1) :
    Function.Injective (fun P : twoPrimary W => reductionHom v (P : W.Point)) := by
  intro P Q hPQ
  have hPQ' : reductionHom v (P : W.Point) = reductionHom v (Q : W.Point) := hPQ
  have hker : reductionHom v (((P - Q : twoPrimary W) : W.Point)) = 0 := by
    change reductionHom v ((P : W.Point) - (Q : W.Point)) = 0
    rw [map_sub, hPQ', sub_self]
  rcases (reductionHom_eq_zero_iff v ((P - Q : twoPrimary W) : W.Point)).mp hker with h0 | hp
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · exfalso
    obtain ⟨m, hm⟩ := (P - Q : twoPrimary W).2
    exact kernel_no_two_power_torsion_of_adicValuation W h1 h2 h3 v hv2 hA hB
      ((P - Q : twoPrimary W) : W.Point) hp m hm

/-- **Step 1 (cardinality bound).** The `2`-primary torsion injects into the
reduced curve, hence is bounded by `2 * |k| + 1`. -/
theorem card_twoPrimary_le_of_goodReduction
    [Fintype (ResidueField v.valuationSubring)]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hv2 : v (2 : F) = 1)
    (hA : v W.a₄ ≤ 1) (hB : v W.a₆ ≤ 1) :
    Nat.card (twoPrimary W) ≤ 2 * Nat.card (ResidueField v.valuationSubring) + 1 := by
  classical
  let Wred := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
  haveI : Wred.IsElliptic := inferInstance
  have h_int1 : (integralModel v.valuationSubring W).a₁ = 0 := by
    apply (IsFractionRing.injective v.valuationSubring F)
    rw [_root_.map_zero, integralModel_a₁_eq, h1]
  have h_int2 : (integralModel v.valuationSubring W).a₂ = 0 := by
    apply (IsFractionRing.injective v.valuationSubring F)
    rw [_root_.map_zero, integralModel_a₂_eq, h2]
  have h_int3 : (integralModel v.valuationSubring W).a₃ = 0 := by
    apply (IsFractionRing.injective v.valuationSubring F)
    rw [_root_.map_zero, integralModel_a₃_eq, h3]
  have hred1 : Wred.a₁ = 0 := by simp [Wred, h_int1]
  have hred2 : Wred.a₂ = 0 := by simp [Wred, h_int2]
  have hred3 : Wred.a₃ = 0 := by simp [Wred, h_int3]
  have hinj : Function.Injective (fun P : twoPrimary W => reductionHom v (P : W.Point)) :=
    reductionHom_injective_on_twoPrimary v h1 h2 h3 hv2 hA hB
  haveI : Finite Wred.toAffine.Point := finite_point Wred
  have hcard : Nat.card (twoPrimary W) ≤ Nat.card Wred.toAffine.Point :=
    Nat.card_le_card_of_injective _ hinj
  have hp : Nat.card Wred.toAffine.Point ≤
      2 * Nat.card (ResidueField v.valuationSubring) + 1 :=
    point_card_le Wred hred1 hred2 hred3
  omega

end GoodReductionTwoPrimary

section QbarCardinality

/-- **Step 4 helper.** Over `\bar{\mathbb{Q}}`, the `M`-torsion has at most `M ^ 2`
points (for nonzero `M`). -/
theorem torsionBy_card_le_Qbar (W : Affine (AlgebraicClosure ℚ)) [W.IsElliptic]
    (M : ℕ) [NeZero M] :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Nat.card (AddSubgroup.torsionBy W.Point (M : ℤ)) ≤ M ^ 2 := by
  let := Classical.decEq (AlgebraicClosure ℚ)
  obtain ⟨e⟩ := WeierstrassCurve.torsion_addEquiv_prod W M (by exact_mod_cast NeZero.ne M)
  have h : Nat.card ↥(AddSubgroup.torsionBy W.toAffine.Point (M : ℤ)) = M ^ 2 := by
    calc
      Nat.card ↥(AddSubgroup.torsionBy W.toAffine.Point (M : ℤ))
          = Nat.card (ZMod M × ZMod M) := Nat.card_congr e.toEquiv
      _ = M * M := by rw [Nat.card_prod, Nat.card_zmod]
      _ = M ^ 2 := (pow_two M).symm
  exact le_of_eq h

end QbarCardinality

section NumberFieldKilling

/-- **Step 2 (residue cardinal bound).** In a number field of degree at most `2`, a height-one
prime above `ℓ` has residue field of cardinality at most `ℓ ^ 2`. -/
theorem card_residueField_le_of_span_le
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L)) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hfin : Module.finrank ℚ L ≤ 2)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal) :
    Nat.card (ResidueField (v.valuation L).valuationSubring) ≤ ℓ ^ 2 := by
  classical
  haveI : Infinite (NumberField.RingOfIntegers L) :=
    Infinite.of_injective (algebraMap ℤ (NumberField.RingOfIntegers L)) Int.cast_injective
  have hcard : Nat.card (ResidueField (v.valuation L).valuationSubring) =
      Nat.card (NumberField.RingOfIntegers L ⧸ v.asIdeal) := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := L) (v := v)]
    exact Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
      (HeightOneSpectrum.valuationSubringAtPrime L v)).symm.toEquiv
  rw [hcard, ← ideal_absNorm_eq_natCard]
  have hdvd : Ideal.absNorm v.asIdeal ∣
      Ideal.absNorm (Ideal.span {(ℓ : NumberField.RingOfIntegers L)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hspan
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hdvd
  have hpos : 0 < ℓ ^ Module.finrank ℚ L := pow_pos hℓ.pos _
  have hle : Ideal.absNorm v.asIdeal ≤ ℓ ^ Module.finrank ℚ L :=
    Nat.le_of_dvd hpos hdvd
  exact le_trans hle (Nat.pow_le_pow_right hℓ.pos hfin)

/-- **Generic killing lemma.** A short Weierstrass curve over a discretely valued field whose
reduction has residue cardinality `N` kills the `2`-primary part with exponent `2 * N + 1`. -/
theorem uniform_killing_twoPrimary
    {F : Type*} [Field F] [DecidableEq F]
    {W : Affine F} [W.IsElliptic]
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    [IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]
    [DecidableEq (ResidueField v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hv2 : v (2 : F) = 1)
    (hA : v W.a₄ ≤ 1) (hB : v W.a₆ ≤ 1) :
    ∀ P : twoPrimary W,
      (2 ^ (2 * Nat.card (ResidueField v.valuationSubring) + 1) : ℕ) • P = 0 := by
  classical
  let Wred := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
  haveI : Wred.IsElliptic := inferInstance
  haveI : Finite Wred.toAffine.Point := finite_point Wred
  have hinj : Function.Injective (fun P : twoPrimary W => reductionHom v (P : W.Point)) :=
    reductionHom_injective_on_twoPrimary v h1 h2 h3 hv2 hA hB
  haveI : Finite (twoPrimary W) := Finite.of_injective _ hinj
  have hcard : Nat.card (twoPrimary W) ≤
      2 * Nat.card (ResidueField v.valuationSubring) + 1 :=
    card_twoPrimary_le_of_goodReduction v h1 h2 h3 hv2 hA hB
  intro P
  obtain ⟨m, hm⟩ := P.2
  have horder : addOrderOf (P : W.Point) ∣ 2 ^ m :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hm
  obtain ⟨k, _hkm, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horder
  have hz : Nat.card (AddSubgroup.zmultiples P) ≤ Nat.card (twoPrimary W) := by
    calc
      Nat.card (AddSubgroup.zmultiples P)
          ≤ Nat.card (⊤ : AddSubgroup (twoPrimary W)) := AddSubgroup.card_le_of_le le_top
      _ = Nat.card (twoPrimary W) := AddSubgroup.card_top
  rw [Nat.card_zmultiples, ← AddSubgroup.addOrderOf_coe P] at hz
  have hkN : k ≤ 2 * Nat.card (ResidueField v.valuationSubring) + 1 :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (le_trans (hk ▸ hz) hcard)
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [← AddSubgroup.addOrderOf_coe P]
  simpa [hk] using pow_dvd_pow 2 hkN

/-- **Step 2 (number-field uniform killing).** Building the integral model and good reduction
from the valuation hypotheses, the `2`-primary part is killed by `2 ^ (2 * ℓ ^ 2 + 1)`. -/
theorem numberField_uniform_killing_of_good_reduction
    {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (W : Affine L) [W.IsElliptic]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L)) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hfin : Module.finrank ℚ L ≤ 2)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal)
    [DecidableEq (ResidueField (v.valuation L).valuationSubring)]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hv2 : (v.valuation L) (2 : L) = 1)
    (hA : (v.valuation L) W.a₄ ≤ 1) (hB : (v.valuation L) W.a₆ ≤ 1)
    (hΔ : (v.valuation L) W.Δ = 1) :
    ∀ P : twoPrimary W, (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  classical
  let R := NumberField.RingOfIntegers L
  let vv := v.valuation L
  have hA_mem : W.a₄ ∈ vv.valuationSubring :=
    (Valuation.mem_valuationSubring_iff vv W.a₄).mpr hA
  have hB_mem : W.a₆ ∈ vv.valuationSubring :=
    (Valuation.mem_valuationSubring_iff vv W.a₆).mpr hB
  haveI hInt : IsIntegral vv.valuationSubring W :=
    isIntegral_of_exists_lift (R := vv.valuationSubring)
      ⟨0, by simp [h1]⟩ ⟨0, by simp [h2]⟩ ⟨0, by simp [h3]⟩
      ⟨⟨W.a₄, hA_mem⟩, rfl⟩ ⟨⟨W.a₆, hB_mem⟩, rfl⟩
  haveI hEll : (integralModel vv.valuationSubring W).IsElliptic := by
    refine ⟨(Valuation.valuationSubring.integers vv).isUnit_of_one' ?_⟩
    rw [integralModel_Δ_eq, hΔ]
  haveI : Ring.HasFiniteQuotients R := Ring.HasFiniteQuotients.of_module_finite ℤ R
  haveI : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hsub : HeightOneSpectrum.valuationSubringAtPrime L v = vv.valuationSubring :=
    HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := L) (v := v)
  haveI : Finite (ResidueField vv.valuationSubring) := by
    rw [← hsub]
    exact Finite.of_equiv (R ⧸ v.asIdeal)
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
        (HeightOneSpectrum.valuationSubringAtPrime L v)).toEquiv
  haveI : Fintype (ResidueField vv.valuationSubring) := Fintype.ofFinite _
  have hcard := card_residueField_le_of_span_le v ℓ hℓ hfin hspan
  have hNle : 2 * Nat.card (ResidueField vv.valuationSubring) + 1 ≤
      2 * ℓ ^ 2 + 1 := by
    have hcard' : Nat.card (ResidueField vv.valuationSubring) ≤ ℓ ^ 2 := by
      simpa [vv] using hcard
    omega
  intro P
  have hP := uniform_killing_twoPrimary (F := L) (W := W) (v := vv)
    h1 h2 h3 hv2 hA hB P
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at hP ⊢
  exact dvd_trans hP (pow_dvd_pow 2 hNle)

end NumberFieldKilling


section Step2Quadratic

lemma isIntegral_sq (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ)) :
    IsIntegral ℚ s := by
  refine ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C (d : ℚ) (by norm_num), ?_⟩
  show Polynomial.aeval s (X ^ 2 - C (d : ℚ)) = 0
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [hs]
  norm_num

abbrev QAdjoin (s : AlgebraicClosure ℚ) : Type :=
  ↥(IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ)))

lemma finiteDimensional_QAdjoin
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ)) :
    FiniteDimensional ℚ (QAdjoin s) := by
  have hsint : IsIntegral ℚ s := isIntegral_sq d s hs
  exact IntermediateField.finiteDimensional_adjoin
    (S := ({s} : Set (AlgebraicClosure ℚ)))
    (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst x; exact hsint)

lemma numberField_QAdjoin
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ)) :
    NumberField (QAdjoin s) := by
  haveI : FiniteDimensional ℚ (QAdjoin s) := finiteDimensional_QAdjoin d s hs
  exact NumberField.of_module_finite ℚ (QAdjoin s)


lemma finrank_adjoin_sq_le_two
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ)) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ))) ≤ 2 := by
  classical
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ))
  have hsint : IsIntegral ℚ s := isIntegral_sq d s hs
  have hfr : Module.finrank ℚ ↥L = (minpoly ℚ s).natDegree :=
    IntermediateField.adjoin.finrank hsint
  rw [hfr]
  have hp : Polynomial.aeval s (X ^ 2 - C (d : ℚ)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hs]
    norm_num
  have hd := minpoly.min ℚ s (monic_X_pow_sub_C (d : ℚ) (by norm_num)) hp
  rw [degree_X_pow_sub_C (by norm_num) (d : ℚ)] at hd
  rw [Polynomial.natDegree_le_iff_degree_le]
  exact hd

lemma two_not_mem_asIdeal_of_span_le
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal) :
    (2 : NumberField.RingOfIntegers L) ∉ v.asIdeal := by
  intro h2
  have hℓmem : (ℓ : NumberField.RingOfIntegers L) ∈ v.asIdeal :=
    hspan (Ideal.subset_span (by simp))
  have h3 : 3 ≤ ℓ := by
    have h2le := hℓ.two_le
    omega
  have hodd : Odd ℓ := hℓ.odd_iff.mpr h3
  obtain ⟨k, hk⟩ := hodd
  have hℓeq : (ℓ : NumberField.RingOfIntegers L) =
      2 * (k : NumberField.RingOfIntegers L) + 1 := by
    exact_mod_cast hk
  have hone : (1 : NumberField.RingOfIntegers L) ∈ v.asIdeal := by
    have h : (1 : NumberField.RingOfIntegers L) =
        (ℓ : NumberField.RingOfIntegers L) - 2 * (k : NumberField.RingOfIntegers L) := by
      rw [hℓeq]; ring
    rw [h]
    exact Ideal.sub_mem _ hℓmem (Ideal.mul_mem_right _ _ h2)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

lemma two_valuation_eq_one_of_span_le
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal) :
    (v.valuation L) (2 : L) = 1 := by
  have h :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) (v := v)
      (r := (2 : NumberField.RingOfIntegers L))).mpr
      (two_not_mem_asIdeal_of_span_le v ℓ hℓ hℓ2 hspan)
  simpa only [map_ofNat] using h

lemma prime_dvd_absNorm_of_span_le
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal) :
    ℓ ∣ Ideal.absNorm v.asIdeal := by
  classical
  let R := NumberField.RingOfIntegers L
  have : Infinite R :=
    Infinite.of_injective (algebraMap ℤ R) Int.cast_injective
  have hdvd : Ideal.absNorm v.asIdeal ∣ ℓ ^ Module.finrank ℤ R := by
    have h := Ideal.absNorm_dvd_absNorm_of_le hspan
    rwa [Ideal.absNorm_span_natCast] at h
  obtain ⟨k, _hk_le, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero] at hk
      exact (hne1 hk).elim
    · exact hkpos
  rw [hk]
  exact dvd_pow_self ℓ hkpos.ne'

lemma intCast_not_mem_of_not_dvd
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal)
    (D : ℤ) (hℓD : ¬ (ℓ : ℤ) ∣ D) :
    (D : NumberField.RingOfIntegers L) ∉ v.asIdeal := by
  classical
  let R := NumberField.RingOfIntegers L
  intro hmem
  have : Infinite R :=
    Infinite.of_injective (algebraMap ℤ R) Int.cast_injective
  have hnorm_dvd : (Ideal.absNorm v.asIdeal : ℤ) ∣ Algebra.norm ℤ (D : R) :=
    Ideal.absNorm_dvd_norm_of_mem hmem
  have hℓ_abs : ℓ ∣ Ideal.absNorm v.asIdeal :=
    prime_dvd_absNorm_of_span_le v ℓ hℓ hspan
  have hℓ_abs_int : (ℓ : ℤ) ∣ (Ideal.absNorm v.asIdeal : ℤ) := by
    exact_mod_cast hℓ_abs
  have hℓ_norm : (ℓ : ℤ) ∣ Algebra.norm ℤ (D : R) :=
    dvd_trans hℓ_abs_int hnorm_dvd
  have hnorm : Algebra.norm ℤ (D : R) = D ^ Module.finrank ℤ R := by
    simpa using (Algebra.norm_algebraMap (R := ℤ) (S := R) D)
  rw [hnorm] at hℓ_norm
  have hℓ_nat : (ℓ : ℤ) ∣ ((D ^ Module.finrank ℤ R).natAbs : ℤ) :=
    (Int.dvd_natAbs).mpr hℓ_norm
  rw [Int.natAbs_pow] at hℓ_nat
  have hℓnat : ℓ ∣ D.natAbs ^ Module.finrank ℤ R := by
    exact_mod_cast hℓ_nat
  have hℓD' : (ℓ : ℤ) ∣ D :=
    (Int.dvd_natAbs).mp (by exact_mod_cast (hℓ.dvd_of_dvd_pow hℓnat))
  exact hℓD hℓD'


noncomputable def Wshort (a b : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, (a : ℚ), (b : ℚ)⟩

lemma Wshort_isShort (a b : ℤ) : (Wshort a b).IsShortNF := ⟨rfl, rfl, rfl⟩

lemma Wshort_isElliptic (a b : ℤ)
    (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0) :
    (Wshort a b).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have : (Wshort a b).IsShortNF := Wshort_isShort a b
  rw [WeierstrassCurve.Δ_of_isShortNF]
  intro h
  apply hD
  simp [Wshort] at h ⊢
  nlinarith

lemma delta_valuation_eq_one
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal)
    (a b : ℤ)
    (hℓD : ¬ (ℓ : ℤ) ∣ (4 * a ^ 3 + 27 * b ^ 2))
    (h2one : (v.valuation L) (2 : L) = 1) :
    (v.valuation L) (algebraMap ℚ L (Wshort a b).Δ) = 1 := by
  classical
  let R := NumberField.RingOfIntegers L
  let D : ℤ := 4 * a ^ 3 + 27 * b ^ 2
  have hDnotmem : (D : R) ∉ v.asIdeal :=
    intCast_not_mem_of_not_dvd v ℓ hℓ hspan D hℓD
  have hDval : (v.valuation L) (D : L) = 1 := by
    have h :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) (v := v)
        (r := (D : R))).mpr hDnotmem
    simpa only [map_intCast] using h
  have h16 : (v.valuation L) (16 : L) = 1 := by
    have h : (16 : L) = (2 : L) ^ 4 := by norm_num
    rw [h, map_pow, h2one, one_pow]
  have hneg16 : (v.valuation L) (-16 : L) = 1 := by
    have h : (-16 : L) = -(16 : L) := by ring
    rw [h, Valuation.map_neg, h16]
  have hΔeq : algebraMap ℚ L (Wshort a b).Δ = (-16 : L) * (D : L) := by
    have : (Wshort a b).IsShortNF := Wshort_isShort a b
    rw [WeierstrassCurve.Δ_of_isShortNF]
    simp [Wshort, D]
  rw [hΔeq, map_mul, hneg16, hDval, one_mul]


theorem quadratic_numberField_killing_core
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ))
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (_hℓ2 : ℓ ≠ 2)
    [NumberField (QAdjoin s)] [DecidableEq (QAdjoin s)]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers (QAdjoin s)))
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers (QAdjoin s))} ≤ v.asIdeal)
    (h2one : (v.valuation (QAdjoin s)) (2 : QAdjoin s) = 1)
    (hΔone : (v.valuation (QAdjoin s))
      (algebraMap ℚ (QAdjoin s) (Wshort a b).Δ) = 1) :
    ∀ P : twoPrimary ((Wshort a b).baseChange (QAdjoin s)),
      (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  classical
  let L := QAdjoin s
  let Wq := Wshort a b
  haveI : Wq.IsElliptic := Wshort_isElliptic a b hD
  have hfin : Module.finrank ℚ L ≤ 2 := by
    simpa [L, QAdjoin] using finrank_adjoin_sq_le_two d s hs
  haveI : (Wq.baseChange L).IsElliptic := inferInstance
  have h1 : (Wq.baseChange L).a₁ = 0 := by simp [Wq, Wshort]
  have h2 : (Wq.baseChange L).a₂ = 0 := by simp [Wq, Wshort]
  have h3 : (Wq.baseChange L).a₃ = 0 := by simp [Wq, Wshort]
  have hA : (v.valuation L) (Wq.baseChange L).a₄ ≤ 1 := by
    have h := HeightOneSpectrum.valuation_le_one (K := L) v
      (algebraMap ℤ (NumberField.RingOfIntegers L) a)
    simpa [Wq, Wshort, L] using h
  have hB : (v.valuation L) (Wq.baseChange L).a₆ ≤ 1 := by
    have h := HeightOneSpectrum.valuation_le_one (K := L) v
      (algebraMap ℤ (NumberField.RingOfIntegers L) b)
    simpa [Wq, Wshort, L] using h
  have hΔ : (v.valuation L) (Wq.baseChange L).Δ = 1 := by
    rw [show (Wq.baseChange L).Δ = algebraMap ℚ L (Wshort a b).Δ from by
      simp [WeierstrassCurve.baseChange, Wq]]
    simpa [L] using hΔone
  have h2v : (v.valuation L) (2 : L) = 1 := h2one
  exact numberField_uniform_killing_of_good_reduction
    (Wq.baseChange L) v ℓ hℓ hfin hspan h1 h2 h3 h2v hA hB hΔ

theorem quadratic_numberField_killing
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ))
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓD : ¬ (ℓ : ℤ) ∣ (4 * a ^ 3 + 27 * b ^ 2))
    [NumberField (QAdjoin s)] [DecidableEq (QAdjoin s)]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers (QAdjoin s)))
    (hspan : Ideal.span {(ℓ : NumberField.RingOfIntegers (QAdjoin s))} ≤ v.asIdeal) :
    ∀ P : twoPrimary ((Wshort a b).baseChange (QAdjoin s)),
      (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  have h2one := two_valuation_eq_one_of_span_le v ℓ hℓ hℓ2 hspan
  have hΔone := delta_valuation_eq_one v ℓ hℓ hspan a b hℓD h2one
  exact quadratic_numberField_killing_core d s hs a b hD ℓ hℓ hℓ2 v hspan h2one hΔone


lemma span_natCast_ne_top
    {L : Type*} [Field L] [NumberField L] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≠ ⊤ := by
  classical
  have : Infinite (NumberField.RingOfIntegers L) :=
    Infinite.of_injective (algebraMap ℤ (NumberField.RingOfIntegers L)) Int.cast_injective
  have hnorm : Ideal.absNorm (Ideal.span {(ℓ : NumberField.RingOfIntegers L)}) =
      ℓ ^ Module.finrank ℤ (NumberField.RingOfIntegers L) :=
    Ideal.absNorm_span_natCast (S := NumberField.RingOfIntegers L) ℓ
  have hpos : 0 < Module.finrank ℤ (NumberField.RingOfIntegers L) := Module.finrank_pos
  have hgt : 1 < Ideal.absNorm (Ideal.span {(ℓ : NumberField.RingOfIntegers L)}) := by
    rw [hnorm]
    exact one_lt_pow' hℓ.one_lt hpos.ne'
  intro htop
  rw [htop, Ideal.absNorm_top] at hgt
  exact lt_irrefl 1 hgt

lemma exists_heightOneSpectrum_span_le
    {L : Type*} [Field L] [NumberField L] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ v : HeightOneSpectrum (NumberField.RingOfIntegers L),
      Ideal.span {(ℓ : NumberField.RingOfIntegers L)} ≤ v.asIdeal := by
  classical
  obtain ⟨m, hm_max, hm_le⟩ :=
    Ideal.exists_le_maximal _ (span_natCast_ne_top (L := L) ℓ hℓ)
  have hℓmem : (ℓ : NumberField.RingOfIntegers L) ∈ m :=
    hm_le (Ideal.subset_span (by simp))
  have hℓ0 : (ℓ : NumberField.RingOfIntegers L) ≠ 0 := by
    exact_mod_cast hℓ.ne_zero
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    rw [hbot] at hℓmem
    exact hℓ0 (by simpa using hℓmem)
  exact ⟨⟨m, hm_max.isPrime, hm_ne_bot⟩, hm_le⟩

theorem exists_quadratic_numberField_uniform_killing
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ))
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓD : ¬ (ℓ : ℤ) ∣ (4 * a ^ 3 + 27 * b ^ 2))
    [DecidableEq (QAdjoin s)] :
    ∃ v : HeightOneSpectrum (NumberField.RingOfIntegers (QAdjoin s)),
      Ideal.span {(ℓ : NumberField.RingOfIntegers (QAdjoin s))} ≤ v.asIdeal ∧
      ∀ P : twoPrimary ((Wshort a b).baseChange (QAdjoin s)),
        (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  classical
  haveI : NumberField (QAdjoin s) := numberField_QAdjoin d s hs
  obtain ⟨v, hv⟩ := exists_heightOneSpectrum_span_le (L := QAdjoin s) ℓ hℓ
  exact ⟨v, hv,
    quadratic_numberField_killing d s hs a b hD ℓ hℓ hℓ2 hℓD v hv⟩

theorem quadratic_uniform_killing_QAdjoin
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ))
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓD : ¬ (ℓ : ℤ) ∣ (4 * a ^ 3 + 27 * b ^ 2))
    [DecidableEq (QAdjoin s)] :
    ∀ P : twoPrimary ((Wshort a b).baseChange (QAdjoin s)),
      (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  classical
  obtain ⟨_v, _hv, hkill⟩ :=
    exists_quadratic_numberField_uniform_killing d s hs a b hD ℓ hℓ hℓ2 hℓD
  exact hkill


theorem quadratic_uniform_killing_Qbar
    (d : ℤ) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = (d : AlgebraicClosure ℚ))
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓD : ¬ (ℓ : ℤ) ∣ (4 * a ^ 3 + 27 * b ^ 2))
    [DecidableEq (QAdjoin s)] [DecidableEq (AlgebraicClosure ℚ)] :
    ∀ P : (Wshort a b).baseChange (AlgebraicClosure ℚ) |>.Point,
      (∃ P_L : (Wshort a b).baseChange (QAdjoin s) |>.Point,
        WeierstrassCurve.Affine.Point.map
          (W' := Wshort a b)
          (IntermediateField.val
            (IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ)))) P_L = P) →
      (∃ m : ℕ, (2 ^ m : ℕ) • P = 0) →
      (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
  classical
  intro P ⟨P_L, hP⟩ ⟨m, hm⟩
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ))
  let f : QAdjoin s →ₐ[ℚ] AlgebraicClosure ℚ := IntermediateField.val L
  have hfinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext h
  have hinj : Function.Injective
      (WeierstrassCurve.Affine.Point.map (W' := Wshort a b) f) :=
    WeierstrassCurve.Affine.Point.map_injective (W' := Wshort a b) (f := f)
  have hmL : (2 ^ m : ℕ) • P_L = 0 := by
    apply hinj
    rw [map_nsmul, hP, hm]
    exact WeierstrassCurve.Affine.Point.map_zero (W' := Wshort a b) f
  have hPL : (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P_L = 0 := by
    have h :=
      quadratic_uniform_killing_QAdjoin d s hs a b hD ℓ hℓ hℓ2 hℓD
        ⟨P_L, ⟨m, hmL⟩⟩
    let H := twoPrimary ((Wshort a b).baseChange (QAdjoin s))
    let PL : H := ⟨P_L, ⟨m, hmL⟩⟩
    have hPLH : (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • PL = 0 := by
      simpa only [PL] using h
    have hval := congrArg (Subtype.val : H → ((Wshort a b).baseChange (QAdjoin s)).Point) hPLH
    rw [AddSubgroup.coe_nsmul] at hval
    simpa [PL] using hval
  have hmap := congrArg (WeierstrassCurve.Affine.Point.map (W' := Wshort a b) f) hPL
  rw [map_nsmul] at hmap
  rw [WeierstrassCurve.Affine.Point.map_zero] at hmap
  simpa [← hP] using hmap


lemma exists_odd_prime_not_dvd (D : ℤ) (hD : D ≠ 0) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ¬ (ℓ : ℤ) ∣ D := by
  obtain ⟨ℓ, hℓge, hℓprime⟩ :=
    Nat.exists_infinite_primes (max 3 (D.natAbs + 1))
  refine ⟨ℓ, hℓprime, ?_, ?_⟩
  · have : 3 ≤ ℓ := le_trans (le_max_left _ _) hℓge
    omega
  · intro hdiv
    have hnat : (ℓ : ℤ) ∣ (D.natAbs : ℤ) := (Int.dvd_natAbs).mpr hdiv
    have hnat' : ℓ ∣ D.natAbs := by exact_mod_cast hnat
    have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
    have hle : ℓ ≤ D.natAbs := Nat.le_of_dvd hpos hnat'
    have hge : D.natAbs + 1 ≤ ℓ := le_trans (le_max_right _ _) hℓge
    omega

noncomputable def inQAdjoin (a b : ℤ) (s : AlgebraicClosure ℚ)
    (P : ((Wshort a b).baseChange (AlgebraicClosure ℚ)).Point) : Prop :=
  letI := Classical.decEq (QAdjoin s)
  letI := Classical.decEq (AlgebraicClosure ℚ)
  ∃ P_L : ((Wshort a b).baseChange (QAdjoin s)).Point,
    WeierstrassCurve.Affine.Point.map
      (W' := Wshort a b)
      (IntermediateField.val
        (IntermediateField.adjoin ℚ ({s} : Set (AlgebraicClosure ℚ)))) P_L = P

theorem uniform_twoPrimary_killing_quadratic
    (a b : ℤ) (hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0) :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    ∃ M_E : ℕ, 0 < M_E ∧
      ∀ (d : ℤ) (s : AlgebraicClosure ℚ),
        s ^ 2 = (d : AlgebraicClosure ℚ) →
        ∀ P : ((Wshort a b).baseChange (AlgebraicClosure ℚ)).Point,
          inQAdjoin a b s P →
          (∃ k : ℕ, (2 ^ k : ℕ) • P = 0) →
          (M_E : ℤ) • P = 0 := by
  classical
  let D : ℤ := 4 * a ^ 3 + 27 * b ^ 2
  have hDq : (D : ℚ) = 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 := by
    simp only [D]
    push_cast
    ring
  have hDint : D ≠ 0 := by
    intro h
    apply hD
    rw [← hDq, h]
    norm_num
  obtain ⟨ℓ, hℓ, hℓ2, hℓD⟩ := exists_odd_prime_not_dvd D hDint
  let M_E : ℕ := 2 ^ (2 * ℓ ^ 2 + 1)
  have hMpos : 0 < M_E := by
    dsimp [M_E]
    exact pow_pos (by norm_num) _
  refine ⟨M_E, hMpos, ?_⟩
  intro d s hs P hP hpow
  letI := Classical.decEq (AlgebraicClosure ℚ)
  letI := Classical.decEq (QAdjoin s)
  have hkill : (2 ^ (2 * ℓ ^ 2 + 1) : ℕ) • P = 0 := by
    apply quadratic_uniform_killing_Qbar d s hs a b hD ℓ hℓ hℓ2
    · exact hℓD
    · exact hP
    · exact hpow
  rw [show (M_E : ℤ) = (2 ^ (2 * ℓ ^ 2 + 1) : ℤ) by simp [M_E]]
  exact hkill


end Step2Quadratic

end EllipticCoverage.M4Torsion
