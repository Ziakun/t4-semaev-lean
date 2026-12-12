-- SPDX-License-Identifier: Apache-2.0
module

public import T4.SignedSeparation
public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section

/-! ## LocalReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace T4.Reduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

section BaseChange

variable {k k' : Type*} [Field k] [Field k'] [DecidableEq k] [DecidableEq k']

/-- Base change from a field of definition into a larger residue field, allowing
    propositional identification of the equation in the larger field. -/
theorem exists_point_embedding (f : k →+* k') (W : Affine k) (V : Affine k')
    (h : W.map f = V) :
    ∃ j : W.Point →+ V.Point, Function.Injective j ∧
      ∀ Q, (j Q).xCoord = f Q.xCoord ∧ (j Q).yCoord = f Q.yCoord := by
  subst V
  let _ : Algebra k k' := f.toAlgebra
  refine ⟨Point.baseChange (W' := W) k k', Point.map_injective (Algebra.ofId k k'), ?_⟩
  intro Q
  exact ⟨Point.xCoord_map (W := W) (Algebra.ofId k k') Q,
    Point.yCoord_map (W := W) (Algebra.ofId k k') Q⟩

end BaseChange

section Local

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem residue_int_iff (a : v.valuationSubring) (x : ℤ) :
    residue v.valuationSubring a = (x : ResidueField v.valuationSubring) ↔
      v ((a : K) - x) < 1 := by
  rw [← map_intCast (residue v.valuationSubring), ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (v.valuationSubring.subtype (a - x)) < 1 ↔ _
  rw [map_sub, map_intCast]
  rfl

theorem integral_of_mod_int {a : K} {x : ℤ} (h : v (a - x) < 1) : v a ≤ 1 := by
  have hx := (v.mem_valuationSubring_iff (x : K)).mp (intCast_mem v.valuationSubring x)
  simpa only [sub_add_cancel] using v.map_add_le h.le hx

variable [DecidableEq K] [DecidableEq (ResidueField v.valuationSubring)]
    {W : Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]

theorem reduction_coords {P : W.Point} (hP : P ≠ 0) (ha : v P.xCoord ≤ 1) (x y : ℤ) :
    Point.reductionHom v P ≠ 0 ∧
      ((Point.reductionHom v P).xCoord = (x : ResidueField v.valuationSubring) ↔
        v (P.xCoord - x) < 1) ∧
      ((Point.reductionHom v P).yCoord = (y : ResidueField v.valuationSubring) ↔
        v (P.yCoord - y) < 1) := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some a b hab =>
    rw [Point.xCoord_some] at ha
    have hm : Point.some a b hab ∈ W.nonsingularReduction v := by
      rw [nonsingularReduction_eq_top]
      exact AddSubgroup.mem_top _
    have h' := (some_mem_nonsingularReduction_iff v hab ha).mp hm
    rw [Point.reductionHom_some_of_valuation_le_one v hab ha h']
    simp only [Point.xCoord_some, Point.yCoord_some]
    exact ⟨Point.some_ne_zero h', residue_int_iff v _ x, residue_int_iff v _ y⟩

/-- Simultaneous control of coordinates and signs under reduction. -/
theorem reduction_iff {P : W.Point}
    {R : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point}
    (hP : P ≠ 0) (hR : R ≠ 0) (x y : ℤ)
    (hx : R.xCoord = (x : ResidueField v.valuationSubring))
    (hy : R.yCoord = (y : ResidueField v.valuationSubring)) :
    ((Point.reductionHom v P = R ∨ Point.reductionHom v P = -R) ↔ v (P.xCoord - x) < 1) ∧
    (Point.reductionHom v P = R ↔ v (P.xCoord - x) < 1 ∧ v (P.yCoord - y) < 1) := by
  by_cases ha : v P.xCoord ≤ 1
  · obtain ⟨hP', hxx, hyy⟩ := reduction_coords v hP ha x y
    rw [← hx] at hxx
    rw [← hy] at hyy
    rw [← hxx, ← hyy]
    refine ⟨⟨?_, Point.eq_or_eq_neg_of_xCoord_eq hP' hR⟩, ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · rw [h]
      · rw [h, Point.xCoord_neg]
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₁, h₂⟩
      exact Point.eq_of_coords hP' hR h₁ h₂
  · have hzero := (Point.reductionHom_eq_zero_iff v P).mpr (.inr (lt_of_not_ge ha))
    have hnx : ¬v (P.xCoord - x) < 1 := fun h => ha (integral_of_mod_int v h)
    have hn : (0 : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point) ≠ -R := (neg_ne_zero.mpr hR).symm
    simp only [hzero, hnx, Ne.symm hR, hn, or_self, false_and, iff_self, and_self]

end Local

end T4.Reduction
end

/-! ## PadicReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxSynthPendingDepth 5

namespace T4.Reduction

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

def model (R : Type*) [CommRing R] (A B : ℤ) : Affine R := ⟨0, 0, 0, A, B⟩

theorem model_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : ℤ) :
    (model R A B).map f = model S A B := by
  ext <;> simp [model]

theorem padic_residue_char (p : ℕ) [Fact p.Prime] :
    CharP (ResidueField (PadicAlgCl.valued p).v.valuationSubring) p := by
  let v := (PadicAlgCl.valued p).v
  have hp : p.Prime := Fact.out
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (residue v.valuationSubring) p, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff (PadicAlgCl p) v]
  change v (v.valuationSubring.subtype (p : v.valuationSubring)) < 1
  rw [map_natCast]
  change Valued.v (p : PadicAlgCl p) < 1
  rw [PadicAlgCl.valuation_p]
  have hlt : 1 < (p : ℝ≥0) := by exact_mod_cast hp.one_lt
  exact (div_lt_one (zero_lt_one.trans hlt)).mpr hlt

theorem padic_val_lt_one (a : PadicAlgCl p) :
    (PadicAlgCl.valued p).v a < 1 ↔ ‖a‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  rfl

theorem exists_model_reduction {A B : ℤ} [DecidableEq (PadicAlgCl p)]
    (hg : (model (ZMod p) A B).Δ ≠ 0) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (model (PadicAlgCl p) A B).Point →+ G,
      ∃ j : (model (ZMod p) A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) := by
  classical
  let v := (PadicAlgCl.valued p).v
  let W := model (PadicAlgCl p) A B
  let U := model (ZMod p) A B
  let _ : CharP (ResidueField v.valuationSubring) p := padic_residue_char p
  let f := ZMod.castHom (dvd_refl p) (ResidueField v.valuationSubring)
  have hmodel : (model v.valuationSubring A B).baseChange (PadicAlgCl p) = W :=
    model_map _ A B
  have hInt : WeierstrassCurve.IsIntegral v.valuationSubring W :=
    ⟨⟨_, hmodel.symm⟩⟩
  let V := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
  have hUV : U.map f = V := by
    change (model (ZMod p) A B).map f =
      (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    rw [integralModel_eq_of_baseChange_eq hmodel]
    exact (model_map f A B).trans (model_map (residue v.valuationSubring) A B).symm
  have hgood : (integralModel v.valuationSubring W).IsElliptic := by
    constructor
    rw [← residue_ne_zero_iff_isUnit, ← WeierstrassCurve.map_Δ]
    change V.Δ ≠ 0
    rw [← hUV, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff f f.injective).mpr hg
  obtain ⟨j, hj, hc⟩ := exists_point_embedding f U V hUV
  refine ⟨V.Point, inferInstance, Point.reductionHom (W := W) v, j, hj, ?_⟩
  intro P Q hP hQ x hx
  have hjQ : j Q ≠ 0 := fun he => hQ (hj (he.trans (map_zero j).symm))
  have hjx : (j Q).xCoord = (x : ResidueField v.valuationSubring) := by
    rw [(hc Q).1, hx, map_intCast]
  have hjy : (j Q).yCoord = ((Q.yCoord.val : ℤ) : ResidueField v.valuationSubring) := by
    rw [(hc Q).2, Int.cast_natCast, ← map_natCast f, ZMod.natCast_zmod_val]
  have hh := reduction_iff v hP hjQ x (Q.yCoord.val : ℤ) hjx hjy
  rw [Int.cast_natCast] at hh
  rw [← padic_val_lt_one, ← padic_val_lt_one]
  exact hh

end T4.Reduction
end

/-! ## AffineExistence -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve.Affine

theorem short_discriminant_ne_zero {F : Type*} [Field F] [CharZero F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) :
    (shortWeierstrass (A : F) (B : F)).Δ ≠ 0 := by
  have h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun he =>
    hg.2.2 (by rw [he]; exact dvd_zero _)
  have hF : 4 * (A : F) ^ 3 + 27 * (B : F) ^ 2 ≠ 0 := by exact_mod_cast h
  have hd : (shortWeierstrass (A : F) (B : F)).Δ =
      -16 * (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2) := by
    simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hd]
  exact mul_ne_zero (by norm_num) hF

theorem exists_affine_point {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) (x : F) :
    ∃ P : (shortWeierstrass (A : F) (B : F)).Point,
      P ≠ 0 ∧ P.xCoord = x ∧ T4.Separation.xOpt P = some x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + (A : F) * x + B) zero_lt_two
  have hxy : (shortWeierstrass (A : F) (B : F)).Nonsingular x y :=
    (equation_iff_nonsingular_of_Δ_ne_zero (short_discriminant_ne_zero hg)).mp
      ((shortWeierstrass_equation _ _ _ _).mpr hy)
  exact ⟨.some x y hxy, Point.some_ne_zero hxy, Point.xCoord_some hxy, rfl⟩

end T4.Reduction
end

/-! ## GoodReduction -/
section
/-! Reduction of the fixed short Weierstrass model over the algebraic closure of ℚₚ.
The target may be larger than the group of points over the prime field.
The embedding of the latter is injective, also at the self-opposite points. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev

theorem exists_reduction {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point →+ G,
      ∃ j : (M4Core.shortWeierstrassMod p A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) :=
  exists_model_reduction (A := A) (B := B) (p := p) (M4Core.goodPrime_Δ_ne_zero A B p hg)

end T4.Reduction
end
