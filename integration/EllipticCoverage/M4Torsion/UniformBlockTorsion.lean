-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import EllipticCoverage.M4Torsion.QbarQuadraticTorsion
public import EllipticCoverage.M4Char0.BlockBoundsD56
public import EllipticCoverage.M4Char0.BlockCountLemmas
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Int.Associated

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option warn.classDefReducibility false

open Finset Polynomial
open scoped BigOperators Classical

namespace EllipticCoverage.M4Torsion

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open EllipticCoverage.M4Char0 (Qbar CharZeroCurve)

noncomputable section

/-- `CharZeroCurve a b` and the base change of `Wshort a b` to the algebraic closure agree. -/
lemma CharZeroCurve_eq_baseChange (a b : ℤ) :
    (CharZeroCurve a b) = (Wshort a b).baseChange Qbar := by
  ext <;> simp [CharZeroCurve, EllipticCoverage.M1TwoTorsionSemaev.shortWeierstrass, Wshort,
    WeierstrassCurve.baseChange]

/-- The short Weierstrass curve over `Qbar` is elliptic when the discriminant is nonzero. -/
lemma isElliptic_CharZeroCurve (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (CharZeroCurve a b).IsElliptic := by
  have hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by
    intro h
    apply hΔ
    have h' : ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      exact h
    exact_mod_cast h'
  haveI : (Wshort a b).IsElliptic := Wshort_isElliptic a b hD
  exact (CharZeroCurve_eq_baseChange a b).symm ▸
    (inferInstance : ((Wshort a b).baseChange Qbar).IsElliptic)

/-- The discriminant of `Wshort a b` over `ℚ` is nonzero when its integer form is. -/
lemma discriminant_ne_zero_of_int (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by
  intro h
  apply hΔ
  have h' : ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    exact h
  exact_mod_cast h'

/-- The base change of `Wshort a b` to `Qbar`. -/
noncomputable def baseChangeCurve (a b : ℤ) : WeierstrassCurve.Affine Qbar :=
  (Wshort a b).baseChange Qbar

/-- The additive equivalence from `baseChangeCurve a b` to `CharZeroCurve a b`. -/
noncomputable def baseChangeEquiv (a b : ℤ) :
    (baseChangeCurve a b).Point ≃+ (CharZeroCurve a b).Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve.Affine Qbar => V.Point)
    (CharZeroCurve_eq_baseChange a b).symm

/-- The bound from `uniform_twoPrimary_killing_quadratic`, made a standalone `def`. -/
noncomputable def killingBound (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ℕ :=
  Classical.choose
    (uniform_twoPrimary_killing_quadratic a b (discriminant_ne_zero_of_int a b hΔ))

lemma killingBound_pos (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    0 < killingBound a b hΔ :=
  (Classical.choose_spec
    (uniform_twoPrimary_killing_quadratic a b (discriminant_ne_zero_of_int a b hΔ))).1

lemma killingBound_spec (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∀ (d : ℤ) (s : Qbar), s ^ 2 = (d : Qbar) →
      ∀ P : (baseChangeCurve a b).Point,
        EllipticCoverage.M4Torsion.inQAdjoin a b s P →
        (∃ k : ℕ, (2 ^ k : ℕ) • P = 0) →
        (killingBound a b hΔ : ℤ) • P = 0 :=
  (Classical.choose_spec
    (uniform_twoPrimary_killing_quadratic a b (discriminant_ne_zero_of_int a b hΔ))).2

/-- The torsion set used in the construction, transported to `CharZeroCurve a b`. -/
noncomputable def torsionSet (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Finset (CharZeroCurve a b).Point := by
  classical
  have hD := discriminant_ne_zero_of_int a b hΔ
  haveI hWshort : (Wshort a b).IsElliptic := Wshort_isElliptic a b hD
  haveI : (baseChangeCurve a b).IsElliptic := by
    unfold baseChangeCurve
    infer_instance
  let M_E : ℕ := killingBound a b hΔ
  have hMpos : 0 < M_E := killingBound_pos a b hΔ
  have hMn : (M_E : ℤ) ≠ 0 := by exact_mod_cast hMpos.ne'
  haveI : Finite (AddSubgroup.torsionBy (baseChangeCurve a b).Point (M_E : ℤ)) :=
    WeierstrassCurve.finite_torsionBy (K := Qbar) (baseChangeCurve a b) hMn
  letI : Fintype (AddSubgroup.torsionBy (baseChangeCurve a b).Point (M_E : ℤ)) :=
    Fintype.ofFinite _
  let e : (baseChangeCurve a b).Point ≃+ (CharZeroCurve a b).Point := baseChangeEquiv a b
  exact Finset.univ.image
    (fun P : AddSubgroup.torsionBy (baseChangeCurve a b).Point (M_E : ℤ) => e (P : (baseChangeCurve a b).Point))

/-- Membership in `torsionSet` is exactly being killed by `killingBound`. -/
lemma mem_torsionSet_iff {a b : ℤ} {hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0}
    {P : (CharZeroCurve a b).Point} :
    P ∈ torsionSet a b hΔ ↔
      ∃ Q : (baseChangeCurve a b).Point,
        (killingBound a b hΔ : ℤ) • Q = 0 ∧ baseChangeEquiv a b Q = P := by
  classical
  unfold torsionSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q : (baseChangeCurve a b).Point), ?_, rfl⟩
    exact Q.2
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨⟨Q, ?_⟩, rfl⟩
    exact hQ

noncomputable def sqrtInt (e : ℤ) : Qbar :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (e : Qbar) (n := 2) (by norm_num))

lemma sqrtInt_sq (e : ℤ) : (sqrtInt e) ^ 2 = (e : Qbar) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (e : Qbar) (n := 2) (by norm_num))

lemma isIntegral_sqrtInt (e : ℤ) : IsIntegral ℚ (sqrtInt e) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (e : ℚ), monic_X_pow_sub_C (e : ℚ) (by norm_num), ?_⟩
  show Polynomial.aeval (sqrtInt e) (Polynomial.X ^ 2 - Polynomial.C (e : ℚ)) = 0
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [sqrtInt_sq]
  norm_num

lemma normal_adjoin_sqrtInt (e : ℤ) :
    Normal ℚ ↥(IntermediateField.adjoin ℚ ({(sqrtInt e)} : Set Qbar)) := by
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (e : ℚ)
  have hp : p.Monic := monic_X_pow_sub_C (e : ℚ) (by norm_num)
  have hsplit : (p.map (algebraMap ℚ Qbar)).Splits := IsAlgClosed.splits _
  have hSF : Polynomial.IsSplittingField ℚ
      ↥(IntermediateField.adjoin ℚ (p.rootSet Qbar)) p :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have hEq : IntermediateField.adjoin ℚ (p.rootSet Qbar) =
      IntermediateField.adjoin ℚ ({(sqrtInt e)} : Set Qbar) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hpx : Polynomial.aeval x p = 0 := (Polynomial.Monic.mem_rootSet hp).mp hx
      have hx2 : x ^ 2 = (e : Qbar) := by
        exact sub_eq_zero.mp (by simpa [p] using hpx)
      rcases eq_or_eq_neg_of_sq_eq_sq x (sqrtInt e) (by rw [hx2, sqrtInt_sq]) with h | h
      · rw [h]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · rw [h]
        exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      apply IntermediateField.subset_adjoin
      apply (Polynomial.Monic.mem_rootSet hp).mpr
      simpa [p] using (sub_eq_zero.mpr (sqrtInt_sq e))
  rw [← hEq]
  haveI := hSF
  exact Normal.of_isSplittingField p

noncomputable def multiquadraticField (D : Finset ℤ) : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ (Set.range (fun e : ↥D => sqrtInt (e : ℤ)))

lemma finiteDimensional_multiquadraticField (D : Finset ℤ) :
    FiniteDimensional ℚ ↥(multiquadraticField D) := by
  haveI : Fintype ↥D := Finset.fintypeCoeSort D
  haveI : Finite (Set.range (fun e : ↥D => sqrtInt (e : ℤ))) := Finite.Set.finite_range _
  exact IntermediateField.finiteDimensional_adjoin
    (S := Set.range (fun e : ↥D => sqrtInt (e : ℤ)))
    (by rintro x ⟨e, rfl⟩; exact isIntegral_sqrtInt (e : ℤ))

lemma normal_multiquadraticField (D : Finset ℤ) :
    Normal ℚ ↥(multiquadraticField D) := by
  have hEq : multiquadraticField D =
      ⨆ e : ↥D, IntermediateField.adjoin ℚ ({(sqrtInt (e : ℤ))} : Set Qbar) := by
    rw [multiquadraticField, ← IntermediateField.adjoin_iUnion]
    congr 1
    ext x
    simp
  rw [hEq]
  haveI : ∀ e : ↥D, Normal ℚ ↥(IntermediateField.adjoin ℚ
      ({(sqrtInt (e : ℤ))} : Set Qbar)) :=
    fun e => normal_adjoin_sqrtInt (e : ℤ)
  exact IntermediateField.normal_iSup ℚ Qbar _

lemma isGalois_multiquadraticField (D : Finset ℤ) :
    IsGalois ℚ ↥(multiquadraticField D) := by
  haveI := finiteDimensional_multiquadraticField D
  rw [isGalois_iff]
  constructor
  · exact Algebra.IsSeparable.of_integral ℚ ↥(multiquadraticField D)
  · exact normal_multiquadraticField D

variable (a b : ℤ)

lemma sK_mem (D : Finset ℤ) (e : ↥D) :
    sqrtInt (e : ℤ) ∈ multiquadraticField D := by
  apply IntermediateField.subset_adjoin
  exact Set.mem_range_self e

noncomputable def sK (D : Finset ℤ) (e : ↥D) : ↥(multiquadraticField D) :=
  ⟨sqrtInt (e : ℤ), sK_mem D e⟩

lemma sK_val (D : Finset ℤ) (e : ↥D) :
    (IntermediateField.val (multiquadraticField D)) (sK D e) = sqrtInt (e : ℤ) := rfl

lemma sK_sq (D : Finset ℤ) (e : ↥D) :
    (sK D e) ^ 2 = algebraMap ℚ ↥(multiquadraticField D) (e : ℚ) := by
  apply Subtype.ext
  show ((IntermediateField.val (multiquadraticField D)) (sK D e)) ^ 2 =
    (IntermediateField.val (multiquadraticField D))
      (algebraMap ℚ ↥(multiquadraticField D) (e : ℚ))
  rw [sK_val]
  simp [sqrtInt_sq]

lemma sK_ne_zero (D : Finset ℤ) (e : ↥D) (he : (e : ℤ) ≠ 0) :
    sK D e ≠ 0 := by
  intro h
  have h1 : (sqrtInt (e : ℤ) : Qbar) = 0 := by
    simpa [sK] using congrArg (fun x : ↥(multiquadraticField D) => (x : Qbar)) h
  have h2 : ((e : ℤ) : Qbar) = 0 := by
    rw [← sqrtInt_sq (e : ℤ), h1]
    simp
  have h3 : (e : ℤ) = 0 := by exact_mod_cast h2
  exact he h3

noncomputable def galAction (D : Finset ℤ) :
    DistribMulAction
      (↥(multiquadraticField D) ≃ₐ[ℚ] ↥(multiquadraticField D))
      ((Wshort a b).baseChange ↥(multiquadraticField D)).Point where
  smul σ P := Point.map (W' := Wshort a b) σ.toAlgHom P
  one_smul P := by
    show Point.map (W' := Wshort a b) (1 : ↥(multiquadraticField D) ≃ₐ[ℚ]
      ↥(multiquadraticField D)).toAlgHom P = P
    cases P with
    | zero => rfl
    | some x y h =>
        rw [Point.map_some, Point.some.injEq]
        constructor
        · simp
        · simp
  mul_smul σ τ P := by
    show Point.map (W' := Wshort a b) (σ * τ).toAlgHom P =
      Point.map (W' := Wshort a b) σ.toAlgHom
        (Point.map (W' := Wshort a b) τ.toAlgHom P)
    rw [Point.map_map (f := τ.toAlgHom) (g := σ.toAlgHom)]
    congr 1
  smul_zero σ := rfl
  smul_add σ P Q := map_add _ _ _

lemma smul_some_eq (D : Finset ℤ) (σ : ↥(multiquadraticField D) ≃ₐ[ℚ]
      ↥(multiquadraticField D))
    {x y : ↥(multiquadraticField D)}
    (h : ((Wshort a b).baseChange ↥(multiquadraticField D)).Nonsingular x y)
    (u : ℤˣ) (hx : σ x = x)
    (hy : σ y = ((u : ℤ) : ↥(multiquadraticField D)) * y) :
    letI := galAction (a := a) (b := b) D
    σ • Point.some x y h = (u : ℤ) • Point.some x y h := by
  letI := galAction (a := a) (b := b) D
  show Point.map (W' := Wshort a b) σ.toAlgHom (Point.some x y h) =
    (u : ℤ) • Point.some x y h
  rw [Point.map_some]
  have hx' : σ.toAlgHom x = x := hx
  have hy' : σ.toAlgHom y = ((u : ℤ) : ↥(multiquadraticField D)) * y := hy
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_zsmul]
    rw [Point.some.injEq]
    have hy'' : σ.toAlgHom y = y := by simpa using hy'
    exact ⟨hx', hy''⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [neg_one_zsmul, Point.neg_some, Point.some.injEq]
    constructor
    · exact hx'
    · simpa [Wshort] using hy'


abbrev GalK (D : Finset ℤ) :=
  ↥(multiquadraticField D) ≃ₐ[ℚ] ↥(multiquadraticField D)

noncomputable def chiFun (D : Finset ℤ) (e : ↥D) (σ : GalK D) : ℤˣ :=
  if σ (sK D e) = sK D e then 1 else -1

lemma chiFun_spec (D : Finset ℤ) (e : ↥D) (σ : GalK D) :
    σ (sK D e) = ((chiFun D e σ : ℤ) : ↥(multiquadraticField D)) * sK D e := by
  unfold chiFun
  split_ifs with h
  · simp [h]
  · have hsq : (σ (sK D e)) ^ 2 = (sK D e) ^ 2 := by
      rw [← map_pow, sK_sq, AlgEquiv.commutes]
    rcases eq_or_eq_neg_of_sq_eq_sq (σ (sK D e)) (sK D e) hsq with h' | h'
    · exact absurd h' h
    · rw [h']
      push_cast
      ring

lemma chiFun_one (D : Finset ℤ) (e : ↥D) : chiFun D e 1 = 1 := by
  simp [chiFun]

lemma chiFun_mul (D : Finset ℤ) (e : ↥D) (he : (e : ℤ) ≠ 0) (σ τ : GalK D) :
    chiFun D e (σ * τ) = chiFun D e σ * chiFun D e τ := by
  apply Units.ext
  change (chiFun D e (σ * τ) : ℤ) = (chiFun D e σ : ℤ) * (chiFun D e τ : ℤ)
  have hτ := chiFun_spec D e τ
  have hσ := chiFun_spec D e σ
  have h1 : (σ * τ) (sK D e) =
      (((chiFun D e σ : ℤ) * (chiFun D e τ : ℤ) : ℤ) :
        ↥(multiquadraticField D)) * sK D e := by
    rw [AlgEquiv.mul_apply, hτ, map_mul, hσ, map_intCast]
    push_cast
    ring
  have h2 : ((chiFun D e (σ * τ) : ℤ) : ↥(multiquadraticField D)) =
      (((chiFun D e σ : ℤ) * (chiFun D e τ : ℤ) : ℤ) :
        ↥(multiquadraticField D)) := by
    apply mul_right_cancel₀ (sK_ne_zero D e he)
    rw [← chiFun_spec, h1]
  exact Int.cast_injective h2

lemma chiFun_sq (D : Finset ℤ) (e : ↥D) (σ : GalK D) :
    chiFun D e σ * chiFun D e σ = 1 := by
  rcases Int.units_eq_one_or (chiFun D e σ) with h | h <;> simp [h]

noncomputable def chi (D : Finset ℤ) (e : ↥D) (he : (e : ℤ) ≠ 0) :
    GalK D →* ℤˣ where
  toFun := chiFun D e
  map_one' := chiFun_one D e
  map_mul' := chiFun_mul D e he

lemma chi_apply (D : Finset ℤ) (e : ↥D) (he : (e : ℤ) ≠ 0) (σ : GalK D) :
    chi D e he σ = chiFun D e σ := rfl


lemma chi_ne (D : Finset ℤ) (e f : ↥D) (he : (e : ℤ) ≠ 0) (hf : (f : ℤ) ≠ 0)
    (hse : Squarefree (e : ℤ).natAbs) (hsf : Squarefree (f : ℤ).natAbs) (hne : e ≠ f) :
    chi D e he ≠ chi D f hf := by
  intro hchi
  haveI := finiteDimensional_multiquadraticField D
  haveI := isGalois_multiquadraticField D
  let u : ↥(multiquadraticField D) := sK D e / sK D f
  have hfix : ∀ σ : GalK D, σ u = u := by
    intro σ
    have hσe := chiFun_spec D e σ
    have hσf := chiFun_spec D f σ
    have hc : chiFun D f σ = chiFun D e σ := by
      have h := DFunLike.congr_fun hchi σ
      simpa [chi_apply] using h.symm
    show σ (sK D e / sK D f) = sK D e / sK D f
    rw [map_div₀, hσe, hσf, hc]
    have hc0 : ((chiFun D e σ : ℤ) : ↥(multiquadraticField D)) ≠ 0 := by
      rcases Int.units_eq_one_or (chiFun D e σ) with h | h <;> simp [h]
    rw [mul_div_mul_left _ _ hc0]
  have hmem : u ∈ Set.range (algebraMap ℚ ↥(multiquadraticField D)) :=
    (IsGalois.mem_range_algebraMap_iff_fixed u).mpr hfix
  obtain ⟨q, hq⟩ := hmem
  have hu_ne : u ≠ 0 := div_ne_zero (sK_ne_zero D e he) (sK_ne_zero D f hf)
  have hq_ne : q ≠ 0 := by
    intro h
    apply hu_ne
    rw [← hq, h]
    simp
  have hfQ : (f : ℚ) ≠ 0 := by exact_mod_cast hf
  have hu_sq : u ^ 2 = algebraMap ℚ ↥(multiquadraticField D) ((e : ℚ) / (f : ℚ)) := by
    rw [div_pow, sK_sq, sK_sq, ← map_div₀]
  have hu_sq2 : u ^ 2 = algebraMap ℚ ↥(multiquadraticField D) (q ^ 2) := by
    rw [← hq, ← map_pow]
  have hcast : algebraMap ℚ ↥(multiquadraticField D) (q ^ 2) =
      algebraMap ℚ ↥(multiquadraticField D) ((e : ℚ) / (f : ℚ)) := by
    rw [← hu_sq2, hu_sq]
  have hqsq : q ^ 2 = (e : ℚ) / (f : ℚ) := (algebraMap ℚ ↥(multiquadraticField D)).injective hcast
  have hEq : (e : ℚ) = (f : ℚ) * q ^ 2 := by
    rw [hqsq, mul_comm, div_mul_cancel₀ _ hfQ]
  have heq : (e : ℤ) = (f : ℤ) :=
    EllipticCoverage.M4Char0.squarefree_eq_of_rat_sq_ratio (e : ℤ) (f : ℤ) q hse hsf hq_ne hEq
  exact hne (Subtype.ext heq)


noncomputable def charHom (D : Finset ℤ) (hD0 : ∀ e : ↥D, (e : ℤ) ≠ 0) :
    GalK D →* (↥D → ℤˣ) where
  toFun σ e := chi D e (hD0 e) σ
  map_one' := by
    funext e
    exact map_one (chi D e (hD0 e))
  map_mul' := by
    intro σ τ
    funext e
    exact map_mul (chi D e (hD0 e)) σ τ

lemma charHom_injective (D : Finset ℤ) (hD0 : ∀ e : ↥D, (e : ℤ) ≠ 0) :
    Function.Injective (charHom D hD0) := by
  intro σ τ h
  have hsK_eq : ∀ e : ↥D, σ (sK D e) = τ (sK D e) := by
    intro e
    have hchi : chi D e (hD0 e) σ = chi D e (hD0 e) τ := by
      have := congr_fun h e
      simpa [charHom] using this
    have hchi' : chiFun D e σ = chiFun D e τ := by
      simpa [chi_apply] using hchi
    rw [chiFun_spec D e σ, chiFun_spec D e τ, hchi']
  have hφ : σ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := Qbar)
      (K := ↥(multiquadraticField D))
      (s := Set.range (fun e : ↥D => sqrtInt (e : ℤ))) rfl
    intro x hx
    obtain ⟨e, rfl⟩ := hx
    show σ.toAlgHom (sK D e) = τ.toAlgHom (sK D e)
    simpa using hsK_eq e
  exact AlgEquiv.coe_toAlgHom_injective hφ

lemma isPGroup_pi (D : Finset ℤ) : IsPGroup 2 (↥D → ℤˣ) := by
  haveI : Fintype ↥D := Finset.fintypeCoeSort D
  rw [IsPGroup.iff_card]
  refine ⟨D.card, ?_⟩
  rw [Nat.card_pi]
  simp [Nat.card_eq_fintype_card, Fintype.card_units_int]

lemma isPGroup_galK (D : Finset ℤ) (hD0 : ∀ e : ↥D, (e : ℤ) ≠ 0) :
    IsPGroup 2 (GalK D) :=
  (isPGroup_pi D).of_injective (charHom D hD0) (charHom_injective D hD0)

lemma card_galK (D : Finset ℤ) (hD0 : ∀ e : ↥D, (e : ℤ) ≠ 0) :
    ∃ k : ℕ, Nat.card (GalK D) = 2 ^ k := by
  haveI := finiteDimensional_multiquadraticField D
  haveI : Fintype (GalK D) := AlgEquiv.fintype _ _
  exact (isPGroup_galK D hD0).exists_card_eq

lemma block_sum_killed
    (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (M_E : ℕ)
    (hkill : ∀ (d : ℤ) (s : Qbar), s ^ 2 = (d : Qbar) →
      ∀ P : (baseChangeCurve a b).Point,
        EllipticCoverage.M4Torsion.inQAdjoin a b s P →
        (∃ k : ℕ, (2 ^ k : ℕ) • P = 0) → (M_E : ℤ) • P = 0)
    (n : ℕ) (x : Fin n → ℚ) (y : Fin n → Qbar) (d : Fin n → ℤ)
    (hsq : ∀ i, Squarefree (d i).natAbs)
    (hrat : ∀ i, ∃ r : ℚ, y i ^ 2 = (d i : Qbar) * (r : Qbar) ^ 2)
    (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i) (y i))
    (hsum : (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hns i)) = 0)
    (c : ℤ) :
    (M_E : ℤ) • (baseChangeEquiv a b).symm
      (∑ i ∈ Finset.univ.filter (fun i => d i = c),
        Point.some (x i : Qbar) (y i) (hns i)) = 0 := by
  classical
  have hD : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 :=
    discriminant_ne_zero_of_int a b hΔ
  haveI hWshort : (Wshort a b).IsElliptic := Wshort_isElliptic a b hD
  let D : Finset ℤ := Finset.univ.image d
  have hmemD : ∀ i : Fin n, d i ∈ D := fun i =>
    Finset.mem_image_of_mem d (Finset.mem_univ i)
  let eOf : Fin n → ↥D := fun i => ⟨d i, hmemD i⟩
  have hD0 : ∀ e : ↥D, (e : ℤ) ≠ 0 := by
    intro e
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp e.2
    rw [← hi]
    intro hd
    exact (hsq i).ne_zero (by simp [hd])
  haveI : FiniteDimensional ℚ ↥(multiquadraticField D) := finiteDimensional_multiquadraticField D
  haveI : Normal ℚ ↥(multiquadraticField D) := normal_multiquadraticField D
  haveI : IsGalois ℚ ↥(multiquadraticField D) := isGalois_multiquadraticField D
  haveI : Fintype (GalK D) := AlgEquiv.fintype ℚ ↥(multiquadraticField D)
  letI : DistribMulAction (GalK D) ((Wshort a b).baseChange ↥(multiquadraticField D)).Point :=
    galAction (a := a) (b := b) D
  let rOf : Fin n → ℚ := fun i => Classical.choose (hrat i)
  have hrOf : ∀ i, y i ^ 2 = (d i : Qbar) * (rOf i : Qbar) ^ 2 := fun i =>
    Classical.choose_spec (hrat i)
  let vOf : Fin n → ↥(multiquadraticField D) := fun i => algebraMap ℚ ↥(multiquadraticField D) (rOf i) * sK D (eOf i)
  have hvOf_val : ∀ i, (vOf i : Qbar) = (rOf i : Qbar) * sqrtInt (d i) := by
    intro i
    calc
      (vOf i : Qbar) = (rOf i : Qbar) * (sK D (eOf i) : Qbar) := by simp [vOf]
      _ = (rOf i : Qbar) * sqrtInt (d i) := by
        have hs : (sK D (eOf i) : Qbar) = sqrtInt (d i) := rfl
        rw [hs]
  have hvOf_sq : ∀ i, ((vOf i : Qbar)) ^ 2 = (d i : Qbar) * (rOf i : Qbar) ^ 2 := by
    intro i
    rw [hvOf_val, mul_pow, sqrtInt_sq]
    ring
  let yK : Fin n → ↥(multiquadraticField D) := fun i =>
    if y i = (vOf i : Qbar) then vOf i else -vOf i
  have hyK_val : ∀ i, (yK i : Qbar) = y i := by
    intro i
    by_cases h : y i = (vOf i : Qbar)
    · have hyK : yK i = vOf i := by
        dsimp [yK]
        exact ite_eq_left h
      rw [hyK, h]
    · have hsq' : (y i) ^ 2 = ((vOf i : Qbar)) ^ 2 := by
        rw [hrOf i, hvOf_sq i]
      rcases eq_or_eq_neg_of_sq_eq_sq (y i) (vOf i : Qbar) hsq' with h' | h'
      · exact absurd h' h
      · have hyK : yK i = -vOf i := by
          dsimp [yK]
          exact ite_eq_right h
        rw [hyK, h']
        simp
  have hEq : CharZeroCurve a b = ((Wshort a b)⁄Qbar) := CharZeroCurve_eq_baseChange a b
  have hnsW : ∀ i, ((Wshort a b)⁄Qbar).Nonsingular (x i) (y i) := by
    intro i
    exact hEq ▸ hns i
  have hnsK : ∀ i, ((Wshort a b).baseChange ↥(multiquadraticField D)).Nonsingular
      (algebraMap ℚ ↥(multiquadraticField D) (x i)) (yK i) := by
    intro i
    apply (WeierstrassCurve.Affine.baseChange_nonsingular (W := Wshort a b)
      (f := IntermediateField.val (multiquadraticField D)) (fun p q h => Subtype.ext h)
      (algebraMap ℚ ↥(multiquadraticField D) (x i)) (yK i)).mp
    have hxval : (IntermediateField.val (multiquadraticField D))
        (algebraMap ℚ ↥(multiquadraticField D) (x i)) = (x i : Qbar) := by simp
    have hyval : (IntermediateField.val (multiquadraticField D)) (yK i) = (y i : Qbar) := hyK_val i
    rw [hxval, hyval]
    exact hnsW i
  let P : Fin n → ((Wshort a b).baseChange ↥(multiquadraticField D)).Point := fun i =>
    Point.some (algebraMap ℚ ↥(multiquadraticField D) (x i)) (yK i) (hnsK i)
  let T : ↥D → ((Wshort a b).baseChange ↥(multiquadraticField D)).Point := fun e =>
    ∑ i ∈ Finset.univ.filter (fun i => eOf i = e), P i
  have hxK : ∀ (i : Fin n) (σ : GalK D),
      σ (algebraMap ℚ ↥(multiquadraticField D) (x i)) = algebraMap ℚ ↥(multiquadraticField D) (x i) := by
    intro i σ
    exact σ.commutes (x i)
  have hv_smul : ∀ (i : Fin n) (σ : GalK D),
      σ (vOf i) = ((chi D (eOf i) (hD0 (eOf i)) σ : ℤ) : ↥(multiquadraticField D)) * vOf i := by
    intro i σ
    show σ (algebraMap ℚ ↥(multiquadraticField D) (rOf i) * sK D (eOf i)) =
      ((chi D (eOf i) (hD0 (eOf i)) σ : ℤ) : ↥(multiquadraticField D)) * (algebraMap ℚ ↥(multiquadraticField D) (rOf i) * sK D (eOf i))
    rw [map_mul, σ.commutes, chiFun_spec, chi_apply]
    ring
  have hyK_smul : ∀ (i : Fin n) (σ : GalK D),
      σ (yK i) = ((chi D (eOf i) (hD0 (eOf i)) σ : ℤ) : ↥(multiquadraticField D)) * yK i := by
    intro i σ
    by_cases h : y i = (vOf i : Qbar)
    · simpa [yK, h] using hv_smul i σ
    · have hy : yK i = -vOf i := by simp [yK, h]
      rw [hy, map_neg, hv_smul i σ]
      ring
  have hT : ∀ (e : ↥D) (σ : GalK D),
      σ • T e = (chi D e (hD0 e) σ : ℤ) • T e := by
    intro e σ
    dsimp [T]
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hie : eOf i = e := (Finset.mem_filter.mp hi).2
    rw [← hie]
    exact smul_some_eq (a := a) (b := b) D σ (hnsK i)
      (chi D (eOf i) (hD0 (eOf i)) σ) (hxK i σ) (hyK_smul i σ)
  have hfib : (∑ e : ↥D, T e) = ∑ i : Fin n, P i := by
    simpa [T] using
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := eOf) (f := P) (fun i _ => Finset.mem_univ (eOf i)))
  have hsymm_sum : (baseChangeEquiv a b).symm
      (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hns i)) =
      ∑ i : Fin n, Point.some (x i : Qbar) (y i) (hnsW i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Point.cast_some (CharZeroCurve_eq_baseChange a b) (hns i)
  have hsumQ : (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hnsW i)) = 0 := by
    rw [← hsymm_sum, hsum]
    exact map_zero (baseChangeEquiv a b).symm
  have hmapP : ∀ i : Fin n,
      Point.map (W' := Wshort a b) (IntermediateField.val (multiquadraticField D)) (P i) =
      Point.some (x i : Qbar) (y i) (hnsW i) := by
    intro i
    rw [Point.map_some]
    rw [Point.some.injEq]
    exact ⟨by simp, hyK_val i⟩
  have hsumK : (∑ e : ↥D, T e) = 0 := by
    apply Point.map_injective (f := IntermediateField.val (multiquadraticField D))
    rw [hfib, Point.map_zero]
    rw [map_sum]
    calc
      (∑ i : Fin n, Point.map (W' := Wshort a b) (IntermediateField.val (multiquadraticField D)) (P i))
          = ∑ i : Fin n, Point.some (x i : Qbar) (y i) (hnsW i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hmapP i
      _ = 0 := hsumQ
  have hcard : ∃ k : ℕ, Fintype.card (GalK D) = 2 ^ k := by
    have h := card_galK D hD0
    simpa [Nat.card_eq_fintype_card] using h
  obtain ⟨k, hk⟩ := hcard
  have hquad : ∀ (e : ↥D) (σ : GalK D),
      ((chi D e (hD0 e) σ : ℤ) * (chi D e (hD0 e) σ : ℤ)) = 1 := by
    intro e σ
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) (chiFun_sq D e σ)
    simpa only [chi_apply, Units.val_mul, Units.val_one] using h
  have horth : ∀ (e f : ↥D), e ≠ f →
      (∑ σ : GalK D, ((chi D e (hD0 e) σ : ℤ) * (chi D f (hD0 f) σ : ℤ))) = 0 := by
    intro e f hne
    have hse : Squarefree (e : ℤ).natAbs := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp e.2
      rw [← hi]
      exact hsq i
    have hsf : Squarefree (f : ℤ).natAbs := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp f.2
      rw [← hj]
      exact hsq j
    exact EllipticCoverage.M2GoodRedTorsion.quadratic_sum_orthogonal
      (χ := chi D e (hD0 e)) (ψ := chi D f (hD0 f))
      (fun σ => chiFun_sq D f σ)
      (chi_ne D e f (hD0 e) (hD0 f) hse hsf hne)
  have hTkill : ∀ e : ↥D, (2 ^ k : ℕ) • T e = 0 := by
    intro e
    have h := EllipticCoverage.M2GoodRedTorsion.block_sum_smul_zero
      (G := GalK D) (A := ((Wshort a b)⁄↥(multiquadraticField D)).Point)
      (ι := ↥D) T (fun e => chi D e (hD0 e)) hT hsumK horth hquad e
    rw [hk] at h
    have h' : ((2 ^ k : ℕ) : ℤ) • T e = 0 := by simpa using h
    simpa only [natCast_zsmul] using h' 
  have hsymm_filt : (baseChangeEquiv a b).symm
      (∑ i ∈ Finset.univ.filter (fun i => d i = c),
        Point.some (x i : Qbar) (y i) (hns i)) =
      ∑ i ∈ Finset.univ.filter (fun i => d i = c),
        Point.some (x i : Qbar) (y i) (hnsW i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Point.cast_some (CharZeroCurve_eq_baseChange a b) (hns i)
  by_cases hc : c ∈ D
  · let e : ↥D := ⟨c, hc⟩
    have hfilter : Finset.univ.filter (fun i : Fin n => eOf i = e) =
        Finset.univ.filter (fun i : Fin n => d i = c) := by
      apply Finset.filter_congr
      intro i _
      constructor
      · intro hi
        simpa [e, eOf] using congrArg (fun z : ↥D => (z : ℤ)) hi
      · intro hi
        apply Subtype.ext
        simpa [e, eOf] using hi
    have hmapT : Point.map (W' := Wshort a b)
        (IntermediateField.val (multiquadraticField D)) (T e) =
        ∑ i ∈ Finset.univ.filter (fun i => d i = c),
          Point.some (x i : Qbar) (y i) (hnsW i) := by
      dsimp [T]
      rw [map_sum, hfilter]
      apply Finset.sum_congr rfl
      intro i _
      exact hmapP i
    have hkillMap : (2 ^ k : ℕ) •
        Point.map (W' := Wshort a b)
          (IntermediateField.val (multiquadraticField D)) (T e) = 0 := by
      rw [← map_nsmul, hTkill e, Point.map_zero]
    let L : IntermediateField ℚ Qbar :=
      IntermediateField.adjoin ℚ ({sqrtInt c} : Set Qbar)
    let sL : L := ⟨sqrtInt c,
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    let fL : L →ₐ[ℚ] Qbar := IntermediateField.val L
    let xL : Fin n → L := fun i => algebraMap ℚ L (x i)
    let yL : Fin n → L := fun i =>
      if h : d i = c then
        if y i = (rOf i : Qbar) * sqrtInt c then (rOf i : L) * sL
        else -((rOf i : L) * sL)
      else 0
    have hyL_val : ∀ i, d i = c → (yL i : Qbar) = y i := by
      intro i hdi
      have hsq : (y i) ^ 2 = ((rOf i : Qbar) * sqrtInt c) ^ 2 := by
        rw [hrOf i, hdi, mul_pow, sqrtInt_sq]
        ring
      by_cases h : y i = (rOf i : Qbar) * sqrtInt c
      · have hy : yL i = (rOf i : L) * sL := by
          dsimp [yL]
          rw [ite_eq_left hdi]
          exact ite_eq_left h
        rw [hy]
        simpa [sL] using h.symm
      · have hy : yL i = -((rOf i : L) * sL) := by
          dsimp [yL]
          rw [ite_eq_left hdi]
          exact ite_eq_right h
        rcases eq_or_eq_neg_of_sq_eq_sq (y i)
          ((rOf i : Qbar) * sqrtInt c) hsq with h' | h'
        · exact absurd h' h
        · rw [hy]
          simpa [sL] using h'.symm
    have hnsL : ∀ i, d i = c → ((Wshort a b)⁄L).Nonsingular (xL i) (yL i) := by
      intro i hdi
      apply (WeierstrassCurve.Affine.baseChange_nonsingular (W := Wshort a b)
        (f := fL) (fun p q h => Subtype.ext h) (xL i) (yL i)).mp
      have hxL : fL (xL i) = (x i : Qbar) := by simp [fL, xL]
      have hyL : fL (yL i) = y i := by
        simpa [fL] using hyL_val i hdi
      rw [hxL, hyL]
      exact hnsW i
    let P_L : Fin n → ((Wshort a b).baseChange L).Point := fun i =>
      if h : d i = c then
        Point.some (xL i) (yL i) (hnsL i h)
      else 0
    let Psum : ((Wshort a b).baseChange L).Point :=
      ∑ i ∈ Finset.univ.filter (fun i => d i = c), P_L i
    have hmapPL : Point.map (W' := Wshort a b) fL Psum =
        ∑ i ∈ Finset.univ.filter (fun i => d i = c),
          Point.some (x i : Qbar) (y i) (hnsW i) := by
      dsimp [Psum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hdi : d i = c := (Finset.mem_filter.mp hi).2
      simp [P_L, hdi, Point.map_some,
        show fL (xL i) = (x i : Qbar) from by simp [fL, xL],
        show fL (yL i) = y i from by simpa [fL] using hyL_val i hdi]
    have hin : EllipticCoverage.M4Torsion.inQAdjoin a b (sqrtInt c)
        (Point.map (W' := Wshort a b)
          (IntermediateField.val (multiquadraticField D)) (T e)) := by
      refine ⟨Psum, ?_⟩
      change Point.map (W' := Wshort a b) fL Psum = _
      rw [hmapPL, ← hmapT]
    have hkillP : (M_E : ℤ) • Point.map (W' := Wshort a b)
        (IntermediateField.val (multiquadraticField D)) (T e) = 0 :=
      hkill c (sqrtInt c) (sqrtInt_sq c)
        (Point.map (W' := Wshort a b)
          (IntermediateField.val (multiquadraticField D)) (T e))
        hin ⟨k, hkillMap⟩
    rw [hsymm_filt]
    rw [← hmapT]
    exact hkillP
  · have hfilter_empty : Finset.univ.filter (fun i : Fin n => d i = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hc (by simpa [hi] using hmemD i)
    rw [hfilter_empty]
    simp

/-- Uniform block torsion data for `CharZeroCurve a b`. -/
noncomputable def uniformBlockTorsionData (a b : ℤ)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    EllipticCoverage.M4Char0.UniformBlockTorsionData a b := by
  classical
  refine
    { T := torsionSet a b hΔ
      zero_mem := ?_
      card_T_pos := ?_
      block_sum_mem := ?_ }
  · rw [mem_torsionSet_iff]
    refine ⟨0, by simp, by simp⟩
  · exact Finset.card_pos.mpr ⟨0, by
      rw [mem_torsionSet_iff]
      exact ⟨0, by simp, by simp⟩⟩
  · intro n x y d hsq hclass hns hsum c
    rw [mem_torsionSet_iff]
    refine ⟨(baseChangeEquiv a b).symm
      (∑ i ∈ Finset.univ.filter (fun i => d i = c),
        Point.some (x i : Qbar) (y i) (hns i)), ?_, ?_⟩
    · exact block_sum_killed a b hΔ (killingBound a b hΔ)
        (killingBound_spec a b hΔ) n x y d hsq hclass hns hsum c
    · exact (baseChangeEquiv a b).apply_symm_apply _

end

end EllipticCoverage.M4Torsion
