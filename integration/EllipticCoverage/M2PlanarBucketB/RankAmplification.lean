-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-!
# Rank amplification for Basis B

If every maximal minor of a square matrix vanishes, its rows are dependent.
-/

namespace EllipticCoverage.M2PlanarBucketB

open Matrix
open scoped Matrix

/-- A square matrix over a field with linearly independent rows has nonzero
determinant. -/
theorem det_ne_zero_of_linearIndependent_rows
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (h : LinearIndependent K A.row) : A.det ≠ 0 := by
  have hrank : A.rank = Fintype.card ι := h.rank_matrix
  have hrange : Module.finrank K (LinearMap.range A.mulVecLin) = Fintype.card ι := by
    simpa [Matrix.rank] using hrank
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hsum := A.mulVecLin.finrank_range_add_finrank_ker
    have hdom : Module.finrank K (ι → K) = Fintype.card ι := by simp
    omega
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hinj' : Function.Injective A.mulVec := by
    intro x y hxy
    exact hinj hxy
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj'
  exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hunit)

/-- If all maximal minors of a matrix with at least as many rows as columns
vanish, then it has a nonzero kernel vector. -/
theorem exists_mulVec_eq_zero_of_forall_det_submatrix_eq_zero
    {K : Type*} [Field K] {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m ι K)
    (h : ∀ r : ι → m, Function.Injective r → (A.submatrix r id).det = 0) :
    ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = 0 := by
  classical
  by_contra hno
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    apply hno
    exact ⟨v, hv0, by simpa [Matrix.mulVecLin_apply] using hv⟩
  have hrank : A.rank = Fintype.card ι := by
    have hsum := A.mulVecLin.finrank_range_add_finrank_ker
    have hkerfin : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by simp [hker]
    have hdom : Module.finrank K (ι → K) = Fintype.card ι := by simp
    have hrange : Module.finrank K (LinearMap.range A.mulVecLin) = Fintype.card ι := by
      omega
    simpa [Matrix.rank] using hrange
  let s : Set (ι → K) := Set.range A.row
  have hsfin : Module.finrank K (Submodule.span K s) = Fintype.card ι := by
    rw [← A.rank_eq_finrank_span_row]
    exact hrank
  obtain ⟨f, hfmem, _hfspan, hfLI⟩ := Submodule.exists_fun_fin_finrank_span_eq (K := K) s
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let idx : ι → Fin (Module.finrank K (Submodule.span K s)) :=
    fun b => Fin.cast hsfin.symm (e b)
  let f' : ι → (ι → K) := fun b => f (idx b)
  have hidxinj : Function.Injective idx := by
    intro a b hab
    apply e.injective
    exact Fin.cast_injective hsfin.symm hab
  have hf'LI : LinearIndependent K f' := hfLI.comp idx hidxinj
  choose r hr using fun b => hfmem (idx b)
  have hrLI : LinearIndependent K (fun b => A.row (r b)) := by
    rw [show (fun b => A.row (r b)) = f' by funext b; exact hr b]
    exact hf'LI
  have hrinj : Function.Injective r := by
    intro a b hab
    have hff : f (idx a) = f (idx b) := by rw [← hr a, ← hr b, hab]
    exact hidxinj (hfLI.injective hff)
  have hdet0 := h r hrinj
  have hdetne : (A.submatrix r id).det ≠ 0 := by
    apply det_ne_zero_of_linearIndependent_rows
    have hrow : (fun b => (A.submatrix r id).row b) = (fun b => A.row (r b)) := by
      funext b
      rfl
    change LinearIndependent K (fun b => (A.submatrix r id).row b)
    rw [hrow]
    exact hrLI
  exact hdetne hdet0

end EllipticCoverage.M2PlanarBucketB
