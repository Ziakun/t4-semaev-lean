-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

@[expose] public section

/-!
# Atomic single-block counting lemmas (char 0)

This file isolates a handful of self-contained, single-block counting lemmas used by the
characteristic-zero coverage argument.  A *block* is the sub-multiset of a zero-sum tuple lying
in one fixed squareclass `d`; the block sum is required to lie in a fixed torsion set `T`.
-/

open Finset
open scoped BigOperators Classical

namespace EllipticCoverage.M4Char0

open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- The algebraic closure of `ℚ`. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- The short Weierstrass curve `y^2 = x^3 + a x + b` over `Qbar`, as an abbreviation so that
`(CharZeroCurve a b).Point` is definitionally the point type of the short Weierstrass curve. -/
noncomputable abbrev CharZeroCurve (a b : ℤ) : WeierstrassCurve.Affine Qbar :=
  shortWeierstrass (a : Qbar) (b : Qbar)

/-- Integer abscissa tuples of length `n` in `[1,X]` that occur as the `x`-coordinates of a
nonsingular zero-sum tuple on the short Weierstrass curve `y² = x³ + a x + b` over `Qbar`. -/
noncomputable def charZeroAbscissaTuples (a b : ℤ) (X n : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
      ∃ (y : Fin n → Qbar)
        (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
        (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hns i)) = 0

/-- Uniform torsion/block-sum data, with rational abscissae and explicit squarefree squareclass
assignment `d : Fin n → ℤ` (the "Option 1" signature). -/
structure UniformBlockTorsionData (a b : ℤ) where
  T : Finset (CharZeroCurve a b).Point
  zero_mem : 0 ∈ T
  card_T_pos : 0 < T.card
  block_sum_mem : ∀ {n : ℕ} (x : Fin n → ℚ) (y : Fin n → Qbar) (d : Fin n → ℤ),
    (∀ i, Squarefree (d i).natAbs) →
    (∀ i, ∃ r : ℚ, y i ^ 2 = (d i : Qbar) * (r : Qbar) ^ 2) →
    (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)) →
    (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hns i)) = 0 →
    ∀ c : ℤ,
      (∑ i ∈ Finset.univ.filter (fun i => d i = c),
        Point.some (x i : Qbar) (y i) (hns i)) ∈ T

namespace UniformBlockTorsionData

variable {a b : ℤ}

lemma T_nonempty (h : UniformBlockTorsionData a b) : h.T.Nonempty :=
  Finset.card_pos.mp h.card_T_pos

noncomputable def scale (h : UniformBlockTorsionData a b) (u : ℤ) (hu : 1 ≤ u) :
    UniformBlockTorsionData (a * u ^ 4) (b * u ^ 6) := by
  classical
  have huZ : (u : ℤ) ≠ 0 := by omega
  have hu0 : (u : Qbar) ≠ 0 := by exact_mod_cast huZ
  let C : VariableChange Qbar := VariableChange.mk (Units.mk0 (u : Qbar) hu0) 0 0 0
  let W : WeierstrassCurve.Affine Qbar := CharZeroCurve (a * u ^ 4) (b * u ^ 6)
  have hC : C • W = CharZeroCurve a b := by
    apply WeierstrassCurve.ext
    · simp [C, W, CharZeroCurve, shortWeierstrass, variableChange_a₁]
    · simp [C, W, CharZeroCurve, shortWeierstrass, variableChange_a₂]
    · simp [C, W, CharZeroCurve, shortWeierstrass, variableChange_a₃]
    · simp only [C, W, CharZeroCurve, shortWeierstrass, variableChange_a₄,
        Units.val_inv_eq_inv_val, Units.val_mk0] at *
      push_cast
      field_simp
      ring
    · simp only [C, W, CharZeroCurve, shortWeierstrass, variableChange_a₆,
        Units.val_inv_eq_inv_val, Units.val_mk0] at *
      push_cast
      field_simp
      ring
  let e : (CharZeroCurve a b).Point ≃+ W.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve Qbar => V.toAffine.Point) hC.symm).trans
      (addEquivVariableChange W C)
  refine
    { T := h.T.map e.toEquiv.toEmbedding
      zero_mem := ?_
      card_T_pos := ?_
      block_sum_mem := ?_ }
  · rw [Finset.mem_map]
    exact ⟨0, h.zero_mem, by simp⟩
  · rw [Finset.card_map]
    exact h.card_T_pos
  · intro n x y d hsq hclass hns hsum c
    set x' : Fin n → ℚ := fun i => (u : ℚ)⁻¹ ^ 2 * x i with hx'
    set y' : Fin n → Qbar := fun i => (u : Qbar)⁻¹ ^ 3 * y i with hy'
    have hclass' : ∀ i, ∃ r : ℚ, y' i ^ 2 = (d i : Qbar) * (r : Qbar) ^ 2 := by
      intro i
      obtain ⟨r, hr⟩ := hclass i
      refine ⟨(u : ℚ)⁻¹ ^ 3 * r, ?_⟩
      simp only [hy']
      rw [mul_pow, hr]
      push_cast
      ring
    let hns0 : ∀ i, (C • W).toAffine.Nonsingular (x' i : Qbar) (y' i) := fun i => by
      have h := (variableChange_nonsingular (C • W) C⁻¹ (x i : Qbar) (y i)).mpr
        ((inv_smul_smul C W).symm ▸ hns i)
      have h' : (C • W).toAffine.Nonsingular ((↑u)⁻¹ ^ 2 * ↑(x i)) ((↑u)⁻¹ ^ 3 * y i) := by
        simpa only [C, VariableChange.inv_def, Units.val_inv_eq_inv_val, Units.val_mk0,
          mul_zero, zero_mul, add_zero, sub_self, sub_zero, _root_.neg_zero] using h
      have hx : (↑(x' i) : Qbar) = (↑u)⁻¹ ^ 2 * ↑(x i) := by
        simp only [x']
        push_cast
        ring
      have hy : y' i = (↑u)⁻¹ ^ 3 * y i := by simp only [y']
      rw [hx, hy]
      exact h'
    let hns' : ∀ i, (CharZeroCurve a b).Nonsingular (x' i : Qbar) (y' i) :=
      fun i => hC ▸ hns0 i
    let Q : Fin n → (CharZeroCurve a b).Point := fun i =>
      e.symm (Point.some (x i : Qbar) (y i) (hns i))
    have hP : ∀ i, (addEquivVariableChange W C).symm (Point.some (x i : Qbar) (y i) (hns i))
        = Point.some (x' i : Qbar) (y' i) (hns0 i) := by
      intro i
      simp only [coe_addEquivVariableChange_symm, equivVariableChange_symm_some, C,
        VariableChange.inv_def, Point.some.injEq, Units.val_inv_eq_inv_val, Units.val_mk0,
        _root_.neg_zero, zero_mul]
      constructor
      · simp only [hx']
        push_cast
        ring
      · simp only [hy']
        ring
    have hQ : ∀ i, Q i = Point.some (x' i : Qbar) (y' i) (hns' i) := by
      intro i
      dsimp only [Q]
      rw [AddEquiv.symm_trans_apply, hP i]
      rw [AddEquiv.symm_apply_eq, AddEquiv.cast_apply]
      rw [Point.cast_some (V := CharZeroCurve a b) (V' := C • W) hC.symm
        (x := (x' i : Qbar)) (y := y' i) (hns := hns' i)]
    have hsum' : (∑ i, Q i) = 0 := by
      have hmap : e (∑ i, Q i) = 0 := by
        rw [map_sum]
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro i _
        exact AddEquiv.apply_symm_apply e _
      have := congrArg e.symm hmap
      rw [AddEquiv.symm_apply_apply, map_zero (f := e.symm)] at this
      exact this
    have hsum'' : (∑ i, Point.some (x' i : Qbar) (y' i) (hns' i)) = 0 := by
      rw [show (∑ i, Point.some (x' i : Qbar) (y' i) (hns' i)) = ∑ i, Q i from
        Finset.sum_congr rfl (fun i _ => (hQ i).symm), hsum']
    have hblock : (∑ i ∈ Finset.univ.filter (fun i => d i = c), Q i) ∈ h.T := by
      have hb := h.block_sum_mem x' y' d hsq hclass' hns' hsum'' c
      have heq : (∑ i ∈ Finset.univ.filter (fun i => d i = c),
            Point.some (x' i : Qbar) (y' i) (hns' i))
          = ∑ i ∈ Finset.univ.filter (fun i => d i = c), Q i :=
        Finset.sum_congr rfl (fun i _ => (hQ i).symm)
      rwa [heq] at hb
    have hfinal : (∑ i ∈ Finset.univ.filter (fun i => d i = c),
          Point.some (x i : Qbar) (y i) (hns i))
        = e (∑ i ∈ Finset.univ.filter (fun i => d i = c), Q i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (AddEquiv.apply_symm_apply e _).symm
    rw [hfinal]
    exact Finset.mem_map.mpr ⟨_, hblock, rfl⟩

end UniformBlockTorsionData

lemma mem_charZeroAbscissaTuples {a b : ℤ} {X n : ℕ} {x : Fin n → ℤ} :
    x ∈ charZeroAbscissaTuples a b X n ↔
      (∀ i, x i ∈ Finset.Icc (1 : ℤ) (X : ℤ)) ∧
        ∃ (y : Fin n → Qbar)
          (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
          (∑ i : Fin n, Point.some (x i : Qbar) (y i) (hns i)) = 0 := by
  classical
  constructor
  · intro hx
    rw [charZeroAbscissaTuples] at hx
    obtain ⟨hxIcc, y, hns, hsum⟩ := Finset.mem_filter.mp hx
    exact ⟨Fintype.mem_piFinset.mp hxIcc, y, hns, hsum⟩
  · rintro ⟨hxIcc, y, hns, hsum⟩
    rw [charZeroAbscissaTuples]
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hxIcc, y, hns, hsum⟩

/-- **Deliverable 2 — singleton blocks.**  For a fixed finite torsion set `T`, the number of
integer abscissae `x ∈ [1,X]` that occur as the `x`-coordinate of a nonsingular point of `T`
is at most `T.card`: the witnessing point is unique because it is determined by `x`. -/
theorem card_singleton_block_le {a b : ℤ} {X : ℕ}
    (T : Finset (CharZeroCurve a b).Point) :
    ((Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun (x : ℤ) =>
      ∃ (y : Qbar) (hns : (CharZeroCurve a b).Nonsingular (x : Qbar) y),
        Point.some (x : Qbar) y hns ∈ T)).card ≤ T.card := by
  classical
  set S : Finset ℤ :=
    (Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun (x : ℤ) =>
      ∃ (y : Qbar) (hns : (CharZeroCurve a b).Nonsingular (x : Qbar) y),
        Point.some (x : Qbar) y hns ∈ T) with hS
  let F : ℤ → (CharZeroCurve a b).Point := fun x =>
    if h : ∃ (y : Qbar) (hns : (CharZeroCurve a b).Nonsingular (x : Qbar) y),
        Point.some (x : Qbar) y hns ∈ T then
      Point.some (x : Qbar) (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else 0
  have hFmem : ∀ x ∈ S, F x ∈ T := by
    intro x hx
    rw [hS, Finset.mem_filter] at hx
    dsimp only [F]
    split_ifs with h
    · exact Classical.choose_spec (Classical.choose_spec h)
    · exact absurd hx.2 h
  have hFinj : (S : Set ℤ).InjOn F := by
    intro x1 hx1 x2 hx2 hEq
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hx1 hx2
    dsimp only [F] at hEq
    rw [dite_eq_left hx1.2, dite_eq_left hx2.2, Point.some.injEq] at hEq
    exact Int.cast_injective hEq.1
  exact Finset.card_le_card_of_injOn F hFmem hFinj

/-- **Deliverable 3 — pairs summing to zero.**  The number of pairs of integer abscissae in
`[1,X]^2` that lift to nonsingular points `P₁, P₂` with `P₁ + P₂ = 0` is at most `X`, because
`P₁ + P₂ = 0` forces `x₂ = x₁`. -/
theorem card_pair_block_zero_le {a b : ℤ} {X : ℕ} :
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter (fun p =>
      ∃ (y₁ y₂ : Qbar) (h₁ : (CharZeroCurve a b).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve a b).Nonsingular (p.2 : Qbar) y₂),
        Point.some (p.1 : Qbar) y₁ h₁ + Point.some (p.2 : Qbar) y₂ h₂ = 0)).card ≤ X := by
  classical
  set S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter (fun p =>
      ∃ (y₁ y₂ : Qbar) (h₁ : (CharZeroCurve a b).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve a b).Nonsingular (p.2 : Qbar) y₂),
        Point.some (p.1 : Qbar) y₁ h₁ + Point.some (p.2 : Qbar) y₂ h₂ = 0) with hS
  have hx : ∀ p ∈ S, p.2 = p.1 := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    obtain ⟨_, y₁, y₂, h₁, h₂, hsum⟩ := hp
    have hP2 : Point.some (p.2 : Qbar) y₂ h₂ = -Point.some (p.1 : Qbar) y₁ h₁ := by
      have h := hsum
      rw [add_comm] at h
      exact eq_neg_iff_add_eq_zero.mpr h
    rw [Point.neg_some] at hP2
    rw [Point.some.injEq] at hP2
    exact Int.cast_injective hP2.1
  have hmem : ∀ p ∈ S, p.1 ∈ Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    exact (Finset.mem_product.mp hp.1).1
  have hinj : (S : Set (ℤ × ℤ)).InjOn (fun p => p.1) := by
    intro p hp q hq heq
    have hp2 := hx p hp
    have hq2 := hx q hq
    have heq' : p.1 = q.1 := heq
    have : p.2 = q.2 := by rw [hp2, hq2]; exact heq'
    exact Prod.ext heq' this
  have hcard := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc (1 : ℤ) (X : ℤ))
    (fun p => p.1) hmem hinj
  rw [Int.card_Icc] at hcard
  have hX : ((X : ℤ) + 1 - 1).toNat = X := by
    rw [show (X : ℤ) + 1 - 1 = (X : ℤ) by ring, Int.toNat_natCast]
  rw [hX] at hcard
  exact hcard

end EllipticCoverage.M4Char0
