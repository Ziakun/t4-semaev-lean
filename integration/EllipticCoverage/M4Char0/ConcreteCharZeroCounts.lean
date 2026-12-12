-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import EllipticCoverage.M4Char0.BlockCountLemmas
public import EllipticCoverage.M4Char0.BlockBoundsD456
public import EllipticCoverage.M4Char0.BlockBoundsD56
public import EllipticCoverage.M2SizeVarianceModel.SecondMoment
public import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
public import EllipticCoverage.M3Char0Dyadic.CharZeroRelations
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
open EllipticCoverage.M2SizeVarianceModel
open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

namespace EllipticCoverage.M4Char0

lemma squarefreeCore_ne_zero (z : ℤ) : squarefreeCore z ≠ 0 :=
  (squareRoot_sq_mul_squarefreeCore z).2.ne_zero

lemma squarefree_natAbs_squarefreeCore (z : ℤ) :
    Squarefree (squarefreeCore z).natAbs := by
  rw [Int.squarefree_natAbs]
  exact (squareRoot_sq_mul_squarefreeCore z).2

lemma sqrt_repr_of_curvePoly {a b : ℤ} {x : ℤ} {y : Qbar}
    (hy : y ^ 2 = (curvePoly a b x : Qbar)) :
    ∃ r : ℚ, y ^ 2 = (squarefreeCore (curvePoly a b x) : Qbar) * (r : Qbar) ^ 2 := by
  refine ⟨(squareRoot (curvePoly a b x) : ℚ), ?_⟩
  rw [hy]
  have hz : (((squareRoot (curvePoly a b x) : ℚ) : Qbar) ^ 2) *
      (squarefreeCore (curvePoly a b x) : Qbar) = (curvePoly a b x : Qbar) := by
    have h := congrArg (fun t : ℤ => (t : Qbar))
      (squareRoot_sq_mul_squarefreeCore (curvePoly a b x)).1
    push_cast at h
    simpa using h
  rw [mul_comm]
  exact hz.symm

lemma nonsingular_curvePoly {a b : ℤ} {x : ℤ} {y : Qbar}
    (h : (CharZeroCurve a b).Nonsingular (x : Qbar) y) :
    y ^ 2 = (curvePoly a b x : Qbar) := by
  have hh := (shortWeierstrass_equation (a : Qbar) (b : Qbar) (x : Qbar) y).mp
    (by simpa [CharZeroCurve] using h.1)
  simpa [curvePoly] using hh

lemma block_sum_mem_of_charZero {a b : ℤ} (hTu : UniformBlockTorsionData a b)
    {X n : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ charZeroAbscissaTuples a b X n) :
    ∃ (y : Fin n → Qbar)
      (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
      (∑ i, Point.some (x i : Qbar) (y i) (hns i)) = 0 ∧
      ∀ c : ℤ,
        (∑ i ∈ Finset.univ.filter (fun i => squarefreeCore (curvePoly a b (x i)) = c),
          Point.some (x i : Qbar) (y i) (hns i)) ∈ hTu.T := by
  classical
  obtain ⟨_hxIcc, y, hns, hsum⟩ := mem_charZeroAbscissaTuples.mp hx
  refine ⟨y, hns, hsum, ?_⟩
  let d : Fin n → ℤ := fun i => squarefreeCore (curvePoly a b (x i))
  let x' : Fin n → ℚ := fun i => (x i : ℚ)
  have hns' : ∀ i, (CharZeroCurve a b).Nonsingular (x' i : Qbar) (y i) :=
    fun i => by simpa [x'] using hns i
  have hsq : ∀ i, Squarefree (d i).natAbs :=
    fun i => squarefree_natAbs_squarefreeCore _
  have hclass : ∀ i, ∃ r : ℚ, y i ^ 2 = (d i : Qbar) * (r : Qbar) ^ 2 :=
    fun i => sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns i))
  have hsum' : (∑ i, Point.some (x' i : Qbar) (y i) (hns' i)) = 0 := by
    simpa [x'] using hsum
  have hb := hTu.block_sum_mem x' y d hsq hclass hns' hsum'
  intro c
  simpa [d, x'] using hb c

noncomputable def blockTuples (a b : ℤ) (X s : ℕ)
    (T : Finset (CharZeroCurve a b).Point) : Finset (Fin s → ℤ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
    (∀ i j : Fin s,
      squarefreeCore (curvePoly a b (x i)) = squarefreeCore (curvePoly a b (x j))) ∧
    ∃ (y : Fin s → Qbar)
      (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
      (∑ i : Fin s, Point.some (x i : Qbar) (y i) (hns i)) ∈ T

lemma blockTuples_one_card_le {a b : ℤ} {X : ℕ}
    (T : Finset (CharZeroCurve a b).Point) :
    (blockTuples a b X 1 T).card ≤ T.card := by
  classical
  let S : Finset ℤ :=
    (Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x =>
      ∃ (y : Qbar) (hns : (CharZeroCurve a b).Nonsingular (x : Qbar) y),
        Point.some (x : Qbar) y hns ∈ T)
  have hmap : ∀ x ∈ blockTuples a b X 1 T, x 0 ∈ S := by
    intro x hx
    rw [blockTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hxIcc, _hf, y, hns, hsum⟩ := hx
    refine Finset.mem_filter.mpr ⟨hxIcc 0, ?_⟩
    exact ⟨y 0, hns 0, by simpa using hsum⟩
  have hinj : (blockTuples a b X 1 T : Set (Fin 1 → ℤ)).InjOn (fun x => x 0) := by
    intro x _ y _ hxy
    funext i
    fin_cases i
    exact hxy
  have hcard : (blockTuples a b X 1 T).card ≤ S.card :=
    Finset.card_le_card_of_injOn (fun x : Fin 1 → ℤ => x 0) hmap hinj
  exact hcard.trans (card_singleton_block_le T)

lemma blockTuples_two_zero_card_le {a b : ℤ} {X : ℕ} :
    (blockTuples a b X 2 {0}).card ≤ X := by
  classical
  let S : Finset (ℤ × ℤ) :=
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter (fun p =>
      ∃ (y₁ y₂ : Qbar) (h₁ : (CharZeroCurve a b).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve a b).Nonsingular (p.2 : Qbar) y₂),
        Point.some (p.1 : Qbar) y₁ h₁ + Point.some (p.2 : Qbar) y₂ h₂ = 0))
  have hmap : ∀ x ∈ blockTuples a b X 2 {0}, (x 0, x 1) ∈ S := by
    intro x hx
    rw [blockTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hxIcc, _hf, y, hns, hsum⟩ := hx
    rw [Finset.mem_singleton] at hsum
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxIcc 0, hxIcc 1⟩, ?_⟩
    exact ⟨y 0, y 1, hns 0, hns 1, by simpa [Fin.sum_univ_two] using hsum⟩
  have hinj : (blockTuples a b X 2 {0} : Set (Fin 2 → ℤ)).InjOn
      (fun x => (x 0, x 1)) := by
    intro x _ y _ hxy
    have h0 : x 0 = y 0 := congrArg Prod.fst hxy
    have h1 : x 1 = y 1 := congrArg Prod.snd hxy
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hcard : (blockTuples a b X 2 {0}).card ≤ S.card :=
    Finset.card_le_card_of_injOn (fun x : Fin 2 → ℤ => (x 0, x 1)) hmap hinj
  exact hcard.trans (card_pair_block_zero_le (a := a) (b := b) (X := X))

lemma blockTuples_two_twoTorsion_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u X : ℕ) (t_int : ℤ),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      (hT : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular
        (t_int : Qbar) 0) →
      ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
        {Point.some (t_int : Qbar) 0 hT}).card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := card_pair_block_twoTorsion_le A B hΔ
  refine ⟨C, hCpos, ?_⟩
  intro u X t_int hu hX huX hT
  let S : Finset (ℤ × ℤ) :=
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
      ∃ (y₁ y₂ : Qbar)
        (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
        Point.some (p.1 : Qbar) y₁ h₁ + Point.some (p.2 : Qbar) y₂ h₂ =
        Point.some (t_int : Qbar) 0 hT)
  have hmap : ∀ x ∈ blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some (t_int : Qbar) 0 hT}, (x 0, x 1) ∈ S := by
    intro x hx
    rw [blockTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hxIcc, _hf, y, hns, hsum⟩ := hx
    rw [Finset.mem_singleton] at hsum
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxIcc 0, hxIcc 1⟩, ?_⟩
    exact ⟨y 0, y 1, hns 0, hns 1, by simpa [Fin.sum_univ_two] using hsum⟩
  have hinj : (blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some (t_int : Qbar) 0 hT} : Set (Fin 2 → ℤ)).InjOn
      (fun x => (x 0, x 1)) := by
    intro x _ y _ hxy
    have h0 : x 0 = y 0 := congrArg Prod.fst hxy
    have h1 : x 1 = y 1 := congrArg Prod.snd hxy
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hcard : ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some (t_int : Qbar) 0 hT}).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun x : Fin 2 → ℤ => (x 0, x 1)) hmap hinj
  exact hcard.trans (hC u X t_int hu hX huX hT)


lemma blockTuples_two_nonTwoTorsion_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u X : ℕ) (x_T y_T : Qbar),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      (hT : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular x_T y_T) →
      y_T ≠ 0 →
      ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
        {Point.some x_T y_T hT}).card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := card_pair_block_nonTwoTorsion_le A B hΔ
  refine ⟨C, hCpos, ?_⟩
  intro u X x_T y_T hu hX huX hT hyT
  let S : Finset (ℤ × ℤ) :=
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
      ∃ (y₁ y₂ : Qbar)
        (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
        squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) ≠ 0 ∧
        squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) =
        squarefreeCore (p.2 ^ 3 + A * (u : ℤ) ^ 4 * p.2 + B * (u : ℤ) ^ 6) ∧
        Point.some (p.1 : Qbar) y₁ h₁ + Point.some (p.2 : Qbar) y₂ h₂ =
        Point.some x_T y_T hT)
  have hmap : ∀ x ∈ blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some x_T y_T hT}, (x 0, x 1) ∈ S := by
    intro x hx
    rw [blockTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hxIcc, hf, y, hns, hsum⟩ := hx
    rw [Finset.mem_singleton] at hsum
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxIcc 0, hxIcc 1⟩, ?_⟩
    refine ⟨y 0, y 1, hns 0, hns 1, ?_, ?_, ?_⟩
    · simpa [curvePoly] using squarefreeCore_ne_zero (curvePoly (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) (x 0))
    · simpa [curvePoly] using hf 0 1
    · simpa [Fin.sum_univ_two] using hsum
  have hinj : (blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some x_T y_T hT} : Set (Fin 2 → ℤ)).InjOn (fun x => (x 0, x 1)) := by
    intro x _ y _ hxy
    have h0 : x 0 = y 0 := congrArg Prod.fst hxy
    have h1 : x 1 = y 1 := congrArg Prod.snd hxy
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hcard : ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
      {Point.some x_T y_T hT}).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun x : Fin 2 → ℤ => (x 0, x 1)) hmap hinj
  exact hcard.trans (hC u X x_T y_T hu hX huX hT hyT)


lemma blockTuples_large_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u X s : ℕ)
      (T : Finset (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 3 ≤ s →
      ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X s T).card : ℝ) ≤
        C ^ s * ((T.card : ℝ) + 1) * (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 24) := by
  classical
  obtain ⟨C, hC1, hC⟩ := card_large_block_le A B hΔ
  refine ⟨C, hC1, ?_⟩
  intro u X s T hu hX huX hs
  let S : Finset (Fin s → ℤ) :=
    (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
      (∀ i j : Fin s,
        squarefreeCore (x i ^ 3 + A * (u : ℤ) ^ 4 * x i + B * (u : ℤ) ^ 6) =
        squarefreeCore (x j ^ 3 + A * (u : ℤ) ^ 4 * x j + B * (u : ℤ) ^ 6)) ∧
      ∃ (y : Fin s → Qbar)
        (hns : ∀ i, (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (x i : Qbar) (y i)),
        (∑ i : Fin s, Point.some (x i : Qbar) (y i) (hns i)) ∈ T
  have hsub : blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X s T ⊆ S := by
    intro x hx
    simp only [blockTuples, S, Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    exact ⟨hx.1, by simpa [curvePoly] using hx.2⟩
  have hcard : ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X s T).card : ℝ) ≤
      (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hC u X s T hu hX huX hs)


lemma blockTuples_two_twoTorsion_nonInt_eq_empty {a b : ℤ} {X : ℕ} {x_T : Qbar}
    (hT : (CharZeroCurve a b).Nonsingular x_T 0)
    (hxT : ¬ ∃ t_int : ℤ, x_T = (t_int : Qbar)) :
    blockTuples a b X 2 {Point.some x_T 0 hT} = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [blockTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨_hxIcc, hf, y, hns, hsum⟩ := hx
  rw [Finset.mem_singleton] at hsum
  have hsum' : Point.some ((x 0 : ℤ) : Qbar) (y 0) (hns 0) +
      Point.some ((x 1 : ℤ) : Qbar) (y 1) (hns 1) = Point.some x_T 0 hT := by
    simpa [Fin.sum_univ_two] using hsum
  set d : ℤ := squarefreeCore (curvePoly a b (x 0)) with hd
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d : Qbar) (by norm_num : 0 < 2)
  have hs' : s ^ 2 = (d : Qbar) := by simpa using hs
  obtain ⟨r0, hr0⟩ := sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns 0))
  obtain ⟨r1, hr1⟩ := sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns 1))
  have hf01 : squarefreeCore (curvePoly a b (x 0)) =
      squarefreeCore (curvePoly a b (x 1)) := hf 0 1
  have hy0 : ∃ r : ℚ, y 0 = s * (r : Qbar) := by
    have hsq : (y 0) ^ 2 = (s * (r0 : Qbar)) ^ 2 := by
      rw [hr0, ← hs', mul_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨r0, h⟩
    · exact ⟨-r0, by rw [h]; push_cast; ring⟩
  have hy1 : ∃ r : ℚ, y 1 = s * (r : Qbar) := by
    have hsq : (y 1) ^ 2 = (s * (r1 : Qbar)) ^ 2 := by
      rw [hr1, ← hf01, ← hs', mul_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨r1, h⟩
    · exact ⟨-r1, by rw [h]; push_cast; ring⟩
  obtain ⟨r0', hy0'⟩ := hy0
  obtain ⟨r1', hy1'⟩ := hy1
  exact hxT (twoTorsion_xCoord_isInt_of_sameSquareclass a b (x 0) (x 1)
    (y 0) (y 1) x_T (hns 0) (hns 1) hT hsum' d s hs' r0' r1' hy0' hy1')

lemma blockTuples_nonzero_pair_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u X : ℕ)
      (p : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → p ≠ 0 →
      ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2 {p}).card : ℝ) ≤
        C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
  classical
  obtain ⟨C4, hC4pos, hC4⟩ := blockTuples_two_twoTorsion_card_le A B hΔ
  obtain ⟨C5, hC5pos, hC5⟩ := blockTuples_two_nonTwoTorsion_card_le A B hΔ
  refine ⟨max 1 (max C4 C5), le_max_left _ _, ?_⟩
  intro u X p hu hX huX hp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpow : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 48) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hC4le : C4 ≤ max 1 (max C4 C5) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC5le : C5 ≤ max 1 (max C4 C5) := le_trans (le_max_right _ _) (le_max_right _ _)
  cases p with
  | zero => exact (hp rfl).elim
  | some x_T y_T hT =>
      by_cases hyT : y_T = 0
      · subst hyT
        by_cases hxint : ∃ t_int : ℤ, x_T = (t_int : Qbar)
        · obtain ⟨t_int, rfl⟩ := hxint
          have h := hC4 u X t_int hu hX huX hT
          calc
            ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
                {Point.some ((t_int : Qbar)) 0 hT}).card : ℝ)
                ≤ C4 * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := h
            _ ≤ max 1 (max C4 C5) * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
                exact mul_le_mul_of_nonneg_right hC4le (Real.rpow_nonneg (le_trans zero_le_one hX1) _)
        · have hemp := blockTuples_two_twoTorsion_nonInt_eq_empty (a := A * (u : ℤ) ^ 4)
              (b := B * (u : ℤ) ^ 6) (X := X) hT hxint
          rw [hemp]
          simp only [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
            (Real.rpow_nonneg (le_trans zero_le_one hX1) _)
      · have h := hC5 u X x_T y_T hu hX huX hT hyT
        calc
          ((blockTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2
              {Point.some x_T y_T hT}).card : ℝ)
              ≤ C5 * (X : ℝ) ^ ((1 : ℝ) / 2) := h
          _ ≤ max 1 (max C4 C5) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              exact mul_le_mul_of_nonneg_right hC5le
                (Real.rpow_nonneg (le_trans zero_le_one hX1) _)
          _ ≤ max 1 (max C4 C5) * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
              exact mul_le_mul_of_nonneg_left hXpow (le_trans zero_le_one (le_max_left _ _))


end EllipticCoverage.M4Char0




open Finset
open scoped BigOperators Nat

namespace EllipticCoverage.M3Char0Dyadic

universe u

lemma small_squarefree_card_le (M : ℕ) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0).card ≤ 2 * M := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_erase_of_mem hmem, Int.card_Icc]
  have hval : ((M : ℤ) + 1 - (-(M : ℤ))).toNat = 2 * M + 1 := by
    have h : (M : ℤ) + 1 - (-(M : ℤ)) = (2 * M + 1 : ℤ) := by ring
    rw [h]
    omega
  rw [hval]
  omega

section PerfectMatchings

variable {α : Type u}

def IsPerfectMatching (f : Equiv.Perm α) : Prop :=
  Function.Involutive f ∧ ∀ a, f a ≠ a

abbrev PerfectMatching (α : Type*) : Type _ := {f : Equiv.Perm α // IsPerfectMatching f}

namespace PerfectMatching

noncomputable instance [Fintype α] : Fintype (PerfectMatching α) :=
  Fintype.ofFinite _

instance [DecidableEq α] [Fintype α] : DecidableEq (PerfectMatching α) :=
  inferInstanceAs (DecidableEq {f : Equiv.Perm α // IsPerfectMatching f})

def ofInvolutive {f : α → α} (hinv : Function.Involutive f) (hne : ∀ a, f a ≠ a) :
    PerfectMatching α :=
  ⟨hinv.toPerm f, by
    constructor
    · intro a
      rw [Function.Involutive.coe_toPerm]
      exact hinv a
    · intro a
      rw [Function.Involutive.coe_toPerm]
      exact hne a⟩

@[simp]
theorem apply_apply (D : PerfectMatching α) (x : α) : D.val (D.val x) = x := D.prop.1 x

@[simp]
theorem apply_ne (D : PerfectMatching α) (x : α) : D.val x ≠ x := D.prop.2 x

theorem apply_eq_of_apply_eq (D : PerfectMatching α) {x y : α} (h : D.val x = y) :
    D.val y = x := by
  rw [← h, D.apply_apply]

private theorem apply_ne_and_ne_iff (D : PerfectMatching α) {a b : α} (hab : D.val a = b)
    (x : α) : (D.val x ≠ a ∧ D.val x ≠ b) ↔ (x ≠ a ∧ x ≠ b) := by
  have hba : D.val b = a := D.apply_eq_of_apply_eq hab
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₂ (h ▸ hab), fun h => h₁ (h ▸ hba)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun h => h₂ ?_, fun h => h₁ ?_⟩
    · rw [← hab, ← D.apply_eq_of_apply_eq h]
    · rw [← hba, ← D.apply_eq_of_apply_eq h]

def restrict (D : PerfectMatching α) {a b : α} (hab : D.val a = b) :
    PerfectMatching {x : α // x ≠ a ∧ x ≠ b} :=
  ⟨D.val.subtypePerm (by exact apply_ne_and_ne_iff D hab), fun x => Subtype.ext (D.apply_apply x.val),
    fun x h => D.apply_ne x.val (congrArg Subtype.val h)⟩

@[simp]
theorem restrict_apply_coe (D : PerfectMatching α) {a b : α} (hab : D.val a = b)
    (x : {x : α // x ≠ a ∧ x ≠ b}) : ((D.restrict hab).val x : α) = D.val x := rfl

section Extend

variable [DecidableEq α]
variable {a b : α}

def extendPerm (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) : Equiv.Perm α :=
  Equiv.swap a b * Equiv.Perm.ofSubtype E.val

theorem extendPerm_apply_of_mem (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) {x : α}
    (hx : x ≠ a ∧ x ≠ b) : extendPerm E x = (E.val ⟨x, hx⟩ : α) := by
  have hmem : Equiv.Perm.ofSubtype E.val x = (E.val ⟨x, hx⟩ : α) :=
    Equiv.Perm.ofSubtype_apply_of_mem E.val hx
  have hne := (E.val ⟨x, hx⟩).2
  rw [extendPerm, Equiv.Perm.mul_apply, hmem, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]

theorem extendPerm_apply_left (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    extendPerm E a = b := by
  rw [extendPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_not_mem E.val (by simp), Equiv.swap_apply_left]

theorem extendPerm_apply_right (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    extendPerm E b = a := by
  rw [extendPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_not_mem E.val (by simp), Equiv.swap_apply_right]

def extend (hab : a ≠ b) (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) : PerfectMatching α := by
  refine ⟨extendPerm E, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ≠ a ∧ x ≠ b
    · rw [extendPerm_apply_of_mem E hx, extendPerm_apply_of_mem E (E.val ⟨x, hx⟩).2]
      exact congrArg Subtype.val (E.apply_apply ⟨x, hx⟩)
    · rcases not_and_or.mp hx with hx | hx
      · rw [not_ne_iff.mp hx, extendPerm_apply_left, extendPerm_apply_right]
      · rw [not_ne_iff.mp hx, extendPerm_apply_right, extendPerm_apply_left]
  · by_cases hx : x ≠ a ∧ x ≠ b
    · rw [extendPerm_apply_of_mem E hx]
      exact fun h => E.apply_ne ⟨x, hx⟩ (Subtype.ext h)
    · rcases not_and_or.mp hx with hx | hx
      · rw [not_ne_iff.mp hx, extendPerm_apply_left]; exact hab.symm
      · rw [not_ne_iff.mp hx, extendPerm_apply_right]; exact hab

theorem extend_apply_of_mem (hab : a ≠ b) (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b})
    {x : α} (hx : x ≠ a ∧ x ≠ b) : (extend hab E).val x = (E.val ⟨x, hx⟩ : α) :=
  extendPerm_apply_of_mem E hx

@[simp]
theorem extend_apply_left (hab : a ≠ b) (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    (extend hab E).val a = b := extendPerm_apply_left E

@[simp]
theorem extend_apply_right (hab : a ≠ b) (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    (extend hab E).val b = a := extendPerm_apply_right E

@[simp]
theorem restrict_extend (hab : a ≠ b) (E : PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    (extend hab E).restrict (extend_apply_left hab E) = E := by
  refine Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)
  rw [restrict_apply_coe, extend_apply_of_mem hab E x.2]

@[simp]
theorem extend_restrict (hab : a ≠ b) (D : PerfectMatching α) (h : D.val a = b) :
    extend hab (D.restrict h) = D := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  by_cases hx : x ≠ a ∧ x ≠ b
  · rw [extend_apply_of_mem hab _ hx, restrict_apply_coe]
  · rcases not_and_or.mp hx with hx | hx
    · rw [not_ne_iff.mp hx, extend_apply_left]; exact h.symm
    · rw [not_ne_iff.mp hx, extend_apply_right]
      exact (D.apply_eq_of_apply_eq h).symm

def fiberEquiv (hab : a ≠ b) :
    {D : PerfectMatching α // D.val a = b} ≃ PerfectMatching {x : α // x ≠ a ∧ x ≠ b} where
  toFun D := D.1.restrict D.2
  invFun E := ⟨extend hab E, extend_apply_left hab E⟩
  left_inv D := Subtype.ext (extend_restrict hab D.1 D.2)
  right_inv E := restrict_extend hab E

end Extend

end PerfectMatching

private theorem card_subtype_ne_ne {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hab : a ≠ b) : Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  have hcompl : Fintype.card {x : α // x ≠ a ∧ x ≠ b}
      = Fintype.card {x : α // ¬(x = a ∨ x = b)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_or.symm)
  rw [hcompl, Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne hab]

private theorem even_card_of_nonempty_perfectMatching_aux :
    ∀ (n : ℕ) {α : Type*} [Fintype α], Fintype.card α = n →
      Nonempty (PerfectMatching α) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α _ hcard hne
    classical
    obtain ⟨D⟩ := hne
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, rfl⟩
    obtain ⟨a⟩ := (Fintype.card_pos_iff (α := α)).mp (by omega)
    have hab : a ≠ D.val a := (D.apply_ne a).symm
    have hlt : 1 < Fintype.card α := Fintype.one_lt_card_iff_nontrivial.mpr ⟨a, D.val a, hab⟩
    have hsub : Fintype.card {x : α // x ≠ a ∧ x ≠ D.val a} = n - 2 := by
      rw [card_subtype_ne_ne hab, hcard]
    obtain ⟨r, hr⟩ := ih (n - 2) (by omega) hsub ⟨D.restrict rfl⟩
    exact ⟨r + 1, by omega⟩

theorem even_card_of_nonempty_perfectMatching (α : Type*) [Fintype α]
    (h : Nonempty (PerfectMatching α)) : Even (Fintype.card α) :=
  even_card_of_nonempty_perfectMatching_aux _ rfl h

private theorem card_filter_val_eq_card_perfectMatching_compl {α : Type*} [Fintype α]
    [DecidableEq α] {a b : α} (hba : b ≠ a) :
    (Finset.univ.filter fun D : PerfectMatching α => D.val a = b).card
      = Fintype.card (PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :=
  (Fintype.card_subtype _).symm.trans
    (Fintype.card_congr (PerfectMatching.fiberEquiv hba.symm))

private theorem card_perfectMatching_succ {m : ℕ} (α : Type u) [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2 * (m + 1))
    (ih : ∀ (β : Type u) [Fintype β] [DecidableEq β], Fintype.card β = 2 * m →
      Fintype.card (PerfectMatching β) = (2 * m - 1)‼) :
    Fintype.card (PerfectMatching α) = (2 * (m + 1) - 1)‼ := by
  obtain ⟨a⟩ := (Fintype.card_pos_iff (α := α)).mp (by omega)
  have key : ∀ b ∈ Finset.univ.erase a,
      (Finset.univ.filter fun D : PerfectMatching α => D.val a = b).card = (2 * m - 1)‼ := by
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    rw [card_filter_val_eq_card_perfectMatching_compl hba]
    refine ih (β := (Subtype (fun x : α => x ≠ a ∧ x ≠ b) : Type u)) ?_
    rw [card_subtype_ne_ne hba.symm, hcard]
    omega
  have hmem : ∀ D ∈ (Finset.univ : Finset (PerfectMatching α)),
      D.val a ∈ Finset.univ.erase a :=
    fun D _ => Finset.mem_erase.mpr ⟨D.apply_ne a, Finset.mem_univ _⟩
  have hodd : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have herase : (Finset.univ.erase a).card = 2 * m + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  calc Fintype.card (PerfectMatching α)
      = (Finset.univ : Finset (PerfectMatching α)).card := Finset.card_univ.symm
    _ = ∑ b ∈ Finset.univ.erase a,
          (Finset.univ.filter fun D : PerfectMatching α => D.val a = b).card :=
        Finset.card_eq_sum_card_fiberwise hmem
    _ = (Finset.univ.erase a).card * (2 * m - 1)‼ := Finset.sum_const_nat key
    _ = (2 * m + 1) * (2 * m - 1)‼ := by rw [herase]
    _ = (2 * m + 1)‼ := (Nat.doubleFactorial_add_one (2 * m)).symm
    _ = (2 * (m + 1) - 1)‼ := by rw [hodd]

private theorem card_perfectMatching_aux :
    ∀ (m : ℕ) {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = 2 * m →
      Fintype.card (PerfectMatching α) = (2 * m - 1)‼ := by
  intro m
  induction m with
  | zero =>
    intro α _ _ hcard
    have hα : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    let p : PerfectMatching α := ⟨Equiv.refl α, fun x => hα.elim x, fun x => hα.elim x⟩
    have hcard1 : Fintype.card (PerfectMatching α) = 1 :=
      Fintype.card_eq_one_of_forall_eq (i := p) fun D =>
        Subtype.ext (Equiv.ext fun x => hα.elim x)
    rw [hcard1]
    norm_num [Nat.doubleFactorial]
  | succ m ih =>
    intro α _ _ hcard
    exact card_perfectMatching_succ α hcard fun β _ _ h => ih h

theorem card_perfectMatching (α : Type u) [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * m) : Fintype.card (PerfectMatching α) = (2 * m - 1)‼ :=
  card_perfectMatching_aux m hcard

abbrev Pairing (n : ℕ) := PerfectMatching (Fin n)

theorem perfect_pairings_card_eq_doubleFactorial (m : ℕ) :
    Fintype.card (Pairing (2 * m)) = Nat.doubleFactorial (2 * m - 1) :=
  card_perfectMatching (Fin (2 * m)) (by simp)

end PerfectMatchings

section PartitionBridge

variable {α : Type u} [Fintype α] [DecidableEq α]

def matchingSetoid (D : PerfectMatching α) : Setoid α where
  r a b := b = a ∨ b = D.val a
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact Or.inl rfl
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h, D.apply_apply]
    · intro a b c hab hbc
      rcases hab with rfl | hb
      · exact hbc
      · rcases hbc with rfl | hc
        · exact Or.inr hb
        · left
          rw [hc, hb, D.apply_apply]

instance matchingSetoidDecidableRel (D : PerfectMatching α) :
    DecidableRel (matchingSetoid D).r := fun a b => by
  change Decidable (b = a ∨ b = D.val a)
  infer_instance

noncomputable def matchingPartition (D : PerfectMatching α) :
    Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid (matchingSetoid D)

lemma matchingPartition_part (D : PerfectMatching α) (a : α) :
    (matchingPartition D).part a = {a, D.val a} := by
  ext b
  unfold matchingPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rw [Finset.mem_insert, Finset.mem_singleton]
  rfl

lemma matchingPartition_part_card (D : PerfectMatching α) (a : α) :
    ((matchingPartition D).part a).card = 2 := by
  rw [matchingPartition_part, Finset.card_pair]
  exact (D.apply_ne a).symm

lemma matchingPartition_parts_card (D : PerfectMatching α) :
    ∀ B ∈ (matchingPartition D).parts, B.card = 2 := by
  intro B hB
  obtain ⟨a, -, ha⟩ := (matchingPartition D).part_surjOn hB
  rw [← ha]
  exact matchingPartition_part_card D a

noncomputable def matchingPartitionSubtype (D : PerfectMatching α) :
    {P : Finpartition (Finset.univ : Finset α) // ∀ B ∈ P.parts, B.card = 2} :=
  ⟨matchingPartition D, matchingPartition_parts_card D⟩

lemma exists_other (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    ∃ b, b ∈ Q.val.part a ∧ b ≠ a := by
  have hcard : (Q.val.part a).card = 2 :=
    Q.property _ (Q.val.part_mem.mpr (Finset.mem_univ a))
  have hlt : 1 < (Q.val.part a).card := by omega
  exact Finset.exists_mem_ne hlt a

noncomputable def partitionOther (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) : α :=
  Classical.choose (exists_other Q a)

lemma partitionOther_mem (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    partitionOther Q a ∈ Q.val.part a :=
  (Classical.choose_spec (exists_other Q a)).1

lemma partitionOther_ne (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    partitionOther Q a ≠ a :=
  (Classical.choose_spec (exists_other Q a)).2

lemma partitionOther_part_eq (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    Q.val.part (partitionOther Q a) = Q.val.part a :=
  Q.val.part_eq_of_mem (Q.val.part_mem.mpr (Finset.mem_univ a)) (partitionOther_mem Q a)

lemma partitionOther_involutive (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) :
    Function.Involutive (partitionOther Q) := by
  intro a
  let b := partitionOther Q a
  have hbpart : b ∈ Q.val.part a := partitionOther_mem Q a
  have hne : b ≠ a := partitionOther_ne Q a
  have hpart : Q.val.part b = Q.val.part a := Q.val.part_eq_of_mem
    (Q.val.part_mem.mpr (Finset.mem_univ a)) hbpart
  have hcard : (Q.val.part a).card = 2 :=
    Q.property _ (Q.val.part_mem.mpr (Finset.mem_univ a))
  have hx : a ∈ Q.val.part b := by rw [hpart]; exact Q.val.mem_part (Finset.mem_univ a)
  have hy : partitionOther Q b ∈ Q.val.part b := partitionOther_mem Q b
  have hyne : partitionOther Q b ≠ b := partitionOther_ne Q b
  have hbne : b ≠ a := hne
  have hxa : a ∈ (Q.val.part b).erase b := Finset.mem_erase.mpr ⟨hbne.symm, hx⟩
  have hya : partitionOther Q b ∈ (Q.val.part b).erase b :=
    Finset.mem_erase.mpr ⟨hyne, hy⟩
  have hcarderase : ((Q.val.part b).erase b).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Q.val.mem_part (Finset.mem_univ b)), hpart, hcard]
  exact ((Finset.card_le_one.mp hcarderase) a hxa (partitionOther Q b) hya).symm

noncomputable def partitionMatching (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) : PerfectMatching α :=
  PerfectMatching.ofInvolutive (f := partitionOther Q) (partitionOther_involutive Q)
    (partitionOther_ne Q)

lemma partitionMatching_apply (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    (partitionMatching Q).val a = partitionOther Q a := by
  rw [partitionMatching, PerfectMatching.ofInvolutive, Function.Involutive.coe_toPerm]

lemma partition_part_eq_pair (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    Q.val.part a = {a, partitionOther Q a} := by
  have hx : a ∈ Q.val.part a := Q.val.mem_part (Finset.mem_univ a)
  have hy : partitionOther Q a ∈ Q.val.part a := partitionOther_mem Q a
  have hne : partitionOther Q a ≠ a := partitionOther_ne Q a
  have hsub : ({a, partitionOther Q a} : Finset α) ⊆ Q.val.part a := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hx
    · exact hy
  have hpaircard : ({a, partitionOther Q a} : Finset α).card = 2 :=
    Finset.card_pair hne.symm
  have hpartcard : (Q.val.part a).card = 2 :=
    Q.property _ (Q.val.part_mem.mpr (Finset.mem_univ a))
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hpaircard, hpartcard])).symm

lemma partitionMatching_matchingPartition_part (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) (a : α) :
    (matchingPartition (partitionMatching Q)).part a = Q.val.part a := by
  rw [matchingPartition_part, partition_part_eq_pair]
  simp [partitionMatching_apply]

lemma partitionMatching_matchingPartition (Q : {P : Finpartition (Finset.univ : Finset α) //
    ∀ B ∈ P.parts, B.card = 2}) :
    matchingPartitionSubtype (partitionMatching Q) = Q := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨a, -, ha⟩ := (matchingPartition (partitionMatching Q)).part_surjOn hB
    rw [← ha, partitionMatching_matchingPartition_part]
    exact Q.val.part_mem.mpr (Finset.mem_univ a)
  · intro hB
    obtain ⟨a, -, ha⟩ := Q.val.part_surjOn hB
    rw [← ha, ← partitionMatching_matchingPartition_part]
    exact (matchingPartition (partitionMatching Q)).part_mem.mpr (Finset.mem_univ a)

lemma matchingPartition_partitionMatching (D : PerfectMatching α) :
    partitionMatching (matchingPartitionSubtype D) = D := by
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have hspec := (Classical.choose_spec (exists_other (matchingPartitionSubtype D) a))
  have hmem : partitionOther (matchingPartitionSubtype D) a ∈
      (matchingPartition D).part a := hspec.1
  have hne : partitionOther (matchingPartitionSubtype D) a ≠ a := hspec.2
  rw [matchingPartition_part] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [partitionMatching_apply]
  exact hmem.resolve_left hne

noncomputable def partitionEquiv :
    PerfectMatching α ≃ {P : Finpartition (Finset.univ : Finset α) //
      ∀ B ∈ P.parts, B.card = 2} where
  toFun := matchingPartitionSubtype
  invFun := partitionMatching
  left_inv := matchingPartition_partitionMatching
  right_inv := partitionMatching_matchingPartition

theorem card_partitions_eq_card_pairing :
    Fintype.card {P : Finpartition (Finset.univ : Finset α) //
      ∀ B ∈ P.parts, B.card = 2} = Fintype.card (PerfectMatching α) :=
  Fintype.card_congr partitionEquiv.symm

theorem perfect_partitions_card_eq_doubleFactorial (m : ℕ) :
    Fintype.card {P : Finpartition (Finset.univ : Finset (Fin (2 * m))) //
      ∀ B ∈ P.parts, B.card = 2} = Nat.doubleFactorial (2 * m - 1) := by
  rw [card_partitions_eq_card_pairing (α := Fin (2 * m)),
    perfect_pairings_card_eq_doubleFactorial]

end PartitionBridge

lemma non_pairing_partition_has_singleton_or_ge_three (m : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (2 * m))))
    (hnot : ¬ ∀ B ∈ P.parts, B.card = 2) :
    (∃ B ∈ P.parts, B.card = 1) ∨ ∃ B ∈ P.parts, 3 ≤ B.card := by
  by_contra h
  simp only [not_or, not_exists, not_and] at h
  apply hnot
  intro B hB
  have hpos : 0 < B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
  have hne1 : B.card ≠ 1 := h.1 B hB
  have hlt3 : B.card < 3 := Nat.lt_of_not_ge (h.2 B hB)
  omega

lemma even_card_filter_of_perfectMatching {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (D : PerfectMatching α) (pts : α → β) (a : β)
    (hinv : ∀ P, pts (D.val P) = pts P) :
    Even ((Finset.univ.filter fun P => pts P = a).card) := by
  classical
  let S : Finset α := Finset.univ.filter fun P => pts P = a
  have hiff : ∀ P, D.val P ∈ S ↔ P ∈ S := by
    intro P
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← hinv P]
      exact h
    · intro h
      rw [hinv P]
      exact h
  have hD : IsPerfectMatching (D.val.subtypePerm hiff) :=
    ⟨fun P => Subtype.ext (D.apply_apply P.val),
      fun P h => D.apply_ne P.val (congrArg Subtype.val h)⟩
  have this := even_card_of_nonempty_perfectMatching S ⟨⟨D.val.subtypePerm hiff, hD⟩⟩
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  rw [hcard] at this
  simpa [S] using this

lemma odd_multiplicity_forces_nonidentity_pair {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (D : PerfectMatching α) (pts : α → β) (a : β)
    (hodd : Odd ((Finset.univ.filter fun P => pts P = a).card)) :
    ∃ P, pts (D.val P) ≠ pts P := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact (Nat.not_even_iff_odd.mpr hodd) (even_card_filter_of_perfectMatching D pts a h)

lemma odd_multiplicity_opposite_not_all {α β : Type*} [AddCommGroup α] [Fintype α]
    [DecidableEq α] [DecidableEq β] (D : PerfectMatching α) (abscissa : α → β) (a : β)
    (hodd : Odd ((Finset.univ.filter fun P => abscissa P = a).card))
    (hneg : ∀ P, abscissa (-P) = abscissa P) :
    ∃ P, D.val P ≠ -P := by
  obtain ⟨P, hP⟩ := odd_multiplicity_forces_nonidentity_pair D abscissa a hodd
  exact ⟨P, fun h => hP (by rw [h, hneg])⟩
lemma nonTwoTorsion_unique_squareclass {P : Type*} [Fintype P] [DecidableEq P]
    (sq : P → ℚ) (d : ℚ) (hinj : Function.Injective sq) :
    (Finset.univ.filter fun p => sq p = d).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  apply hinj
  exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm

theorem nonTwoTorsion_squareclass_fiber_le_sqrt {P : Type*} [Fintype P] [DecidableEq P]
    (sq : P → ℚ) (d : ℚ) {C X : ℝ} (hinj : Function.Injective sq)
    (hbound : 1 ≤ C * Real.sqrt X) :
    ((Finset.univ.filter fun p => sq p = d).card : ℝ) ≤ C * Real.sqrt X := by
  have hcard : (Finset.univ.filter fun p => sq p = d).card ≤ 1 :=
    nonTwoTorsion_unique_squareclass sq d hinj
  have hcard' : ((Finset.univ.filter fun p => sq p = d).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  exact le_trans hcard' hbound

theorem char0_block_count_le_refined_int_small
    (s : Finset ℤ) (M S : ℕ) (N : ℤ → ℝ)
    (B C₁ C₂ X : ℝ) (hX : 1 ≤ X) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : 0 ≤ B) (hS : 3 ≤ S)
    (hsub : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0) ⊆ s)
    (hN0 : ∀ d ∈ s, 0 ≤ N d)
    (hsmallN : ∀ d ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      N d ≤ C₁ * X ^ (1 / 2 : ℝ))
    (hlargeN : ∀ d ∈ s, d ∉ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 →
      N d ≤ C₂ * X ^ (23 / 48 : ℝ))
    (hM : (M : ℝ) ≤ X ^ (1 / 4 : ℝ))
    (hTotal : ∑ d ∈ s, N d ≤ 2 * X) :
    B * (∑ d ∈ s, N d ^ (S - 1)) ≤
      B * (2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) * X ^ ((S : ℝ) / 2 - 1 / 48) := by
  let small : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hcardNat : small.card ≤ 2 * M := by
    simpa [small] using small_squarefree_card_le M
  have hcardReal : (small.card : ℝ) ≤ 2 * M := by exact_mod_cast hcardNat
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have h2M : 2 * (M : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    nlinarith [Real.rpow_nonneg hX0 (1 / 4 : ℝ)]
  have hsmallcard : (small.card : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := le_trans hcardReal h2M
  exact char0_block_count_le_refined s small N S B C₁ C₂ X hX hC₁ hC₂ hB hS
    (by simpa [small] using hsub) hN0 (by simpa [small] using hsmallN)
    (by simpa [small] using hlargeN) hsmallcard hTotal

theorem lem_zero_refined_concrete (m : ℕ) (hm : 2 ≤ m) (D X total pairs other perPair : ℝ)
    (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hcount : total ≤ pairs + other)
    (hpair : perPair ≤ D ^ (2 * m) * X ^ m)
    (hpairs : pairs ≤ (Fintype.card (Pairing (2 * m)) : ℝ) * perPair)
    (hother : other ≤ D ^ (2 * m) * X ^ m * (2 * m : ℝ) ^ (2 * m) *
      X ^ (-(1 / 48) : ℝ)) :
    total ≤ D ^ (2 * m) * X ^ m *
      ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
        (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) := by
  have hfac : (Fintype.card (Pairing (2 * m)) : ℝ) = Nat.doubleFactorial (2 * m - 1) := by
    exact_mod_cast perfect_pairings_card_eq_doubleFactorial m
  have hpairs' : pairs ≤ D ^ (2 * m) * X ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
    calc
      pairs ≤ (Fintype.card (Pairing (2 * m)) : ℝ) * perPair := hpairs
      _ ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * (D ^ (2 * m) * X ^ m) := by
            rw [hfac]
            exact mul_le_mul_of_nonneg_left hpair (by positivity)
      _ = D ^ (2 * m) * X ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by ring
  exact lem_zero_refined m hm D X total pairs other hX hD hcount hpairs' hother

end EllipticCoverage.M3Char0Dyadic


open Finset
open scoped BigOperators Classical
open EllipticCoverage.M2SizeVarianceModel
open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open EllipticCoverage.M3Char0Dyadic

namespace EllipticCoverage.M4Char0

noncomputable section

variable {n : ℕ}

/-- The squarefree-core value attached to an integer abscissa. -/
def fval (a b : ℤ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => squarefreeCore (curvePoly a b (x i))

/-- The setoid whose classes are the fibres of `f`. -/
def fvalSetoid (f : Fin n → ℤ) : Setoid (Fin n) where
  r i j := f i = f j
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- The partition of `Fin n` into `f`-fibres. -/
def fvalPartition (f : Fin n → ℤ) : Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (fvalSetoid f)

/-- `P` is exactly the `f`-fibre partition of `x`. -/
def IsFvalPartition (a b : ℤ) (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n → ℤ) : Prop :=
  ∀ i j, j ∈ P.part i ↔ fval a b x i = fval a b x j

lemma isFvalPartition_fvalPartition (a b : ℤ) (x : Fin n → ℤ) :
    IsFvalPartition a b (fvalPartition (fval a b x)) x := by
  intro i j
  rw [fvalPartition, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- The set of possible restrictions of a zero-sum tuple to one `f`-block. -/
def blockFinset (a b : ℤ) (X : ℕ) (hTu : UniformBlockTorsionData a b)
    (t : Finset (Fin n)) : Finset (t → ℤ) :=
  (Fintype.piFinset fun _ : t => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun g =>
    (∀ i j : t, squarefreeCore (curvePoly a b (g i)) =
      squarefreeCore (curvePoly a b (g j))) ∧
      ∃ (y : t → Qbar)
        (hns : ∀ i : t, (CharZeroCurve a b).Nonsingular (g i : Qbar) (y i)),
        (∑ i : t, Point.some (g i : Qbar) (y i) (hns i)) ∈ hTu.T


lemma fval_const_on_part {a b : ℤ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {x : Fin n → ℤ} (hP : IsFvalPartition a b P x)
    {t : Finset (Fin n)} (ht : t ∈ P.parts) {i j : Fin n} (hi : i ∈ t) (hj : j ∈ t) :
    fval a b x i = fval a b x j := by
  have hti : P.part i = t := P.part_eq_of_mem ht hi
  have htj : P.part j = t := P.part_eq_of_mem ht hj
  have hmem : j ∈ P.part i := by rw [hti, ← htj]; exact P.mem_part (Finset.mem_univ j)
  exact (hP i j).mp hmem

lemma part_eq_filter {a b : ℤ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {x : Fin n → ℤ} (hP : IsFvalPartition a b P x)
    {t : Finset (Fin n)} (ht : t ∈ P.parts) (i0 : t) :
    t = Finset.univ.filter (fun i => fval a b x i = fval a b x i0.1) := by
  ext i
  constructor
  · intro hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, fval_const_on_part hP ht hi i0.2⟩
  · intro hi
    rw [Finset.mem_filter] at hi
    have hfeq : fval a b x i = fval a b x i0.1 := hi.2
    have hmem : i0.1 ∈ P.part i := (hP i i0.1).mpr hfeq
    have hpart : P.part i = t := by
      have h1 : P.part i0.1 = P.part i :=
        P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) hmem
      have h2 : P.part i0.1 = t := P.part_eq_of_mem ht i0.2
      rw [← h1, h2]
    have : i ∈ P.part i := P.mem_part (Finset.mem_univ i)
    rwa [hpart] at this

/-- A fixed partition fibre is bounded by the product of the block bounds. -/
lemma card_fiber_le_prod {a b : ℤ} {X : ℕ} (hTu : UniformBlockTorsionData a b)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (bound : ℕ → ℝ)
    (hbound : ∀ t ∈ P.parts, ((blockFinset a b X hTu t).card : ℝ) ≤ bound t.card) :
    (((charZeroAbscissaTuples a b X n).filter
        (fun x => IsFvalPartition a b P x)).card : ℝ) ≤
      ∏ t ∈ P.parts, bound t.card := by
  classical
  let F : Finset (Fin n → ℤ) :=
    (charZeroAbscissaTuples a b X n).filter (fun x => IsFvalPartition a b P x)
  let Φ : (Fin n → ℤ) → (∀ t : P.parts, t.1 → ℤ) :=
    fun x t i => x i.1
  let G : Finset (∀ t : P.parts, t.1 → ℤ) :=
    Fintype.piFinset fun t : P.parts => blockFinset a b X hTu t.1
  have hmap : Set.MapsTo Φ (↑F) (↑G) := by
    intro x hx
    simp only [Finset.mem_coe, F, Finset.mem_filter] at hx
    obtain ⟨hxS, hxP⟩ := hx
    rw [mem_charZeroAbscissaTuples] at hxS
    obtain ⟨hxIcc, y, hns, hsum⟩ := hxS
    dsimp only [G]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro t
    rw [blockFinset, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact hxIcc i.1
    · intro i j
      exact fval_const_on_part hxP t.2 i.2 j.2
    · let i0 : t.1 :=
        ⟨Classical.choose (P.nonempty_of_mem_parts t.2),
          Classical.choose_spec (P.nonempty_of_mem_parts t.2)⟩
      refine ⟨fun i : t.1 => y i.1, fun i : t.1 => hns i.1, ?_⟩
      have ht_eq : t.1 = Finset.univ.filter
          (fun i => fval a b x i = fval a b x i0.1) :=
        part_eq_filter hxP t.2 i0
      have hsum_block : (∑ i ∈ t.1, Point.some (x i : Qbar) (y i) (hns i)) ∈ hTu.T := by
        have hb := hTu.block_sum_mem (x := fun i => (x i : ℚ)) (y := y)
          (d := fval a b x) (fun i => squarefree_natAbs_squarefreeCore _)
          (fun i => sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns i))) hns hsum
          (fval a b x i0.1)
        simpa [ht_eq] using hb
      change (∑ i : t.1, Point.some (x i.1 : Qbar) (y i.1) (hns i.1)) ∈ hTu.T
      rw [Finset.sum_coe_sort t.1 (fun i => Point.some (x i : Qbar) (y i) (hns i))]
      exact hsum_block
  have hinj : Set.InjOn Φ (↑F) := by
    intro x _ x' _ hEq
    funext i
    have hi : i ∈ P.part i := P.mem_part (Finset.mem_univ i)
    let t : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    have h := congrFun (congrFun hEq t) ⟨i, hi⟩
    simpa [Φ] using h
  have hcard := Finset.card_le_card_of_injOn Φ hmap hinj
  calc
    ((F.card : ℝ)) ≤ (G.card : ℝ) := by exact_mod_cast hcard
    _ = ∏ t : P.parts, ((blockFinset a b X hTu t.1).card : ℝ) := by
      dsimp only [G]
      rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ t : P.parts, bound t.1.card := by
      apply Finset.prod_le_prod₀
      · intro t _
        positivity
      · intro t _
        exact hbound t.1 t.2
    _ = ∏ t ∈ P.parts, bound t.card := by
      rw [Finset.prod_coe_sort P.parts (fun t => bound t.card)]


/-- Block tuples with a prescribed sum point. -/
def blockTuplesEq (a b : ℤ) (X s : ℕ) (p : (CharZeroCurve a b).Point) :
    Finset (Fin s → ℤ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
    (∀ i j : Fin s,
      squarefreeCore (curvePoly a b (x i)) = squarefreeCore (curvePoly a b (x j))) ∧
    ∃ (y : Fin s → Qbar)
      (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
      (∑ i : Fin s, Point.some (x i : Qbar) (y i) (hns i)) = p


/-- Version of `card_fiber_le_prod` with a per-part target finset. -/
lemma card_fiber_le_prod_targets
    (P : Finpartition (Finset.univ : Finset (Fin n))) (F : Finset (Fin n → ℤ))
    (G : ∀ t : P.parts, Finset (t.1 → ℤ))
    (hmap : Set.MapsTo (fun x : Fin n → ℤ => fun t : P.parts => fun i : t.1 => x i)
      ↑F ↑(Fintype.piFinset G))
    (bound : P.parts → ℝ)
    (hbound : ∀ t : P.parts, ((G t).card : ℝ) ≤ bound t) :
    (F.card : ℝ) ≤ ∏ t : P.parts, bound t := by
  classical
  let Φ : (Fin n → ℤ) → (∀ t : P.parts, t.1 → ℤ) :=
    fun x t i => x i
  have hinj : Set.InjOn Φ (↑F) := by
    intro x _ x' _ hEq
    funext i
    have hi : i ∈ P.part i := P.mem_part (Finset.mem_univ i)
    let t : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    have h := congrFun (congrFun hEq t) ⟨i, hi⟩
    simpa [Φ] using h
  have hmap' : Set.MapsTo Φ (↑F) (↑(Fintype.piFinset G)) := hmap
  have hcard := Finset.card_le_card_of_injOn Φ hmap' hinj
  calc
    (F.card : ℝ) ≤ ((Fintype.piFinset G).card : ℝ) := by exact_mod_cast hcard
    _ = ∏ t : P.parts, ((G t).card : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ t : P.parts, bound t := by
      apply Finset.prod_le_prod₀
      · intro t _
        positivity
      · intro t _
        exact hbound t

/-- Block restrictions whose sum point is nonzero. -/
def blockFinsetNonzero (a b : ℤ) (X : ℕ) (hTu : UniformBlockTorsionData a b)
    (t : Finset (Fin n)) : Finset (t → ℤ) :=
  (Fintype.piFinset fun _ : t => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun g =>
    (∀ i j : t, squarefreeCore (curvePoly a b (g i)) =
      squarefreeCore (curvePoly a b (g j))) ∧
      ∃ (y : t → Qbar)
        (hns : ∀ i : t, (CharZeroCurve a b).Nonsingular (g i : Qbar) (y i)),
        (∑ i : t, Point.some (g i : Qbar) (y i) (hns i)) ∈ hTu.T.erase 0

lemma blockFinsetNonzero_subset (a b : ℤ) (X : ℕ) (hTu : UniformBlockTorsionData a b)
    (t : Finset (Fin n)) :
    blockFinsetNonzero a b X hTu t ⊆ blockFinset a b X hTu t := by
  intro g hg
  rw [blockFinsetNonzero, Finset.mem_filter] at hg
  rw [blockFinset, Finset.mem_filter]
  exact ⟨hg.1, hg.2.1, by
    obtain ⟨y, hns, hsum⟩ := hg.2.2
    exact ⟨y, hns, Finset.mem_of_mem_erase hsum⟩⟩

lemma blockFinsetNonzero_card_le_sum {a b : ℤ} {X : ℕ}
    (hTu : UniformBlockTorsionData a b) {t : Finset (Fin n)} (s : ℕ) (e : t ≃ Fin s) :
    (blockFinsetNonzero a b X hTu t).card ≤
      ∑ p ∈ hTu.T.erase 0, (blockTuplesEq a b X s p).card := by
  classical
  let Φ : (t → ℤ) → (Fin s → ℤ) := fun g i => g (e.symm i)
  let F := blockFinsetNonzero a b X hTu t
  have hmap : Set.MapsTo Φ (↑F)
      (↑((hTu.T.erase 0).biUnion (fun p => blockTuplesEq a b X s p))) := by
    intro g hg
    simp only [Finset.mem_coe, F, Finset.mem_filter, blockFinsetNonzero,
      Fintype.mem_piFinset] at hg
    obtain ⟨hgIcc, hgf, y, hns, hsum⟩ := hg
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨∑ i : t, Point.some (g i : Qbar) (y i) (hns i), hsum, ?_⟩
    rw [blockTuplesEq, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact hgIcc (e.symm i)
    · intro i j
      exact hgf (e.symm i) (e.symm j)
    · refine ⟨fun i : Fin s => y (e.symm i), fun i : Fin s => hns (e.symm i), ?_⟩
      exact Equiv.sum_comp e.symm
        (fun j : t => Point.some (g j : Qbar) (y j) (hns j))
  have hinj : Set.InjOn Φ (↑F) := by
    intro g _ g' _ hEq
    funext j
    have h := congrFun hEq (e j)
    simpa [Φ] using h
  have hcard := Finset.card_le_card_of_injOn Φ hmap hinj
  calc
    F.card ≤ ((hTu.T.erase 0).biUnion (fun p => blockTuplesEq a b X s p)).card := hcard
    _ ≤ ∑ p ∈ hTu.T.erase 0, (blockTuplesEq a b X s p).card := Finset.card_biUnion_le

lemma blockFinsetNonzero_card_le {a b : ℤ} {X : ℕ} (hTu : UniformBlockTorsionData a b)
    {t : Finset (Fin n)} (s : ℕ) (e : t ≃ Fin s) (B : ℝ)
    (hB : ∀ p ∈ hTu.T.erase 0, ((blockTuplesEq a b X s p).card : ℝ) ≤ B) :
    ((blockFinsetNonzero a b X hTu t).card : ℝ) ≤ (hTu.T.erase 0).card * B := by
  classical
  have h1 := blockFinsetNonzero_card_le_sum (X := X) hTu s e
  have h2 : ((∑ p ∈ hTu.T.erase 0, (blockTuplesEq a b X s p).card : ℕ) : ℝ) ≤
      ∑ p ∈ hTu.T.erase 0, B := by
    exact_mod_cast Finset.sum_le_sum (fun p hp => hB p hp)
  have h3 : (∑ p ∈ hTu.T.erase 0, B) = (hTu.T.erase 0).card * B := by
    rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ((blockFinsetNonzero a b X hTu t).card : ℝ) ≤
        ((∑ p ∈ hTu.T.erase 0, (blockTuplesEq a b X s p).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    _ ≤ ∑ p ∈ hTu.T.erase 0, B := h2
    _ = (hTu.T.erase 0).card * B := h3

/-- The abscissa of an affine point (junk value `0` at the point at infinity). -/
def abscissaOf {a b : ℤ} : (CharZeroCurve a b).Point → Qbar
  | Point.zero => 0
  | Point.some x _ _ => x

lemma abscissaOf_eq_of_add_eq_zero {a b : ℤ}
    (P Q : (CharZeroCurve a b).Point) (h : P + Q = 0) :
    abscissaOf P = abscissaOf Q := by
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | some x y hns =>
          rw [Point.add_def] at h
          simp only [Point.add] at h
          cases h
  | some x y hns =>
      cases Q with
      | zero =>
          rw [Point.add_def] at h
          simp only [Point.add] at h
          cases h
      | some x' y' hns' =>
          simp only [abscissaOf]
          by_cases hc : x = x' ∧ y = (CharZeroCurve a b).negY x' y'
          · exact hc.1
          · rw [Point.add_some hc] at h
            cases h

/-- A zero-sum pair block forces equal abscissae. -/
lemma pair_block_sum_ne_zero {a b : ℤ} {n : ℕ}
    (Q : {P : Finpartition (Finset.univ : Finset (Fin n)) // ∀ t ∈ P.parts, t.card = 2})
    {x : Fin n → ℤ} {i : Fin n}
    (hne : x ((partitionMatching Q).val i) ≠ x i)
    {y : Q.val.part i → Qbar}
    (hns : ∀ j : Q.val.part i,
      (CharZeroCurve a b).Nonsingular (x j.1 : Qbar) (y j)) :
    (∑ j : Q.val.part i, Point.some (x j.1 : Qbar) (y j) (hns j)) ≠ 0 := by
  classical
  intro h0
  let Y : Fin n → Qbar := fun j => if h : j ∈ Q.val.part i then y ⟨j, h⟩ else 0
  let Pt : Fin n → (CharZeroCurve a b).Point :=
    fun j => if h : j ∈ Q.val.part i then
      Point.some (x j : Qbar) (Y j) (by simpa [Y, h] using hns ⟨j, h⟩)
    else 0
  have hsum1 : (∑ j : Q.val.part i, Point.some (x j.1 : Qbar) (y j) (hns j))
      = ∑ j : Q.val.part i, Pt ↑j := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pt, dite_eq_left j.2, Y]
  have hsum2 : (∑ j : Q.val.part i, Pt ↑j) = ∑ j ∈ Q.val.part i, Pt j :=
    Finset.sum_coe_sort (Q.val.part i) Pt
  have hsum3 : (∑ j ∈ Q.val.part i, Pt j) = 0 := by
    rw [← hsum2, ← hsum1]
    exact h0
  have hpart := partition_part_eq_pair Q i
  have hDi : (partitionMatching Q).val i = partitionOther Q i := partitionMatching_apply Q i
  have hne' : partitionOther Q i ≠ i := partitionOther_ne Q i
  have hpair : (∑ j ∈ Q.val.part i, Pt j) =
      Pt i + Pt ((partitionMatching Q).val i) := by
    rw [hpart, hDi, Finset.sum_pair (Ne.symm hne')]
  rw [hpair] at hsum3
  have hi : i ∈ Q.val.part i := Q.val.mem_part (Finset.mem_univ i)
  have hDi_mem : (partitionMatching Q).val i ∈ Q.val.part i := by
    rw [partitionMatching_apply]
    exact partitionOther_mem Q i
  have hPi : Pt i = Point.some (x i : Qbar) (y ⟨i, hi⟩) (hns ⟨i, hi⟩) := by
    simp only [Pt, dite_eq_left hi, Y]
  have hPDi : Pt ((partitionMatching Q).val i) =
      Point.some (x ((partitionMatching Q).val i) : Qbar)
        (y ⟨_, hDi_mem⟩) (hns ⟨_, hDi_mem⟩) := by
    simp only [Pt, dite_eq_left hDi_mem, Y]
  rw [hPi, hPDi] at hsum3
  have habs := abscissaOf_eq_of_add_eq_zero
    (Point.some (x i : Qbar) (y ⟨i, hi⟩) (hns ⟨i, hi⟩))
    (Point.some (x ((partitionMatching Q).val i) : Qbar)
      (y ⟨_, hDi_mem⟩) (hns ⟨_, hDi_mem⟩)) hsum3
  simp only [abscissaOf] at habs
  exact hne (Int.cast_injective habs.symm)

/-- Bound for the part of a perfect fibre where a given pair has unequal abscissae. -/
lemma card_fiber_marked_le {a b : ℤ} {X : ℕ} (hTu : UniformBlockTorsionData a b)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : ∀ t ∈ P.parts, t.card = 2) (i : Fin n)
    (C B : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ hTu.T.erase 0,
      ((blockTuplesEq a b X 2 p).card : ℝ) ≤ C)
    (hB : ∀ t ∈ P.parts, ((blockFinset a b X hTu t).card : ℝ) ≤ B) :
    (((charZeroAbscissaTuples a b X n).filter (fun x =>
        IsFvalPartition a b P x ∧
          x ((partitionMatching ⟨P, hP⟩).val i) ≠ x i)).card : ℝ) ≤
      ((hTu.T.card : ℝ) * C) * B ^ (P.parts.card - 1) := by
  classical
  let Q : {P : Finpartition (Finset.univ : Finset (Fin n)) //
      ∀ t ∈ P.parts, t.card = 2} := ⟨P, hP⟩
  let D := partitionMatching Q
  let S := charZeroAbscissaTuples a b X n
  let F : Finset (Fin n → ℤ) := S.filter (fun x =>
    IsFvalPartition a b P x ∧ x (D.val i) ≠ x i)
  let A : ℝ := (hTu.T.card : ℝ) * C
  let markBound : P.parts → ℝ := fun t => if t.1 = P.part i then A else B
  let G : ∀ t : P.parts, Finset (t.1 → ℤ) := fun t =>
    if t.1 = P.part i then blockFinsetNonzero a b X hTu t.1
    else blockFinset a b X hTu t.1
  have hmap : Set.MapsTo (fun x : Fin n → ℤ => fun t : P.parts => fun j : t.1 => x j)
      (↑F) (↑(Fintype.piFinset G)) := by
    intro x hx
    simp only [Finset.mem_coe, F, S, Finset.mem_filter] at hx
    obtain ⟨hxS, hxP, hxne⟩ := hx
    rw [mem_charZeroAbscissaTuples] at hxS
    obtain ⟨hxIcc, y, hns, hsum⟩ := hxS
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro t
    obtain ⟨s, hs⟩ := t
    dsimp only [G]
    by_cases hseq : s = P.part i
    · rw [ite_eq_left hseq]
      rw [blockFinsetNonzero, Finset.mem_filter, Fintype.mem_piFinset]
      subst hseq
      refine ⟨?_, ?_, ?_⟩
      · intro j
        exact hxIcc j.1
      · intro j k
        exact fval_const_on_part hxP hs j.2 k.2
      · let j0 : P.part i := ⟨Classical.choose (P.nonempty_of_mem_parts hs),
          Classical.choose_spec (P.nonempty_of_mem_parts hs)⟩
        refine ⟨fun j : P.part i => y j.1, fun j : P.part i => hns j.1, ?_⟩
        have ht_eq : P.part i = Finset.univ.filter
            (fun j => fval a b x j = fval a b x j0.1) :=
          part_eq_filter hxP hs j0
        have hsumT : (∑ j ∈ P.part i, Point.some (x j : Qbar) (y j) (hns j)) ∈ hTu.T := by
          have hb := hTu.block_sum_mem (x := fun j => (x j : ℚ)) (y := y)
            (d := fval a b x) (fun j => squarefree_natAbs_squarefreeCore _)
            (fun j => sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns j))) hns hsum
            (fval a b x j0.1)
          simpa [ht_eq] using hb
        have hsumT' : (∑ j : P.part i,
            Point.some (x j.1 : Qbar) (y j.1) (hns j.1)) ∈ hTu.T := by
          rw [Finset.sum_coe_sort (P.part i) (fun j => Point.some (x j : Qbar) (y j) (hns j))]
          exact hsumT
        have hsumne : (∑ j : P.part i,
            Point.some (x j.1 : Qbar) (y j.1) (hns j.1)) ≠ 0 := by
          exact pair_block_sum_ne_zero Q (a := a) (b := b) (x := x) (i := i)
            (by dsimp only [D] at hxne; exact hxne) (y := fun j => y j.1) (hns := fun j => hns j.1)
        exact Finset.mem_erase.mpr ⟨hsumne, hsumT'⟩
    · rw [ite_eq_right hseq]
      rw [blockFinset, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        exact hxIcc j.1
      · intro j k
        exact fval_const_on_part hxP hs j.2 k.2
      · let j0 : s := ⟨Classical.choose (P.nonempty_of_mem_parts hs),
          Classical.choose_spec (P.nonempty_of_mem_parts hs)⟩
        refine ⟨fun j : s => y j.1, fun j : s => hns j.1, ?_⟩
        have ht_eq : s = Finset.univ.filter
            (fun j => fval a b x j = fval a b x j0.1) :=
          part_eq_filter hxP hs j0
        have hsumT : (∑ j ∈ s, Point.some (x j : Qbar) (y j) (hns j)) ∈ hTu.T := by
          have hb := hTu.block_sum_mem (x := fun j => (x j : ℚ)) (y := y)
            (d := fval a b x) (fun j => squarefree_natAbs_squarefreeCore _)
            (fun j => sqrt_repr_of_curvePoly (nonsingular_curvePoly (hns j))) hns hsum
            (fval a b x j0.1)
          simpa [ht_eq] using hb
        change (∑ j : s, Point.some (x j.1 : Qbar) (y j.1) (hns j.1)) ∈ hTu.T
        rw [Finset.sum_coe_sort s (fun j => Point.some (x j : Qbar) (y j) (hns j))]
        exact hsumT
  have hbound : ∀ t : P.parts, ((G t).card : ℝ) ≤ markBound t := by
    intro t
    obtain ⟨s, hs⟩ := t
    dsimp only [G, markBound]
    by_cases hseq : s = P.part i
    · rw [ite_eq_left hseq, ite_eq_left hseq]
      let e : s ≃ Fin 2 := (Finset.equivFin s).trans (finCongr (by simpa using hP s hs))
      have hle := blockFinsetNonzero_card_le (X := X) hTu 2 e C hC
      have hcardle : ((hTu.T.erase 0).card : ℝ) ≤ (hTu.T.card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      calc
        ((blockFinsetNonzero a b X hTu s).card : ℝ)
            ≤ (hTu.T.erase 0).card * C := hle
        _ ≤ (hTu.T.card : ℝ) * C := mul_le_mul_of_nonneg_right hcardle hC0
    · rw [ite_eq_right hseq, ite_eq_right hseq]
      exact hB s hs
  have hmain := card_fiber_le_prod_targets P F G hmap markBound hbound
  have hprod : (∏ t : P.parts, markBound t) = A * B ^ (P.parts.card - 1) := by
    let t0 : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    have ht0 : t0 ∈ (Finset.univ : Finset P.parts) := Finset.mem_univ t0
    rw [← Finset.prod_erase_mul (Finset.univ : Finset P.parts) markBound ht0]
    have hrest : ∀ t ∈ (Finset.univ : Finset P.parts).erase t0, markBound t = B := by
      intro t ht
      have htne : t ≠ t0 := (Finset.mem_erase.mp ht).1
      have hne : t.1 ≠ P.part i := by
        intro h
        exact htne (Subtype.ext h)
      simp [markBound, hne]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem ht0, Finset.card_univ, Fintype.card_coe]
    have hmark : markBound t0 = A := by simp [markBound, t0]
    rw [hmark, mul_comm]
  calc
    ((F.card : ℝ)) ≤ ∏ t : P.parts, markBound t := hmain
    _ = A * B ^ (P.parts.card - 1) := hprod
    _ = ((hTu.T.card : ℝ) * C) * B ^ (P.parts.card - 1) := by rfl


/-- Odd multiplicity of an abscissa among the tuple entries. -/
def IsOddMultiplicity {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin n => x i = a)).card

/-- Odd tuples in a perfect fibre are covered by the marked parts. -/
lemma card_odd_fiber_le_sum_marked {a b : ℤ} {X : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : ∀ t ∈ P.parts, t.card = 2) :
    ((((charZeroAbscissaTuples a b X n).filter
        (fun x => IsOddMultiplicity x)).filter
        (fun x => IsFvalPartition a b P x)).card : ℝ) ≤
      ∑ i : Fin n,
        ((((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x ∧
            x ((partitionMatching ⟨P, hP⟩).val i) ≠ x i)).card : ℝ)) := by
  classical
  let S := charZeroAbscissaTuples a b X n
  let D : PerfectMatching (Fin n) := partitionMatching ⟨P, hP⟩
  let F : Finset (Fin n → ℤ) :=
    (S.filter (fun x => IsOddMultiplicity x)).filter
      (fun x => IsFvalPartition a b P x)
  let Mark : Fin n → Finset (Fin n → ℤ) := fun i =>
    S.filter (fun x => IsFvalPartition a b P x ∧ x (D.val i) ≠ x i)
  have hsub : F ⊆ Finset.univ.biUnion Mark := by
    intro x hx
    simp only [F, Finset.mem_filter] at hx
    obtain ⟨⟨hxS, hxodd⟩, hxP⟩ := hx
    obtain ⟨a, ha⟩ := hxodd
    obtain ⟨i, hi⟩ := odd_multiplicity_forces_nonidentity_pair D
      (fun j => x j) a ha
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨hxS, hxP, by dsimp only [D]; exact hi⟩⟩
  have hcard : F.card ≤ ∑ i : Fin n, (Mark i).card := by
    calc
      F.card ≤ (Finset.univ.biUnion Mark).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin n, (Mark i).card := Finset.card_biUnion_le
  calc
    ((((S.filter (fun x => IsOddMultiplicity x)).filter
        (fun x => IsFvalPartition a b P x)).card : ℝ))
        = (F.card : ℝ) := by rfl
    _ ≤ ((∑ i : Fin n, (Mark i).card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∑ i : Fin n,
        (((S.filter (fun x => IsFvalPartition a b P x ∧
            x (D.val i) ≠ x i)).card : ℝ)) := by
        rw [Nat.cast_sum]


/-- The number of set partitions of an `n`-element set is at most `n ^ n`. -/
lemma card_finpartition_le_pow (n : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) ≤ n ^ n := by
  classical
  let f : Finpartition (Finset.univ : Finset (Fin n)) → Fin n → Fin n :=
    fun P i =>
      (P.part i).min' (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i)))
  have hpart : ∀ (P P' : Finpartition (Finset.univ : Finset (Fin n))), f P = f P' →
      ∀ i, P.part i = P'.part i := by
    intro P P' h i
    have key : ∀ (Q : Finpartition (Finset.univ : Finset (Fin n))),
        Q.part i = Finset.univ.filter (fun j => f Q j = f Q i) := by
      intro Q
      ext j
      constructor
      · intro hj
        have hEq : Q.part j = Q.part i :=
          Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ i)) hj
        have hmin : f Q j = f Q i := by
          dsimp only [f]
          let Hi := Q.nonempty_of_mem_parts (Q.part_mem.mpr (Finset.mem_univ i))
          let Hj := Q.nonempty_of_mem_parts (Q.part_mem.mpr (Finset.mem_univ j))
          change (Q.part j).min' Hj = (Q.part i).min' Hi
          apply le_antisymm
          · refine Finset.min'_le (Q.part j) ((Q.part i).min' Hi) ?_
            simpa [← hEq] using Finset.min'_mem (Q.part i) Hi
          · refine Finset.min'_le (Q.part i) ((Q.part j).min' Hj) ?_
            simpa [hEq] using Finset.min'_mem (Q.part j) Hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmin⟩
      · intro hj
        rw [Finset.mem_filter] at hj
        have hfj : f Q j = f Q i := hj.2
        have hm : f Q i ∈ Q.part i := by
          dsimp only [f]
          exact Finset.min'_mem _ _
        have hmj : f Q i ∈ Q.part j := by
          have hmem : f Q j ∈ Q.part j := by
            dsimp only [f]
            exact Finset.min'_mem _ _
          rwa [hfj] at hmem
        have h1 : Q.part (f Q i) = Q.part i :=
          Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ i)) hm
        have h2 : Q.part (f Q i) = Q.part j :=
          Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ j)) hmj
        have hEq : Q.part j = Q.part i := by rw [← h2, h1]
        rw [← hEq]
        exact Q.mem_part (Finset.mem_univ j)
    rw [key P, key P', h]
  have hinj : Function.Injective f := by
    intro P P' h
    have hp : P.parts = P'.parts := by
      ext B
      constructor
      · intro hB
        obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
        have hBi : P.part i = B := P.part_eq_of_mem hB hi
        rw [← hBi, hpart P P' h i]
        exact P'.part_mem.mpr (Finset.mem_univ i)
      · intro hB
        obtain ⟨i, hi⟩ := P'.nonempty_of_mem_parts hB
        have hBi : P'.part i = B := P'.part_eq_of_mem hB hi
        rw [← hBi, ← hpart P P' h i]
        exact P.part_mem.mpr (Finset.mem_univ i)
    exact Finpartition.ext hp
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

/-- Every zero-sum tuple lies in the fibre of its own `f`-partition. -/
lemma card_charZero_le_sum_fibers {a b : ℤ} {X n : ℕ} :
    (charZeroAbscissaTuples a b X n).card ≤
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        ((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card := by
  classical
  let S := charZeroAbscissaTuples a b X n
  let Φ : (Fin n → ℤ) → Finpartition (Finset.univ : Finset (Fin n)) :=
    fun x => fvalPartition (fval a b x)
  have hsub : S ⊆ Finset.univ.biUnion
      (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        S.filter (fun x => IsFvalPartition a b P x)) := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨Φ x, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx, isFvalPartition_fvalPartition a b x⟩
  calc
    S.card ≤ (Finset.univ.biUnion
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          S.filter (fun x => IsFvalPartition a b P x))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (S.filter (fun x => IsFvalPartition a b P x)).card :=
      Finset.card_biUnion_le


lemma blockTuples_singleton_eq {a b : ℤ} {X s : ℕ}
    (p : (CharZeroCurve a b).Point) :
    blockTuples a b X s {p} = blockTuplesEq a b X s p := by
  ext x
  simp [blockTuples, blockTuplesEq, eq_comm]

/-- A single `f`-block injects into the union, over the sum point, of the
prescribed-sum tuple sets. -/
lemma blockFinset_card_le_sum {a b : ℤ} {X : ℕ} (hTu : UniformBlockTorsionData a b)
    {t : Finset (Fin n)} (s : ℕ) (e : t ≃ Fin s) :
    (blockFinset a b X hTu t).card ≤
      ∑ p ∈ hTu.T, (blockTuplesEq a b X s p).card := by
  classical
  let Φ : (t → ℤ) → (Fin s → ℤ) := fun g i => g (e.symm i)
  let F := blockFinset a b X hTu t
  have hmap : Set.MapsTo Φ (↑F)
      (↑(hTu.T.biUnion (fun p => blockTuplesEq a b X s p))) := by
    intro g hg
    simp only [Finset.mem_coe, F, Finset.mem_filter, blockFinset,
      Fintype.mem_piFinset] at hg
    obtain ⟨hgIcc, hgf, y, hns, hsum⟩ := hg
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨∑ i : t, Point.some (g i : Qbar) (y i) (hns i), hsum, ?_⟩
    rw [blockTuplesEq, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact hgIcc (e.symm i)
    · intro i j
      exact hgf (e.symm i) (e.symm j)
    · refine ⟨fun i : Fin s => y (e.symm i), fun i : Fin s => hns (e.symm i), ?_⟩
      exact Equiv.sum_comp e.symm
        (fun j : t => Point.some (g j : Qbar) (y j) (hns j))
  have hinj : Set.InjOn Φ (↑F) := by
    intro g _ g' _ hEq
    funext j
    have h := congrFun hEq (e j)
    simpa [Φ] using h
  have hcard := Finset.card_le_card_of_injOn Φ hmap hinj
  calc
    F.card ≤ (hTu.T.biUnion (fun p => blockTuplesEq a b X s p)).card := hcard
    _ ≤ ∑ p ∈ hTu.T, (blockTuplesEq a b X s p).card := Finset.card_biUnion_le

/-- Uniform block bound from a uniform bound on each sum point. -/
lemma blockFinset_card_le_uniform {a b : ℤ} {X : ℕ} (hTu : UniformBlockTorsionData a b)
    {t : Finset (Fin n)} (s : ℕ) (e : t ≃ Fin s) (B : ℝ)
    (hB : ∀ p ∈ hTu.T, ((blockTuplesEq a b X s p).card : ℝ) ≤ B) :
    ((blockFinset a b X hTu t).card : ℝ) ≤ hTu.T.card * B := by
  classical
  have h1 : (blockFinset a b X hTu t).card ≤
      ∑ p ∈ hTu.T, (blockTuplesEq a b X s p).card :=
    blockFinset_card_le_sum hTu s e
  have h2 : ((∑ p ∈ hTu.T, (blockTuplesEq a b X s p).card : ℕ) : ℝ) ≤
      ∑ p ∈ hTu.T, B := by
    exact_mod_cast Finset.sum_le_sum (fun p hp => hB p hp)
  have h3 : (∑ p ∈ hTu.T, B) = hTu.T.card * B := by
    rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ((blockFinset a b X hTu t).card : ℝ) ≤
        ((∑ p ∈ hTu.T, (blockTuplesEq a b X s p).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    _ ≤ ∑ p ∈ hTu.T, B := h2
    _ = hTu.T.card * B := h3


/-- Uniform bound for a pair block whose sum point is nonzero. -/
lemma blockFinsetNonzero_pair_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u X : ℕ)
      (hTu : UniformBlockTorsionData (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6))
      (t : Finset (Fin n)) (_e : t ≃ Fin 2),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      ((blockFinsetNonzero (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X hTu t).card : ℝ) ≤
        (hTu.T.card : ℝ) * C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
  classical
  obtain ⟨C, hC1, hC⟩ := blockTuples_nonzero_pair_card_le A B hΔ
  refine ⟨C, hC1, ?_⟩
  intro u X hTu t _e hu hX huX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hB : ∀ p ∈ hTu.T.erase 0,
      ((blockTuplesEq (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X 2 p).card : ℝ) ≤
        C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
    intro p hp
    rw [← blockTuples_singleton_eq]
    exact hC u X p hu hX huX (Finset.ne_of_mem_erase hp)
  have h1 := blockFinsetNonzero_card_le (X := X) hTu 2 _e
    (C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48)) hB
  have hcardle : ((hTu.T.erase 0).card : ℝ) ≤ (hTu.T.card : ℝ) := by
    exact_mod_cast Finset.card_erase_le
  calc
    ((blockFinsetNonzero (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X hTu t).card : ℝ)
        ≤ (hTu.T.erase 0).card * (C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48)) := h1
    _ ≤ (hTu.T.card : ℝ) * (C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48)) := by
        exact mul_le_mul_of_nonneg_right hcardle
          (mul_nonneg (le_trans zero_le_one hC1)
            (Real.rpow_nonneg (le_trans zero_le_one hX1) _))
    _ = (hTu.T.card : ℝ) * C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by ring

/-- Uniform linear bound for a pair block, any sum point. -/
theorem blockTuplesEq_two_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u X : ℕ) (p : (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Point),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2 p).card : ℝ) ≤ C * X := by
  classical
  obtain ⟨C4, hC4pos, hC4⟩ := blockTuples_two_twoTorsion_card_le A B hΔ
  obtain ⟨C5, hC5pos, hC5⟩ := blockTuples_two_nonTwoTorsion_card_le A B hΔ
  let C : ℝ := max 1 (max C4 C5)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC4le : C4 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC5le : C5 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hCpos, ?_⟩
  intro u X p hu hX huX
  have hX0 : 0 ≤ (X : ℝ) := by exact_mod_cast (Nat.zero_le X)
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXX : (X : ℝ) ^ (1 : ℝ) = (X : ℝ) := Real.rpow_one _
  have hexp1 : (1 : ℝ) - 1 / 48 ≤ 1 := by norm_num
  have hexp2 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  cases p with
  | zero =>
      change ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2
        (0 : (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Point)).card : ℝ) ≤ C * X
      have hset : blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2
          (0 : (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Point) =
          blockTuples (A * u ^ 4) (B * u ^ 6) X 2 {0} := by
        rw [blockTuples_singleton_eq]
      rw [hset]
      have hb := blockTuples_two_zero_card_le (a := A * u ^ 4) (b := B * u ^ 6) (X := X)
      have hbR : ((blockTuples (A * u ^ 4) (B * u ^ 6) X 2 {0}).card : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hb
      have hXle : (X : ℝ) ≤ C * X := by
        have : (1 : ℝ) * X ≤ C * (X : ℝ) := by
          exact mul_le_mul_of_nonneg_right hC1 hX0
        simpa using this
      exact le_trans hbR hXle
  | some x y hns =>
      by_cases hy : y = 0
      · subst hy
        by_cases hx : ∃ t : ℤ, x = (t : Qbar)
        · obtain ⟨t, rfl⟩ := hx
          have hT' : (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Nonsingular (t : Qbar) 0 := hns
          have hp : Point.some (t : Qbar) (0 : Qbar) hns =
              Point.some (t : Qbar) (0 : Qbar) hT' := by congr 1
          have hset : blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2
              (Point.some (t : Qbar) (0 : Qbar) hns) =
              blockTuples (A * u ^ 4) (B * u ^ 6) X 2
                {Point.some (t : Qbar) (0 : Qbar) hT'} := by
            rw [← blockTuples_singleton_eq (Point.some (t : Qbar) (0 : Qbar) hns), hp]
          rw [hset]
          have hb := hC4 u X t hu hX huX hT'
          have hr : (X : ℝ) ^ (1 - 1 / 48 : ℝ) ≤ (X : ℝ) := by
            simpa [hXX] using Real.rpow_le_rpow_of_exponent_le hXr hexp1
          have hb' : ((blockTuples (A * u ^ 4) (B * u ^ 6) X 2
                {Point.some (t : Qbar) (0 : Qbar) hT'}).card : ℝ) ≤ C * (X : ℝ) := by
            calc
              _ ≤ C4 * (X : ℝ) ^ (1 - 1 / 48 : ℝ) := hb
              _ ≤ C4 * (X : ℝ) := mul_le_mul_of_nonneg_left hr (le_of_lt hC4pos)
              _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right hC4le hX0
          exact hb'
        · have hempty : blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2
              (Point.some x (0 : Qbar) hns) = ∅ := by
            rw [← blockTuples_singleton_eq (Point.some x (0 : Qbar) hns)]
            exact blockTuples_two_twoTorsion_nonInt_eq_empty hns hx
          rw [hempty]
          simp only [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (le_of_lt hCpos) hX0
      · have hset : blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 2
            (Point.some x y hns) =
            blockTuples (A * u ^ 4) (B * u ^ 6) X 2 {Point.some x y hns} := by
          rw [blockTuples_singleton_eq]
        rw [hset]
        have hb := hC5 u X x y hu hX huX hns hy
        have hr : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) := by
          simpa [hXX] using Real.rpow_le_rpow_of_exponent_le hXr hexp2
        calc
          ((blockTuples (A * u ^ 4) (B * u ^ 6) X 2 {Point.some x y hns}).card : ℝ)
              ≤ C5 * (X : ℝ) ^ (1 / 2 : ℝ) := hb
          _ ≤ C5 * (X : ℝ) := mul_le_mul_of_nonneg_left hr (le_of_lt hC5pos)
          _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right hC5le hX0


lemma blockTuplesEq_one_card_le {a b : ℤ} {X : ℕ}
    (p : (CharZeroCurve a b).Point) :
    (blockTuplesEq a b X 1 p).card ≤ 1 := by
  rw [← blockTuples_singleton_eq p]
  simpa using blockTuples_one_card_le (T := {p})

/-- Uniform large-block bound with the paper's exponent `s/2 - 1/48`. -/
theorem blockTuplesEq_large_card_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u X s : ℕ)
      (p : (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Point),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 3 ≤ s →
      ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X s p).card : ℝ) ≤
        C ^ s * 2 * X ^ ((s : ℝ) / 2 - 1 / 48) := by
  classical
  obtain ⟨C, hC1, hC⟩ := blockTuples_large_card_le A B hΔ
  refine ⟨C, hC1, ?_⟩
  intro u X s p hu hX huX hs
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hset : blockTuplesEq (A * u ^ 4) (B * u ^ 6) X s p =
      blockTuples (A * u ^ 4) (B * u ^ 6) X s {p} := by
    rw [blockTuples_singleton_eq]
  rw [hset]
  have hb := hC u X s {p} hu hX huX hs
  have hcard : ((({p} : Finset (CharZeroCurve (A * u ^ 4) (B * u ^ 6)).Point)).card : ℝ) + 1 = 2 := by
    simp
    norm_num
  rw [hcard] at hb
  have hr : (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 24) ≤
      (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 48) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  calc
    ((blockTuples (A * u ^ 4) (B * u ^ 6) X s
        {p}).card : ℝ) ≤ C ^ s * 2 * (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 24) := hb
    _ ≤ C ^ s * 2 * (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 48) := by
      apply mul_le_mul_of_nonneg_left hr
      positivity

/-- Product of real powers is the power of the sum of exponents. -/
lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {X : ℝ} (hX : 0 < X) :
    ∏ i ∈ s, X ^ f i = X ^ (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hX]


/-- Uniform per-block bound assembling the singleton, pair, and large-block
estimates. -/
theorem blockFinset_card_le_bound (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (t : Finset (Fin n)),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 1 ≤ t.card →
        ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
          (hTu.T.card : ℝ) * M ^ t.card *
            (if t.card = 2 then (X : ℝ)
             else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48)) := by
  classical
  obtain ⟨C2, _hC2pos, hC2⟩ := blockTuplesEq_two_card_le A B hΔ
  obtain ⟨C3, hC3one, hC3⟩ := blockTuplesEq_large_card_le A B hΔ
  let M : ℝ := max 1 (max C2 (max 2 (2 * C3)))
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMC2 : C2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : (2 : ℝ) ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM2C3 : 2 * C3 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3zero : 0 ≤ C3 := le_trans zero_le_one hC3one
  refine ⟨M, hM1, ?_⟩
  intro u X hTu t hu hX huX hcard
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  have hB : ∀ p ∈ hTu.T,
      ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X t.card p).card : ℝ) ≤
        M ^ t.card *
          (if t.card = 2 then (X : ℝ)
           else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48)) := by
    intro p hp
    by_cases hs1eq : t.card = 1
    · rw [hs1eq]
      have hone := blockTuplesEq_one_card_le
        (a := A * u ^ 4) (b := B * u ^ 6) (X := X) p
      have hr : (1 : ℝ) ≤ (X : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1 / 48) :=
        Real.one_le_rpow hXr (by norm_num)
      have hcoef : (1 : ℝ) ≤ M ^ 1 * (X : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1 / 48) := by
        nlinarith [hM1, hr]
      have honeR : ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 1 p).card : ℝ) ≤ 1 := by
        exact_mod_cast hone
      rw [ite_eq_right (by norm_num : ¬ ((1 : ℕ) = 2))]
      exact le_trans honeR hcoef
    · have hs2le : 2 ≤ t.card := by omega
      by_cases hs2eq : t.card = 2
      · rw [hs2eq]
        have hb := hC2 u X p hu hX huX
        have hcoef : C2 ≤ M ^ 2 := by
          calc
            C2 ≤ M := hMC2
            _ = M ^ 1 := (pow_one M).symm
            _ ≤ M ^ 2 := pow_le_pow_right₀ hM1 (by norm_num)
        have hstep : C2 * (X : ℝ) ≤ M ^ 2 * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hX0
        rw [ite_eq_left rfl]
        exact le_trans hb hstep
      · have hs3 : 3 ≤ t.card := by omega
        have hb := hC3 u X t.card p hu hX huX hs3
        have hcoef : C3 ^ t.card * 2 ≤ M ^ t.card := by
          have hpow : 2 * C3 ^ t.card ≤ (2 * C3) ^ t.card := by
            calc
              2 * C3 ^ t.card = 2 ^ 1 * C3 ^ t.card := by ring
              _ ≤ 2 ^ t.card * C3 ^ t.card := by
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard)
                  (pow_nonneg hC3zero t.card)
              _ = (2 * C3) ^ t.card := by rw [mul_pow]
          have hmono : (2 * C3) ^ t.card ≤ M ^ t.card :=
            pow_le_pow_left₀ (by positivity) hM2C3 t.card
          nlinarith [le_trans hpow hmono]
        have hstep : C3 ^ t.card * 2 * (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48) ≤
            M ^ t.card * (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48) :=
          mul_le_mul_of_nonneg_right hcoef
            (Real.rpow_nonneg hX0 (((t.card : ℝ)) / 2 - 1 / 48))
        rw [ite_eq_right hs2eq]
        simpa [mul_assoc] using le_trans hb hstep
  have hmain := blockFinset_card_le_uniform hTu t.card (Finset.equivFin t)
    (M ^ t.card *
      (if t.card = 2 then (X : ℝ)
       else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48))) hB
  simpa [mul_assoc] using hmain

/-- The exponent contributed by one block of size `k`. -/
def expTerm (k : ℕ) : ℝ := if k = 2 then 1 else (k : ℝ) / 2 - 1 / 48

lemma expTerm_two : expTerm 2 = 1 := by simp [expTerm]

lemma expTerm_of_ne_two {k : ℕ} (hk : k ≠ 2) :
    expTerm k = (k : ℝ) / 2 - 1 / 48 := by simp [expTerm, hk]

lemma expTerm_le_half (k : ℕ) : expTerm k ≤ (k : ℝ) / 2 := by
  by_cases hk : k = 2
  · subst hk
    norm_num [expTerm]
  · rw [expTerm_of_ne_two hk]
    linarith

lemma sum_card_parts_nat (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∑ t ∈ P.parts, t.card = n := by
  have h := Finpartition.sum_card_parts P
  simpa using h

lemma sum_card_parts_cast (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ t ∈ P.parts, (t.card : ℝ)) = (n : ℝ) := by
  exact_mod_cast sum_card_parts_nat P

lemma sum_expTerm_eq_of_perfect (P : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ∀ t ∈ P.parts, t.card = 2) :
    ∑ t ∈ P.parts, expTerm t.card = (n : ℝ) / 2 := by
  have hterm : ∀ t ∈ P.parts, expTerm t.card = (1 : ℝ) := by
    intro t ht
    rw [h t ht]
    exact expTerm_two
  have h2 : (∑ t ∈ P.parts, (t.card : ℝ)) = (n : ℝ) := sum_card_parts_cast P
  have h2' : (∑ t ∈ P.parts, (2 : ℝ)) = (n : ℝ) := by
    calc
      (∑ t ∈ P.parts, (2 : ℝ)) = ∑ t ∈ P.parts, (t.card : ℝ) :=
        Finset.sum_congr rfl (fun t ht => by rw [h t ht]; norm_num)
      _ = (n : ℝ) := h2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_const, nsmul_eq_mul] at h2'
  nlinarith

lemma sum_expTerm_le_of_not_perfect (P : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ¬ ∀ t ∈ P.parts, t.card = 2) :
    ∑ t ∈ P.parts, expTerm t.card ≤ (n : ℝ) / 2 - 1 / 48 := by
  classical
  push Not at h
  obtain ⟨t0, ht0, ht0ne⟩ := h
  have hsum : (∑ t ∈ P.parts, (t.card : ℝ)) = (n : ℝ) := sum_card_parts_cast P
  have hhalf : (∑ t ∈ P.parts, (t.card : ℝ) / 2) = (n : ℝ) / 2 := by
    rw [← Finset.sum_div]
    exact congrArg (fun x : ℝ => x / 2) hsum
  have hsingle : (∑ t ∈ P.parts, (if t = t0 then (1 / 48 : ℝ) else 0)) = 1 / 48 := by
    rw [Finset.sum_ite_eq' P.parts t0 (fun _ => (1 / 48 : ℝ))]
    simp [ht0]
  have hterm : ∀ t ∈ P.parts,
      expTerm t.card ≤ (t.card : ℝ) / 2 - (if t = t0 then 1 / 48 else 0) := by
    intro t ht
    by_cases hteq : t = t0
    · subst hteq
      rw [ite_eq_left rfl, expTerm_of_ne_two ht0ne]
    · rw [ite_eq_right hteq]
      simpa using expTerm_le_half t.card
  calc
    (∑ t ∈ P.parts, expTerm t.card)
        ≤ ∑ t ∈ P.parts,
            ((t.card : ℝ) / 2 - (if t = t0 then 1 / 48 else 0)) :=
          Finset.sum_le_sum hterm
    _ = (∑ t ∈ P.parts, (t.card : ℝ) / 2) -
          ∑ t ∈ P.parts, (if t = t0 then (1 / 48 : ℝ) else 0) :=
          Finset.sum_sub_distrib _ _
    _ = (n : ℝ) / 2 - 1 / 48 := by rw [hhalf, hsingle]

lemma prod_block_bound_eq {K M X : ℝ} (hX : 0 < X)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card) =
      K ^ P.parts.card * M ^ n * X ^ (∑ t ∈ P.parts, expTerm t.card) := by
  classical
  calc
    (∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card))
        = (∏ t ∈ P.parts, K) * (∏ t ∈ P.parts, M ^ t.card) *
            (∏ t ∈ P.parts, X ^ expTerm t.card) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = K ^ P.parts.card * M ^ (∑ t ∈ P.parts, t.card) *
          X ^ (∑ t ∈ P.parts, expTerm t.card) := by
          rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            prod_rpow_eq_rpow_sum _ _ hX]
    _ = K ^ P.parts.card * M ^ n * X ^ (∑ t ∈ P.parts, expTerm t.card) := by
          rw [sum_card_parts_nat P]


/-- Version of the per-block bound using `X ^ expTerm t.card`. -/
theorem blockFinset_card_le_bound_exp (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (t : Finset (Fin n)),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 1 ≤ t.card →
        ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
          (hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card := by
  obtain ⟨M, hM1, hM⟩ := blockFinset_card_le_bound A B hΔ
  refine ⟨M, hM1, ?_⟩
  intro u X hTu t hu hX huX hcard
  have hb := hM u X hTu t hu hX huX hcard
  by_cases h2 : t.card = 2
  · rw [h2] at hb ⊢
    rw [ite_eq_left rfl] at hb
    rw [expTerm_two, Real.rpow_one]
    exact hb
  · rw [ite_eq_right h2] at hb
    rw [expTerm_of_ne_two h2]
    exact hb

/-- Fiber bound: the tuples with a fixed `f`-partition are bounded by a product
of block bounds. -/
theorem card_fiber_le_block_product (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (P : Finpartition (Finset.univ : Finset (Fin n))),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
        (((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X n).filter
          (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card : ℝ) ≤
          ∏ t ∈ P.parts,
            ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := by
  obtain ⟨M, hM1, hM⟩ := blockFinset_card_le_bound_exp A B hΔ
  refine ⟨M, hM1, ?_⟩
  intro u X hTu P hu hX huX
  have hbound : ∀ t ∈ P.parts,
      ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
        (hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card := by
    intro t ht
    have hpos : 1 ≤ t.card := by
      have := Finset.card_pos.mpr (P.nonempty_of_mem_parts ht)
      omega
    exact hM u X hTu t hu hX huX hpos
  exact card_fiber_le_prod (a := A * u ^ 4) (b := B * u ^ 6) (X := X) (n := n)
    hTu P (fun k => (hTu.T.card : ℝ) * M ^ k * (X : ℝ) ^ expTerm k) hbound


lemma partition_product_le_perfect {K M X : ℝ} (hK0 : 0 ≤ K) (hM1 : 1 ≤ M)
    (hX1 : 1 ≤ X) (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : ∀ t ∈ P.parts, t.card = 2) :
    (∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card)) ≤
      max K 1 ^ n * M ^ n * X ^ ((n : ℝ) / 2) := by
  classical
  have hprod := prod_block_bound_eq (K := K) (M := M) (X := X)
    (lt_of_lt_of_le zero_lt_one hX1) P
  have hsum := sum_expTerm_eq_of_perfect P hP
  have hparts : P.parts.card ≤ n := by
    have h := Finpartition.card_parts_le_card P
    simpa using h
  have hU1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have hKU : K ≤ max K 1 := le_max_left _ _
  have hKpow : K ^ P.parts.card ≤ max K 1 ^ n := by
    calc
      K ^ P.parts.card ≤ max K 1 ^ P.parts.card := pow_le_pow_left₀ hK0 hKU _
      _ ≤ max K 1 ^ n := pow_le_pow_right₀ hU1 hparts
  have hXnonneg : 0 ≤ X ^ ((n : ℝ) / 2) :=
    Real.rpow_nonneg (le_trans zero_le_one hX1) _
  have hMnonneg : 0 ≤ M ^ n := pow_nonneg (le_trans zero_le_one hM1) n
  calc
    (∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card))
        = K ^ P.parts.card * M ^ n * X ^ (∑ t ∈ P.parts, expTerm t.card) := hprod
    _ = K ^ P.parts.card * M ^ n * X ^ ((n : ℝ) / 2) := by rw [hsum]
    _ ≤ max K 1 ^ n * M ^ n * X ^ ((n : ℝ) / 2) := by
          have h1 : K ^ P.parts.card * M ^ n ≤ max K 1 ^ n * M ^ n :=
            mul_le_mul_of_nonneg_right hKpow hMnonneg
          exact mul_le_mul_of_nonneg_right h1 hXnonneg

lemma partition_product_le_not_perfect {K M X : ℝ} (hK0 : 0 ≤ K) (hM1 : 1 ≤ M)
    (hX1 : 1 ≤ X) (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : ¬ ∀ t ∈ P.parts, t.card = 2) :
    (∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card)) ≤
      max K 1 ^ n * M ^ n * X ^ ((n : ℝ) / 2 - 1 / 48) := by
  classical
  have hprod := prod_block_bound_eq (K := K) (M := M) (X := X)
    (lt_of_lt_of_le zero_lt_one hX1) P
  have hsum := sum_expTerm_le_of_not_perfect P hP
  have hparts : P.parts.card ≤ n := by
    have h := Finpartition.card_parts_le_card P
    simpa using h
  have hU1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have hKU : K ≤ max K 1 := le_max_left _ _
  have hKpow : K ^ P.parts.card ≤ max K 1 ^ n := by
    calc
      K ^ P.parts.card ≤ max K 1 ^ P.parts.card := pow_le_pow_left₀ hK0 hKU _
      _ ≤ max K 1 ^ n := pow_le_pow_right₀ hU1 hparts
  have hXnonneg : 0 ≤ X ^ ((n : ℝ) / 2 - 1 / 48) :=
    Real.rpow_nonneg (le_trans zero_le_one hX1) _
  have hMnonneg : 0 ≤ M ^ n := pow_nonneg (le_trans zero_le_one hM1) n
  calc
    (∏ t ∈ P.parts, (K * M ^ t.card * X ^ expTerm t.card))
        = K ^ P.parts.card * M ^ n * X ^ (∑ t ∈ P.parts, expTerm t.card) := hprod
    _ ≤ K ^ P.parts.card * M ^ n * X ^ ((n : ℝ) / 2 - 1 / 48) := by
          have hXle : X ^ (∑ t ∈ P.parts, expTerm t.card) ≤
              X ^ ((n : ℝ) / 2 - 1 / 48) :=
            Real.rpow_le_rpow_of_exponent_le hX1 hsum
          exact mul_le_mul_of_nonneg_left hXle
            (mul_nonneg (pow_nonneg hK0 _) hMnonneg)
    _ ≤ max K 1 ^ n * M ^ n * X ^ ((n : ℝ) / 2 - 1 / 48) := by
          have h1 : K ^ P.parts.card * M ^ n ≤ max K 1 ^ n * M ^ n :=
            mul_le_mul_of_nonneg_right hKpow hMnonneg
          exact mul_le_mul_of_nonneg_right h1 hXnonneg


theorem blockFinset_card_le_bound_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (n : ℕ) (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (t : Finset (Fin n)),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 1 ≤ t.card →
        ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
          (hTu.T.card : ℝ) * M ^ t.card *
            (if t.card = 2 then (X : ℝ)
             else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48)) := by
  classical
  obtain ⟨C2, _hC2pos, hC2⟩ := blockTuplesEq_two_card_le A B hΔ
  obtain ⟨C3, hC3one, hC3⟩ := blockTuplesEq_large_card_le A B hΔ
  let M : ℝ := max 1 (max C2 (max 2 (2 * C3)))
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMC2 : C2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : (2 : ℝ) ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM2C3 : 2 * C3 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3zero : 0 ≤ C3 := le_trans zero_le_one hC3one
  refine ⟨M, hM1, ?_⟩
  intro n u X hTu t hu hX huX hcard
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  have hB : ∀ p ∈ hTu.T,
      ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X t.card p).card : ℝ) ≤
        M ^ t.card *
          (if t.card = 2 then (X : ℝ)
           else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48)) := by
    intro p hp
    by_cases hs1eq : t.card = 1
    · rw [hs1eq]
      have hone := blockTuplesEq_one_card_le
        (a := A * u ^ 4) (b := B * u ^ 6) (X := X) p
      have hr : (1 : ℝ) ≤ (X : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1 / 48) :=
        Real.one_le_rpow hXr (by norm_num)
      have hcoef : (1 : ℝ) ≤ M ^ 1 * (X : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1 / 48) := by
        nlinarith [hM1, hr]
      have honeR : ((blockTuplesEq (A * u ^ 4) (B * u ^ 6) X 1 p).card : ℝ) ≤ 1 := by
        exact_mod_cast hone
      rw [ite_eq_right (by norm_num : ¬ ((1 : ℕ) = 2))]
      exact le_trans honeR hcoef
    · have hs2le : 2 ≤ t.card := by omega
      by_cases hs2eq : t.card = 2
      · rw [hs2eq]
        have hb := hC2 u X p hu hX huX
        have hcoef : C2 ≤ M ^ 2 := by
          calc
            C2 ≤ M := hMC2
            _ = M ^ 1 := (pow_one M).symm
            _ ≤ M ^ 2 := pow_le_pow_right₀ hM1 (by norm_num)
        have hstep : C2 * (X : ℝ) ≤ M ^ 2 * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hX0
        rw [ite_eq_left rfl]
        exact le_trans hb hstep
      · have hs3 : 3 ≤ t.card := by omega
        have hb := hC3 u X t.card p hu hX huX hs3
        have hcoef : C3 ^ t.card * 2 ≤ M ^ t.card := by
          have hpow : 2 * C3 ^ t.card ≤ (2 * C3) ^ t.card := by
            calc
              2 * C3 ^ t.card = 2 ^ 1 * C3 ^ t.card := by ring
              _ ≤ 2 ^ t.card * C3 ^ t.card := by
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard)
                  (pow_nonneg hC3zero t.card)
              _ = (2 * C3) ^ t.card := by rw [mul_pow]
          have hmono : (2 * C3) ^ t.card ≤ M ^ t.card :=
            pow_le_pow_left₀ (by positivity) hM2C3 t.card
          nlinarith [le_trans hpow hmono]
        have hstep : C3 ^ t.card * 2 * (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48) ≤
            M ^ t.card * (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48) :=
          mul_le_mul_of_nonneg_right hcoef
            (Real.rpow_nonneg hX0 (((t.card : ℝ)) / 2 - 1 / 48))
        rw [ite_eq_right hs2eq]
        simpa [mul_assoc] using le_trans hb hstep
  have hmain := blockFinset_card_le_uniform hTu t.card (Finset.equivFin t)
    (M ^ t.card *
      (if t.card = 2 then (X : ℝ)
       else (X : ℝ) ^ (((t.card : ℝ)) / 2 - 1 / 48))) hB
  simpa [mul_assoc] using hmain


theorem blockFinset_card_le_bound_exp_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (n : ℕ) (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (t : Finset (Fin n)),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 1 ≤ t.card →
        ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
          (hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card := by
  obtain ⟨M, hM1, hM⟩ := blockFinset_card_le_bound_all A B hΔ
  refine ⟨M, hM1, ?_⟩
  intro n u X hTu t hu hX huX hcard
  have hb := hM n u X hTu t hu hX huX hcard
  by_cases h2 : t.card = 2
  · rw [h2] at hb ⊢
    rw [ite_eq_left rfl] at hb
    rw [expTerm_two, Real.rpow_one]
    exact hb
  · rw [ite_eq_right h2] at hb
    rw [expTerm_of_ne_two h2]
    exact hb


theorem card_fiber_le_block_product_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (n : ℕ) (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6))
        (P : Finpartition (Finset.univ : Finset (Fin n))),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
        (((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X n).filter
          (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card : ℝ) ≤
          ∏ t ∈ P.parts,
            ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := by
  obtain ⟨M, hM1, hM⟩ := blockFinset_card_le_bound_exp_all A B hΔ
  refine ⟨M, hM1, ?_⟩
  intro n u X hTu P hu hX huX
  have hbound : ∀ t ∈ P.parts,
      ((blockFinset (A * u ^ 4) (B * u ^ 6) X hTu t).card : ℝ) ≤
        (hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card := by
    intro t ht
    have hpos : 1 ≤ t.card := by
      have := Finset.card_pos.mpr (P.nonempty_of_mem_parts ht)
      omega
    exact hM n u X hTu t hu hX huX hpos
  exact card_fiber_le_prod (a := A * u ^ 4) (b := B * u ^ 6) (X := X) (n := n)
    hTu P (fun k => (hTu.T.card : ℝ) * M ^ k * (X : ℝ) ^ expTerm k) hbound


/-- Split the fiber sum into perfect (all blocks of size two) and nonperfect
partitions, with separate product bounds. -/
lemma scale_T_card {a b : ℤ} (h : UniformBlockTorsionData a b) (u : ℤ)
    (hu : 1 ≤ u) : (h.scale u hu).T.card = h.T.card := by
  simp [UniformBlockTorsionData.scale]

theorem sum_fibers_split_le (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (nn : ℕ) (u X : ℕ) (hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6)),
        1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
        (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin nn)) =>
            ∀ t ∈ P.parts, t.card = 2),
          (((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X nn).filter
            (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card : ℝ)) ≤
          ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin nn)) =>
              ∀ t ∈ P.parts, t.card = 2)).card : ℝ) *
            (max (hTu.T.card : ℝ) 1 ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2)) ∧
        (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin nn)) =>
            ¬ ∀ t ∈ P.parts, t.card = 2),
          (((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X nn).filter
            (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card : ℝ)) ≤
          ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin nn)) =>
              ¬ ∀ t ∈ P.parts, t.card = 2)).card : ℝ) *
            (max (hTu.T.card : ℝ) 1 ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48)) := by
  classical
  obtain ⟨M, hM1, hM⟩ := card_fiber_le_block_product_all A B hΔ
  refine ⟨M, hM1, ?_⟩
  intro nn u X hTu hu hX huX
  have hK0 : 0 ≤ (hTu.T.card : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  let U : ℝ := max (hTu.T.card : ℝ) 1
  let fiberR : Finpartition (Finset.univ : Finset (Fin nn)) → ℝ :=
    fun P => (((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X nn).filter
      (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card : ℝ)
  let perf : Finpartition (Finset.univ : Finset (Fin nn)) → Prop :=
    fun P => ∀ t ∈ P.parts, t.card = 2
  change (∑ P ∈ Finset.univ.filter perf, fiberR P) ≤
      ((Finset.univ.filter perf).card : ℝ) *
        (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2)) ∧
    (∑ P ∈ Finset.univ.filter (fun P => ¬ perf P), fiberR P) ≤
      ((Finset.univ.filter (fun P => ¬ perf P)).card : ℝ) *
        (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48))
  have hfb : ∀ P, fiberR P ≤
      ∏ t ∈ P.parts, ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := by
    intro P
    exact hM nn u X hTu P hu hX huX
  have hper : ∀ P ∈ Finset.univ.filter perf,
      fiberR P ≤ U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨_, hPperf⟩ := hP
    calc
      fiberR P ≤ ∏ t ∈ P.parts,
          ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := hfb P
      _ ≤ max (hTu.T.card : ℝ) 1 ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2) :=
            partition_product_le_perfect hK0 hM1 hX1 P hPperf
  have hnon : ∀ P ∈ Finset.univ.filter (fun P => ¬ perf P),
      fiberR P ≤ U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨_, hPnon⟩ := hP
    calc
      fiberR P ≤ ∏ t ∈ P.parts,
          ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := hfb P
      _ ≤ max (hTu.T.card : ℝ) 1 ^ nn * M ^ nn *
            (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48) :=
            partition_product_le_not_perfect hK0 hM1 hX1 P hPnon
  constructor
  · calc
      (∑ P ∈ Finset.univ.filter perf, fiberR P)
          ≤ ∑ P ∈ Finset.univ.filter perf,
              (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2)) :=
            Finset.sum_le_sum hper
      _ = ((Finset.univ.filter perf).card : ℝ) *
            (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  · calc
      (∑ P ∈ Finset.univ.filter (fun P => ¬ perf P), fiberR P)
          ≤ ∑ P ∈ Finset.univ.filter (fun P => ¬ perf P),
              (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48)) :=
            Finset.sum_le_sum hnon
      _ = ((Finset.univ.filter (fun P => ¬ perf P)).card : ℝ) *
            (U ^ nn * M ^ nn * (X : ℝ) ^ ((nn : ℝ) / 2 - 1 / 48)) := by
            rw [Finset.sum_const, nsmul_eq_mul]


lemma card_perfect_partitions_eq_doubleFactorial (m : ℕ) :
    ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) =>
        ∀ t ∈ P.parts, t.card = 2)).card : ℝ) =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  classical
  have hsub : ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) =>
        ∀ t ∈ P.parts, t.card = 2)).card : ℝ) =
      (Fintype.card {P : Finpartition (Finset.univ : Finset (Fin (2 * m))) //
        ∀ t ∈ P.parts, t.card = 2} : ℝ) := by
    rw [Fintype.card_subtype]
  rw [hsub]
  exact_mod_cast EllipticCoverage.M3Char0Dyadic.perfect_partitions_card_eq_doubleFactorial m

/-- A perfect partition of `2r` elements has exactly `r` parts. -/
lemma perfect_parts_card_eq {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (2 * r))))
    (hP : ∀ t ∈ P.parts, t.card = 2) : P.parts.card = r := by
  have hsum := sum_card_parts_nat P
  have h2 : (∑ t ∈ P.parts, t.card) = P.parts.card * 2 := by
    rw [Finset.sum_congr rfl (fun t ht => hP t ht)]
    simp [Finset.sum_const]
  rw [h2] at hsum
  omega

/-- Sum over perfect partitions of the odd-filtered fibre. -/
lemma card_perfect_odd_sum_le {a b : ℤ} {X r : ℕ}
    (hTu : UniformBlockTorsionData a b) (C B : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ hTu.T.erase 0,
      ((blockTuplesEq a b X 2 p).card : ℝ) ≤ C)
    (hB : ∀ t : Finset (Fin (2 * r)), t.card = 2 →
      ((blockFinset a b X hTu t).card : ℝ) ≤ B) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
        ∀ t ∈ P.parts, t.card = 2),
      ((((charZeroAbscissaTuples a b X (2 * r)).filter
          (fun x => IsOddMultiplicity x)).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ))
    ≤ (Nat.doubleFactorial (2 * r - 1) : ℝ) *
        ((2 * r : ℝ) * (((hTu.T.card : ℝ) * C) * B ^ (r - 1))) := by
  classical
  let S := charZeroAbscissaTuples a b X (2 * r)
  let fiberR : Finpartition (Finset.univ : Finset (Fin (2 * r))) → ℝ :=
    fun P => (((S.filter (fun x => IsOddMultiplicity x)).filter
      (fun x => IsFvalPartition a b P x)).card : ℝ)
  let perf : Finpartition (Finset.univ : Finset (Fin (2 * r))) → Prop :=
    fun P => ∀ t ∈ P.parts, t.card = 2
  let const : ℝ := (2 * r : ℝ) * (((hTu.T.card : ℝ) * C) * B ^ (r - 1))
  have hterm : ∀ P ∈ Finset.univ.filter perf, fiberR P ≤ const := by
    intro P hPmem
    have hP : ∀ t ∈ P.parts, t.card = 2 := (Finset.mem_filter.mp hPmem).2
    have hpcard := perfect_parts_card_eq P hP
    have hstep := card_odd_fiber_le_sum_marked (a := a) (b := b) (X := X) P hP
    have hstep2 : (∑ i : Fin (2 * r),
        (((S.filter (fun x => IsFvalPartition a b P x ∧
          x ((partitionMatching ⟨P, hP⟩).val i) ≠ x i)).card : ℝ))) ≤
        ∑ _i : Fin (2 * r), ((((hTu.T.card : ℝ) * C) * B ^ (r - 1))) := by
      apply Finset.sum_le_sum
      intro i _
      have hm := card_fiber_marked_le (hTu := hTu) (P := P) hP i C B hC0 hC
        (fun t ht => hB t (hP t ht))
      rw [hpcard] at hm
      exact hm
    calc
      fiberR P = ((((S.filter (fun x => IsOddMultiplicity x)).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) := by rfl
      _ ≤ ∑ i : Fin (2 * r),
          (((S.filter (fun x => IsFvalPartition a b P x ∧
            x ((partitionMatching ⟨P, hP⟩).val i) ≠ x i)).card : ℝ)) := hstep
      _ ≤ ∑ _i : Fin (2 * r), ((((hTu.T.card : ℝ) * C) * B ^ (r - 1))) := hstep2
      _ = const := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          dsimp only [const]
          push_cast
          ring
  calc
    (∑ P ∈ Finset.univ.filter perf, fiberR P)
        ≤ ∑ _P ∈ Finset.univ.filter perf, const := Finset.sum_le_sum hterm
    _ = (Nat.doubleFactorial (2 * r - 1) : ℝ) * const := by
        rw [Finset.sum_const, nsmul_eq_mul,
          card_perfect_partitions_eq_doubleFactorial r]
    _ = (Nat.doubleFactorial (2 * r - 1) : ℝ) *
        ((2 * r : ℝ) * (((hTu.T.card : ℝ) * C) * B ^ (r - 1))) := by
        dsimp only [const]



/-- The odd-filtered tuples are covered by their `f`-partition fibres. -/
lemma card_odd_le_sum_fibers {a b : ℤ} {X n : ℕ} :
    (((charZeroAbscissaTuples a b X n).filter
        (fun x => IsOddMultiplicity x)).card) ≤
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card) := by
  classical
  let S := (charZeroAbscissaTuples a b X n).filter (fun x => IsOddMultiplicity x)
  let Φ : (Fin n → ℤ) → Finpartition (Finset.univ : Finset (Fin n)) :=
    fun x => fvalPartition (fval a b x)
  have hsub : S ⊆ Finset.univ.biUnion
      (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        S.filter (fun x => IsFvalPartition a b P x)) := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨Φ x, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx, isFvalPartition_fvalPartition a b x⟩
  calc
    S.card ≤ (Finset.univ.biUnion
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          S.filter (fun x => IsFvalPartition a b P x))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (S.filter (fun x => IsFvalPartition a b P x)).card :=
      Finset.card_biUnion_le
    _ = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card) := by
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.filter_filter]

/-- Split the odd-filtered count into perfect and nonperfect partitions. -/
lemma card_odd_le_split {a b : ℤ} {X n : ℕ} :
    (((charZeroAbscissaTuples a b X n).filter
        (fun x => IsOddMultiplicity x)).card : ℝ) ≤
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) +
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ¬ ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) := by
  classical
  have htot := card_odd_le_sum_fibers (a := a) (b := b) (X := X) (n := n)
  have hcast : (((charZeroAbscissaTuples a b X n).filter
      (fun x => IsOddMultiplicity x)).card : ℝ) ≤
      ((∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card) : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))))
    (p := fun P => ∀ t ∈ P.parts, t.card = 2)
    (f := fun P => (((charZeroAbscissaTuples a b X n).filter
      (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card))
  have hsplitR :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) +
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ¬ ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) =
      (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) := by
    exact_mod_cast hsplit
  calc
    (((charZeroAbscissaTuples a b X n).filter
        (fun x => IsOddMultiplicity x)).card : ℝ)
        ≤ ((∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          (((charZeroAbscissaTuples a b X n).filter
            (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card) : ℕ) : ℝ) := hcast
    _ = (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) := by
          rw [Nat.cast_sum]
    _ = _ := hsplitR.symm

lemma card_nonperfect_partitions_le_pow (n : ℕ) :
    ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        ¬ ∀ t ∈ P.parts, t.card = 2)).card : ℝ) ≤ (n : ℝ) ^ n := by
  classical
  have h1 : (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        ¬ ∀ t ∈ P.parts, t.card = 2)).card ≤
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).card ≤ n ^ n := by
    simpa using card_finpartition_le_pow n
  exact_mod_cast le_trans h1 h2

/-- Nonperfect partitions contribute the deficit-saving bound. -/
lemma card_nonperfect_odd_sum_le {a b : ℤ} {X r : ℕ}
    (hTu : UniformBlockTorsionData a b) (M : ℝ) (hM1 : 1 ≤ M) (hX1 : 1 ≤ X)
    (hprod : ∀ (P : Finpartition (Finset.univ : Finset (Fin (2 * r)))),
      (((charZeroAbscissaTuples a b X (2 * r)).filter
        (fun x => IsFvalPartition a b P x)).card : ℝ) ≤
        ∏ t ∈ P.parts,
          ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card)) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
        ¬ ∀ t ∈ P.parts, t.card = 2),
      (((charZeroAbscissaTuples a b X (2 * r)).filter
        (fun x => IsOddMultiplicity x ∧ IsFvalPartition a b P x)).card : ℝ)) ≤
      (2 * r : ℝ) ^ (2 * r) *
        (max (hTu.T.card : ℝ) 1 ^ (2 * r) * M ^ (2 * r) *
          (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
  classical
  let S := charZeroAbscissaTuples a b X (2 * r)
  let fiberOdd : Finpartition (Finset.univ : Finset (Fin (2 * r))) → ℝ :=
    fun P => ((S.filter (fun x => IsOddMultiplicity x ∧
      IsFvalPartition a b P x)).card : ℝ)
  let fiberAll : Finpartition (Finset.univ : Finset (Fin (2 * r))) → ℝ :=
    fun P => ((S.filter (fun x => IsFvalPartition a b P x)).card : ℝ)
  let C0 : ℝ := max (hTu.T.card : ℝ) 1 ^ (2 * r) * M ^ (2 * r) *
    (X : ℝ) ^ ((r : ℝ) - 1 / 48)
  have hK0 : 0 ≤ (hTu.T.card : ℝ) := by positivity
  have hterm : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
        ¬ ∀ t ∈ P.parts, t.card = 2), fiberOdd P ≤ C0 := by
    intro P hPmem
    have hPnon : ¬ ∀ t ∈ P.parts, t.card = 2 := (Finset.mem_filter.mp hPmem).2
    have hsub : S.filter (fun x => IsOddMultiplicity x ∧
        IsFvalPartition a b P x) ⊆ S.filter (fun x => IsFvalPartition a b P x) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    have hcard : fiberOdd P ≤ fiberAll P := by
      dsimp only [fiberOdd, fiberAll]
      exact_mod_cast Finset.card_le_card hsub
    have hprodP := hprod P
    have hparts := partition_product_le_not_perfect (K := (hTu.T.card : ℝ))
      (M := M) (X := (X : ℝ)) hK0 hM1 (by exact_mod_cast hX1) P hPnon
    have hexp : ((2 * r : ℝ) / 2 - 1 / 48) = (r : ℝ) - 1 / 48 := by
      ring
    calc
      fiberOdd P ≤ fiberAll P := hcard
      _ ≤ ∏ t ∈ P.parts,
          ((hTu.T.card : ℝ) * M ^ t.card * (X : ℝ) ^ expTerm t.card) := hprodP
      _ ≤ max (hTu.T.card : ℝ) 1 ^ (2 * r) * M ^ (2 * r) *
          (X : ℝ) ^ ((2 * r : ℝ) / 2 - 1 / 48) := by
        convert hparts using 2
        congr 1
        rw [Nat.cast_mul]
        norm_num
      _ = C0 := by
        rw [hexp]
  have hcount : ((Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
        ¬ ∀ t ∈ P.parts, t.card = 2)).card : ℝ) ≤ (2 * r : ℝ) ^ (2 * r) := by
    simpa using card_nonperfect_partitions_le_pow (2 * r)
  calc
    (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ¬ ∀ t ∈ P.parts, t.card = 2), fiberOdd P)
        ≤ ∑ _P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
            ¬ ∀ t ∈ P.parts, t.card = 2), C0 := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
            ¬ ∀ t ∈ P.parts, t.card = 2)).card : ℝ) * C0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * r : ℝ) ^ (2 * r) * C0 := by
        exact mul_le_mul_of_nonneg_right hcount (by
          dsimp only [C0]
          positivity)
    _ = _ := by rfl



/-- The total count is bounded by the sum of the perfect and nonperfect fiber
sums. -/
lemma card_charZero_le_split {a b : ℤ} {X : ℕ} :
    ((charZeroAbscissaTuples a b X n).card : ℝ) ≤
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) +
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ¬ ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) := by
  classical
  have htot := card_charZero_le_sum_fibers (a := a) (b := b) (X := X) (n := n)
  have hcast : ((charZeroAbscissaTuples a b X n).card : ℝ) ≤
      ((∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        ((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))))
    (p := fun P => ∀ t ∈ P.parts, t.card = 2)
    (f := fun P => ((charZeroAbscissaTuples a b X n).filter
      (fun x => IsFvalPartition a b P x)).card)
  have hsplitR :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) +
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          ¬ ∀ t ∈ P.parts, t.card = 2),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) =
      (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) := by
    exact_mod_cast hsplit
  calc
    ((charZeroAbscissaTuples a b X n).card : ℝ)
        ≤ ((∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          ((charZeroAbscissaTuples a b X n).filter
            (fun x => IsFvalPartition a b P x)).card : ℕ) : ℝ) := hcast
    _ = (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (((charZeroAbscissaTuples a b X n).filter
          (fun x => IsFvalPartition a b P x)).card : ℝ)) := by
          rw [Nat.cast_sum]
    _ = _ := hsplitR.symm


lemma agg_per_pair {U M D X : ℝ} {m : ℕ} (hU0 : 0 ≤ U) (hM0 : 0 ≤ M)
    (hUM : U * M ≤ D) (hX0 : 0 ≤ X) :
    U ^ (2 * m) * M ^ (2 * m) * X ^ m ≤ D ^ (2 * m) * X ^ m := by
  have hpow := pow_le_pow_left₀ (mul_nonneg hU0 hM0) hUM (2 * m)
  rw [← mul_pow]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hX0 m)

lemma agg_nonperfect {U M D X k : ℝ} {m : ℕ}
    (hU0 : 0 ≤ U) (hM0 : 0 ≤ M) (hUM : U * M ≤ D) (hX : 0 < X)
    (hk0 : 0 ≤ k) :
    k * (U ^ (2 * m) * M ^ (2 * m) * X ^ ((m : ℝ) - 1 / 48)) ≤
      D ^ (2 * m) * X ^ m * k * X ^ (-(1 / 48) : ℝ) := by
  have hpow := pow_le_pow_left₀ (mul_nonneg hU0 hM0) hUM (2 * m)
  have hXsplit : X ^ ((m : ℝ) - 1 / 48) = X ^ m * X ^ (-(1 / 48) : ℝ) := by
    rw [show (m : ℝ) - 1 / 48 = (m : ℝ) + (-(1 / 48)) by ring, Real.rpow_add hX,
      Real.rpow_natCast]
  calc
    k * (U ^ (2 * m) * M ^ (2 * m) * X ^ ((m : ℝ) - 1 / 48))
        = k * ((U * M) ^ (2 * m) * (X ^ m * X ^ (-(1 / 48) : ℝ))) := by
          rw [← mul_pow, hXsplit]
    _ ≤ k * (D ^ (2 * m) * (X ^ m * X ^ (-(1 / 48) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hk0
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = D ^ (2 * m) * X ^ m * k * X ^ (-(1 / 48) : ℝ) := by ring


/-- Theorem 1, assembled from the perfect/nonperfect split. -/
theorem lem_zero_refined_concrete_of_torsion (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hT : UniformBlockTorsionData A B) :
    ∃ D_E : ℝ, 1 ≤ D_E ∧
      ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
        ((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X (2 * m)).card : ℝ) ≤
          D_E ^ (2 * m) * (X : ℝ) ^ m *
            ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48) : ℝ)) := by
  classical
  obtain ⟨M, hM1, hsplit⟩ := sum_fibers_split_le A B hΔ
  let U : ℝ := max (hT.T.card : ℝ) 1
  let D : ℝ := max 1 (U * M)
  have hU0 : 0 ≤ U := le_trans zero_le_one (le_max_right _ _)
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hUM : U * M ≤ D := le_max_right 1 (U * M)
  have hD0 : 0 ≤ D := le_trans zero_le_one (le_max_left 1 (U * M))
  have hD1 : 1 ≤ D := le_max_left 1 (U * M)
  refine ⟨D, hD1, ?_⟩
  intro u m X hu hm hX huX
  have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
  let hTu : UniformBlockTorsionData (A * u ^ 4) (B * u ^ 6) :=
    hT.scale (u : ℤ) huZ
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hTcard : hTu.T.card = hT.T.card := by
    dsimp [hTu]
    exact scale_T_card hT (u : ℤ) huZ
  have hexp : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by
    push_cast
    ring
  have hsplitm := hsplit (2 * m) u X hTu hu hX huX
  rw [hTcard, hexp] at hsplitm
  let perf : Finpartition (Finset.univ : Finset (Fin (2 * m))) → Prop :=
    fun P => ∀ t ∈ P.parts, t.card = 2
  let fiberNat : Finpartition (Finset.univ : Finset (Fin (2 * m))) → ℕ :=
    fun P => ((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X (2 * m)).filter
      (fun x => IsFvalPartition (A * u ^ 4) (B * u ^ 6) P x)).card
  let total : ℝ :=
    ((charZeroAbscissaTuples (A * u ^ 4) (B * u ^ 6) X (2 * m)).card : ℝ)
  let pairs : ℝ := ∑ P ∈ Finset.univ.filter perf, (fiberNat P : ℝ)
  let other : ℝ := ∑ P ∈ Finset.univ.filter (fun P => ¬ perf P), (fiberNat P : ℝ)
  have hcount : total ≤ pairs + other := by
    simpa [total, pairs, other, fiberNat, perf] using
      (card_charZero_le_split (a := A * u ^ 4) (b := B * u ^ 6) (X := X) (n := 2 * m))
  have hperfEq : ((Finset.univ.filter perf).card : ℝ) =
      (Fintype.card (EllipticCoverage.M3Char0Dyadic.Pairing (2 * m)) : ℝ) := by
    dsimp [perf]
    rw [card_perfect_partitions_eq_doubleFactorial m,
      EllipticCoverage.M3Char0Dyadic.perfect_pairings_card_eq_doubleFactorial m]
  have hpairs :
      pairs ≤ (Fintype.card (EllipticCoverage.M3Char0Dyadic.Pairing (2 * m)) : ℝ) *
        (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ m) := by
    calc
      pairs ≤ ((Finset.univ.filter perf).card : ℝ) *
          (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ m) := by
            simpa [pairs, fiberNat, perf] using hsplitm.1
      _ = (Fintype.card (EllipticCoverage.M3Char0Dyadic.Pairing (2 * m)) : ℝ) *
          (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ m) := by rw [hperfEq]
  have hpair :
      U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ m ≤ D ^ (2 * m) * (X : ℝ) ^ m :=
    agg_per_pair hU0 hM0 hUM (le_of_lt hXpos)
  have hk0 : 0 ≤ (((2 * m : ℕ) : ℝ) ^ (2 * m)) := by positivity
  have hother_nat :
      other ≤ (((2 * m : ℕ) : ℝ) ^ (2 * m)) *
        (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ ((m : ℝ) - 1 / 48)) := by
    calc
      other ≤ ((Finset.univ.filter (fun P => ¬ perf P)).card : ℝ) *
          (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ ((m : ℝ) - 1 / 48)) := by
            simpa [other, fiberNat, perf] using hsplitm.2
      _ ≤ (((2 * m : ℕ) : ℝ) ^ (2 * m)) *
          (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ ((m : ℝ) - 1 / 48)) := by
            apply mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa [perf] using card_nonperfect_partitions_le_pow (2 * m)
  have hother :
      other ≤ D ^ (2 * m) * (X : ℝ) ^ m * (((2 * m : ℕ) : ℝ) ^ (2 * m)) *
        (X : ℝ) ^ (-(1 / 48) : ℝ) :=
    calc
      other ≤ (((2 * m : ℕ) : ℝ) ^ (2 * m)) *
          (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ ((m : ℝ) - 1 / 48)) := hother_nat
      _ ≤ D ^ (2 * m) * (X : ℝ) ^ m * (((2 * m : ℕ) : ℝ) ^ (2 * m)) *
          (X : ℝ) ^ (-(1 / 48) : ℝ) :=
            agg_nonperfect hU0 hM0 hUM hXpos hk0
  have hother' :
      other ≤ D ^ (2 * m) * (X : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m) *
        (X : ℝ) ^ (-(1 / 48) : ℝ) := by
    simpa [Nat.cast_mul] using hother
  exact EllipticCoverage.M3Char0Dyadic.lem_zero_refined_concrete m hm D (X : ℝ)
    total pairs other (U ^ (2 * m) * M ^ (2 * m) * (X : ℝ) ^ m)
    hX1 hD0 hcount hpair hpairs hother'

set_option maxHeartbeats 2000000 in
/-- Concrete non-paired count with odd abscissa multiplicity: dyadic saving. -/
theorem lem_nonpaired_concrete_of_torsion (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hT : UniformBlockTorsionData A B) :
    ∃ C_E : ℝ, 1 ≤ C_E ∧
      ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
        (((charZeroAbscissaTuples A B X (2 * r)).filter
          (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
          C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
  classical
  obtain ⟨Cnz, hCnz1, hCnz⟩ := blockTuples_nonzero_pair_card_le A B hΔ
  obtain ⟨M, hM1, hMexp⟩ := blockFinset_card_le_bound_exp_all A B hΔ
  let A₁ : ℤ := A * (1 : ℤ) ^ 4
  let B₁ : ℤ := B * (1 : ℤ) ^ 6
  have hA1 : A * (1 : ℤ) ^ 4 = A := by norm_num
  have hB1 : B * (1 : ℤ) ^ 6 = B := by norm_num
  have hTu1 : UniformBlockTorsionData A₁ B₁ := by
    dsimp only [A₁, B₁]
    simpa using hT
  let T : ℝ := (hTu1.T.card : ℝ)
  let K : ℝ := max T 1
  let C_E : ℝ := max 2 (max (K * M) (max (T * Cnz) (T * M ^ 2)))
  have hCE2 : (2 : ℝ) ≤ C_E := le_max_left _ _
  have hCE1 : (1 : ℝ) ≤ C_E := le_trans (by norm_num) hCE2
  have hCEKM : K * M ≤ C_E :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCETCnz : T * Cnz ≤ C_E :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCETM2 : T * M ^ 2 ≤ C_E :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hCnz0 : 0 ≤ Cnz := le_trans zero_le_one hCnz1
  have hM2nonneg : 0 ≤ T * M ^ 2 := mul_nonneg hT0 (pow_nonneg (le_trans zero_le_one hM1) 2)
  have hCEsq1 : (1 : ℝ) ≤ C_E ^ 2 := one_le_pow₀ hCE1
  refine ⟨C_E ^ 2, hCEsq1, ?_⟩
  intro r X hr hX
  rw [← hA1, ← hB1]
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := le_trans zero_le_one hXr
  let oddS : Finset (Fin (2 * r) → ℤ) :=
    (charZeroAbscissaTuples A₁ B₁ X (2 * r)).filter
      (fun x => IsOddMultiplicity x)
  let oddFiber : Finpartition (Finset.univ : Finset (Fin (2 * r))) → ℝ :=
    fun P => ((oddS.filter (fun x => IsFvalPartition A₁ B₁ P x)).card : ℝ)
  change (oddS.card : ℝ) ≤
    (C_E ^ 2) ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)
  let Cpair : ℝ := Cnz * (X : ℝ) ^ ((1 : ℝ) - 1 / 48)
  have hCpair0 : 0 ≤ Cpair :=
    mul_nonneg hCnz0 (Real.rpow_nonneg hX0 _)
  have hC : ∀ p ∈ hTu1.T.erase 0,
      ((blockTuplesEq A₁ B₁ X 2 p).card : ℝ) ≤ Cpair := by
    intro p hp
    have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
    have h := hCnz 1 X p (by norm_num) hX (by simpa using hX) hp0
    rw [← blockTuples_singleton_eq]
    exact h
  have hB : ∀ t : Finset (Fin (2 * r)), t.card = 2 →
      ((blockFinset A₁ B₁ X hTu1 t).card : ℝ) ≤ T * M ^ 2 * (X : ℝ) := by
    intro t ht
    have hpos : 1 ≤ t.card := by omega
    have h := hMexp (2 * r) 1 X hTu1 t (by norm_num) hX (by simpa using hX) hpos
    rw [ht] at h
    have hexp2 : expTerm 2 = 1 := by simp [expTerm]
    rw [hexp2] at h
    simpa [T, mul_assoc, A₁, B₁] using h
  have hperf := card_perfect_odd_sum_le (a := A₁) (b := B₁) (X := X) (r := r)
    hTu1 Cpair (T * M ^ 2 * (X : ℝ)) hCpair0 hC hB
  have hperf' : (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ∀ t ∈ P.parts, t.card = 2), oddFiber P) ≤
      (Nat.doubleFactorial (2 * r - 1) : ℝ) *
        ((2 * r : ℝ) * ((T * Cpair) * (T * M ^ 2 * (X : ℝ)) ^ (r - 1))) := by
    simpa [oddS, oddFiber, T] using hperf
  have hdf : (Nat.doubleFactorial (2 * r - 1) : ℝ) * (2 * r : ℝ) ≤
      (2 * r : ℝ) ^ (2 * r) := by
    have hnat : Nat.doubleFactorial (2 * r - 1) * (2 * r) ≤ (2 * r) ^ (2 * r) := by
      calc
        Nat.doubleFactorial (2 * r - 1) * (2 * r)
            ≤ Nat.factorial (2 * r - 1) * (2 * r) :=
          Nat.mul_le_mul_right _ (Nat.doubleFactorial_le_factorial _)
        _ = Nat.factorial (2 * r) := by
            conv_rhs =>
              rw [show 2 * r = 2 * r - 1 + 1 by omega]
              rw [Nat.factorial_succ]
            rw [show 2 * r - 1 + 1 = 2 * r by omega]
            ring
        _ ≤ (2 * r) ^ (2 * r) := Nat.factorial_le_pow (2 * r)
    exact_mod_cast hnat
  have hconst : (T * Cnz) * (T * M ^ 2) ^ (r - 1) ≤ C_E ^ (2 * r) := by
    have h3 : (T * M ^ 2) ^ (r - 1) ≤ C_E ^ (r - 1) :=
      pow_le_pow_left₀ hM2nonneg hCETM2 _
    calc
      (T * Cnz) * (T * M ^ 2) ^ (r - 1) ≤ C_E * C_E ^ (r - 1) :=
        mul_le_mul hCETCnz h3 (pow_nonneg hM2nonneg _) (le_trans zero_le_one hCE1)
      _ = C_E ^ r := by
          rw [show r = (r - 1) + 1 by omega, pow_succ']
          rw [show r - 1 + 1 - 1 = r - 1 by omega]
      _ ≤ C_E ^ (2 * r) := pow_le_pow_right₀ hCE1 (by omega)
  have hperf_bound :
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ∀ t ∈ P.parts, t.card = 2), oddFiber P) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
    calc
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ∀ t ∈ P.parts, t.card = 2), oddFiber P)
          ≤ (Nat.doubleFactorial (2 * r - 1) : ℝ) *
              ((2 * r : ℝ) * ((T * Cpair) * (T * M ^ 2 * (X : ℝ)) ^ (r - 1))) := hperf'
      _ = ((Nat.doubleFactorial (2 * r - 1) : ℝ) * (2 * r : ℝ)) *
            ((T * Cnz) * (T * M ^ 2) ^ (r - 1)) *
            ((X : ℝ) ^ ((1 : ℝ) - 1 / 48) * (X : ℝ) ^ (r - 1)) := by
          dsimp only [Cpair]
          rw [mul_pow]
          ring
      _ = ((Nat.doubleFactorial (2 * r - 1) : ℝ) * (2 * r : ℝ)) *
            ((T * Cnz) * (T * M ^ 2) ^ (r - 1)) *
            ((X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
          congr 1
          have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hXr
          rw [← Real.rpow_natCast (X : ℝ) (r - 1)]
          rw [← Real.rpow_add hXpos]
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ r)]
          ring
      _ ≤ (2 * r : ℝ) ^ (2 * r) * C_E ^ (2 * r) *
            (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
          gcongr
      _ = C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by ring
  have hprod : ∀ (P : Finpartition (Finset.univ : Finset (Fin (2 * r)))),
      (((charZeroAbscissaTuples A₁ B₁ X (2 * r)).filter
        (fun x => IsFvalPartition A₁ B₁ P x)).card : ℝ) ≤
        ∏ t ∈ P.parts,
          (T * M ^ t.card * (X : ℝ) ^ expTerm t.card) := by
    intro P
    have hbound : ∀ t ∈ P.parts,
        ((blockFinset A₁ B₁ X hTu1 t).card : ℝ) ≤
          T * M ^ t.card * (X : ℝ) ^ expTerm t.card := by
      intro t ht
      have hpos : 1 ≤ t.card := by
        have := Finset.card_pos.mpr (P.nonempty_of_mem_parts ht)
        omega
      have h := hMexp (2 * r) 1 X hTu1 t (by norm_num) hX (by simpa using hX) hpos
      simpa [T, mul_assoc, A₁, B₁] using h
    exact card_fiber_le_prod (a := A₁) (b := B₁) (X := X) (n := 2 * r)
      hTu1 P (fun k => T * M ^ k * (X : ℝ) ^ expTerm k) hbound
  have hnon := card_nonperfect_odd_sum_le (a := A₁) (b := B₁) (X := X) (r := r)
    hTu1 M hM1 hX hprod
  have hnon' : (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ¬ ∀ t ∈ P.parts, t.card = 2), oddFiber P) ≤
      (2 * r : ℝ) ^ (2 * r) *
        (max (hTu1.T.card : ℝ) 1 ^ (2 * r) * M ^ (2 * r) *
          (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
    simpa [oddS, oddFiber, Finset.filter_filter] using hnon
  have hnon_bound :
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ¬ ∀ t ∈ P.parts, t.card = 2), oddFiber P) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
    have hKM : K * M ≤ C_E := hCEKM
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    have hM0 : 0 ≤ M := le_trans zero_le_one hM1
    calc
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ¬ ∀ t ∈ P.parts, t.card = 2), oddFiber P)
          ≤ (2 * r : ℝ) ^ (2 * r) *
              (max (hTu1.T.card : ℝ) 1 ^ (2 * r) * M ^ (2 * r) *
                (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := hnon'
      _ = (2 * r : ℝ) ^ (2 * r) * ((K * M) ^ (2 * r) *
              (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
          dsimp only [T, K]
          rw [mul_pow]
          ring
      _ ≤ (2 * r : ℝ) ^ (2 * r) * (C_E ^ (2 * r) *
              (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
          gcongr
      _ = C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by ring
  have htotal : (oddS.card : ℝ) ≤
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ∀ t ∈ P.parts, t.card = 2), oddFiber P) +
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin (2 * r))) =>
          ¬ ∀ t ∈ P.parts, t.card = 2), oddFiber P) := by
    simpa [oddS, oddFiber, Finset.filter_filter] using card_odd_le_split (a := A₁) (b := B₁) (X := X) (n := 2 * r)
  let target : ℝ := C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) *
    (X : ℝ) ^ ((r : ℝ) - 1 / 48)
  have htarget0 : 0 ≤ target := by
    dsimp only [target]
    positivity
  have h2le : (2 : ℝ) ≤ C_E ^ (2 * r) := by
    have h1 : C_E ≤ C_E ^ (2 * r) := le_self_pow₀ hCE1 (by omega)
    exact le_trans hCE2 h1
  calc
    (oddS.card : ℝ) ≤ _ := htotal
    _ ≤ target + target := add_le_add hperf_bound hnon_bound
    _ = 2 * target := by ring
    _ ≤ C_E ^ (2 * r) * target := mul_le_mul_of_nonneg_right h2le htarget0
    _ = (C_E ^ 2) ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
        dsimp only [target]
        ring_nf
end

end EllipticCoverage.M4Char0
