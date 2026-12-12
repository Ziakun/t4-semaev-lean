-- SPDX-License-Identifier: Apache-2.0
import Mathlib
import EllipticCoverage.M4Semaev.SemaevBiconditional
import EllipticCoverage.M4Char0.BlockCountLemmas
import EllipticCoverage.M4Core.CurveModel
import EllipticCoverage.M3Char0Dyadic.DyadicEnergy
import EllipticCoverage.M3Final.SizeChebyshevClose
import EllipticCoverage.M1CleanTransfer.WordTransfer

open Finset
open scoped BigOperators

namespace EllipticCoverage.M4Energy

set_option linter.style.haveILetI false

open EllipticCoverage

attribute [local instance] Classical.propDecidable

/-! ### Splitting a sum over `Fin (2r)` -/

private lemma sum_fin_two_mul {G : Type*} [AddCommMonoid G] {r : ℕ}
    (f : Fin (2 * r) → G) :
    (∑ i : Fin (2 * r), f i) =
      (∑ i : Fin r, f ⟨i.val, by omega⟩) +
        (∑ i : Fin r, f ⟨r + i.val, by omega⟩) := by
  classical
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    finSumFinEquiv.trans (finCongr (by omega : r + r = 2 * r))
  have h1 : (∑ i : Fin (2 * r), f i) =
      ∑ s : Fin r ⊕ Fin r, f (e s) :=
    (Fintype.sum_equiv e (fun s => f (e s)) f (by intro x; rfl)).symm
  rw [h1, Fintype.sum_sum_type]
  simp only [e, finSumFinEquiv, finCongr, Equiv.trans_apply, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]
  congr 1

/-! ### Casting integer Semaev evaluations into a ring -/

private lemma pointEval_intCast {F : Type*} [CommRing F] (N : ℕ) (x : Fin N → ℤ)
    (a b : ℤ) :
    M1SemaevEval.pointEval N (fun i => (x i : F)) (a : F) (b : F) =
      (Int.castRingHom F) ∘ M1SemaevEval.pointEval N x a b := by
  funext i
  simp only [Function.comp_apply, M1SemaevEval.pointEval]
  split_ifs <;> rfl

private lemma eval₂_pointEval_intCast {F : Type*} [CommRing F] (N : ℕ)
    (x : Fin N → ℤ) (a b : ℤ) (P : MvPolynomial (Fin (N + 2)) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom F)
        (M1SemaevEval.pointEval N (fun i => (x i : F)) (a : F) (b : F)) P =
      ((MvPolynomial.eval (M1SemaevEval.pointEval N x a b) P : ℤ) : F) := by
  have h := MvPolynomial.eval₂_comp_left (k := Int.castRingHom F)
    (f := RingHom.id ℤ) (g := M1SemaevEval.pointEval N x a b) (p := P)
  simp only [RingHom.comp_id] at h
  rw [pointEval_intCast]
  exact h.symm

/-! ### Generic abscissa tuples and zero-sum pairs -/

private def allAbscissaTuples (X : ℕ) (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (1 : ℤ) (X : ℤ))

private noncomputable def abscissaTuple {G : Type*} (xOf : G → ℤ) (r : ℕ)
    (q : (Fin r → G) × (Fin r → G)) : Fin (2 * r) → ℤ :=
  fun i =>
    if h : i.val < r then xOf (q.1 ⟨i.val, h⟩)
    else xOf (q.2 ⟨i.val - r, by omega⟩)


private lemma abscissaTuple_filter_card {G : Type*} (xOf : G → ℤ) (r : ℕ)
    (q : (Fin r → G) × (Fin r → G)) (a : ℤ) :
    (Finset.univ.filter (fun i : Fin (2 * r) => abscissaTuple xOf r q i = a)).card =
      (Finset.univ.filter (fun i : Fin r => xOf (q.1 i) = a)).card +
        (Finset.univ.filter (fun i : Fin r => xOf (q.2 i) = a)).card := by
  classical
  calc
    (Finset.univ.filter (fun i : Fin (2 * r) => abscissaTuple xOf r q i = a)).card
        = ∑ i : Fin (2 * r), (if abscissaTuple xOf r q i = a then 1 else 0) := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = (∑ i : Fin r, (if xOf (q.1 i) = a then 1 else 0)) +
          (∑ i : Fin r, (if xOf (q.2 i) = a then 1 else 0)) := by
          rw [sum_fin_two_mul]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [abscissaTuple]
    _ = (Finset.univ.filter (fun i : Fin r => xOf (q.1 i) = a)).card +
          (Finset.univ.filter (fun i : Fin r => xOf (q.2 i) = a)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]

private def zeroSumPairTuples {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : Finset ((Fin r → G) × (Fin r → G)) :=
  ((Fintype.piFinset (fun _ : Fin r => F)) ×ˢ
      (Fintype.piFinset (fun _ : Fin r => F))).filter
    (fun q => (∑ i, q.1 i) + (∑ i, q.2 i) = 0)

private lemma zeroSumPairTuples_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (xOf : G → ℤ) {r : ℕ}
    (hfib : ∀ a : ℤ, (F.filter (fun P => xOf P = a)).card ≤ 2) :
    (zeroSumPairTuples F r).card ≤
      4 ^ r * ((zeroSumPairTuples F r).image
        (abscissaTuple xOf r)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ ?_
  intro y hy
  let s := zeroSumPairTuples F r
  let fib := s.filter (fun q => abscissaTuple xOf r q = y)
  let A : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨i.val, by omega⟩))
  let B : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩))
  have hsub : fib ⊆ A ×ˢ B := by
    intro q hq
    change q ∈ (zeroSumPairTuples F r).filter
      (fun q => abscissaTuple xOf r q = y) at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqs, hqy⟩ := hq
    rw [zeroSumPairTuples, Finset.mem_filter, Finset.mem_product] at hqs
    obtain ⟨⟨hq1, hq2⟩, -⟩ := hqs
    rw [Finset.mem_product]
    constructor
    · rw [Fintype.mem_piFinset] at hq1 ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq1 i, ?_⟩
      have hyi : y ⟨i.val, by omega⟩ = abscissaTuple xOf r q ⟨i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_left i.isLt]
    · rw [Fintype.mem_piFinset] at hq2 ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq2 i, ?_⟩
      have hyi : y ⟨r + i.val, by omega⟩ = abscissaTuple xOf r q ⟨r + i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_right (by omega : ¬ r + i.val < r)]
      simp only [add_tsub_cancel_left]
  have hcard : (A ×ˢ B).card ≤ 4 ^ r := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    have hA : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    have hB : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    calc (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) *
          (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card)
        ≤ (∏ _i : Fin r, (2 : ℕ)) * (∏ _i : Fin r, (2 : ℕ)) :=
          Nat.mul_le_mul hA hB
      _ = 2 ^ r * 2 ^ r := by simp
      _ = 4 ^ r := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * r = r + r by omega, ← pow_add]
  exact le_trans (Finset.card_le_card hsub) hcard


private lemma pairTuples_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (xOf : G → ℤ) {r : ℕ}
    (s : Finset ((Fin r → G) × (Fin r → G)))
    (hmem : ∀ q ∈ s, (∀ i, q.1 i ∈ F) ∧ (∀ i, q.2 i ∈ F))
    (hfib : ∀ a : ℤ, (F.filter (fun P => xOf P = a)).card ≤ 2) :
    s.card ≤ 4 ^ r * (s.image (abscissaTuple xOf r)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ ?_
  intro y hy
  let fib := s.filter (fun q => abscissaTuple xOf r q = y)
  let A : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨i.val, by omega⟩))
  let B : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩))
  have hsub : fib ⊆ A ×ˢ B := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqs, hqy⟩ := hq
    obtain ⟨hq1, hq2⟩ := hmem q hqs
    rw [Finset.mem_product]
    constructor
    · rw [Fintype.mem_piFinset] at ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq1 i, ?_⟩
      have hyi : y ⟨i.val, by omega⟩ = abscissaTuple xOf r q ⟨i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_left i.isLt]
    · rw [Fintype.mem_piFinset] at ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq2 i, ?_⟩
      have hyi : y ⟨r + i.val, by omega⟩ = abscissaTuple xOf r q ⟨r + i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_right (by omega : ¬ r + i.val < r)]
      simp only [add_tsub_cancel_left]
  have hcard : (A ×ˢ B).card ≤ 4 ^ r := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    have hA : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    have hB : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    calc (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) *
          (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card)
        ≤ (∏ _i : Fin r, (2 : ℕ)) * (∏ _i : Fin r, (2 : ℕ)) :=
          Nat.mul_le_mul hA hB
      _ = 2 ^ r * 2 ^ r := by simp
      _ = 4 ^ r := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * r = r + r by omega, ← pow_add]
  exact le_trans (Finset.card_le_card hsub) hcard

private lemma oddMultZeroSumTuples_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (xOf : G → ℤ) {r : ℕ}
    (hfib : ∀ a : ℤ, (F.filter (fun P => xOf P = a)).card ≤ 2) :
    (M1CleanTransfer.oddMultZeroSumTuples F xOf r).card ≤
      4 ^ r * ((M1CleanTransfer.oddMultZeroSumTuples F xOf r).image
        (abscissaTuple xOf r)).card := by
  classical
  refine pairTuples_card_le F xOf (s := M1CleanTransfer.oddMultZeroSumTuples F xOf r) ?_ hfib
  intro q hq
  rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hq
  exact ⟨hq.2.1, hq.2.2.1⟩

/-! ### Point abscissa/ordinate and fiber size -/

noncomputable def pointX {A B : ℤ} {p u X : ℕ} [Fact p.Prime]
    (P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point) : ℤ :=
  if h : P ∈ M4Core.dilatedIntervalPoints A B p u X then
    Classical.choose
      ((M4Core.mem_intervalPoints_iff p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X).mp
        (by simpa only [M4Core.dilatedIntervalPoints] using h))
  else 0

noncomputable def pointY {A B : ℤ} {p u X : ℕ} [Fact p.Prime]
    (P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point) : ZMod p :=
  if h : P ∈ M4Core.dilatedIntervalPoints A B p u X then
    Classical.choose
      (Classical.choose_spec
        ((M4Core.mem_intervalPoints_iff p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X).mp
          (by simpa only [M4Core.dilatedIntervalPoints] using h))).2
  else 0

lemma pointX_mem {A B : ℤ} {p u X : ℕ} [Fact p.Prime]
    {P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point}
    (hP : P ∈ M4Core.dilatedIntervalPoints A B p u X) :
    pointX (A := A) (B := B) (p := p) (u := u) (X := X) P ∈
      Finset.Icc (1 : ℤ) (X : ℤ) := by
  unfold pointX
  rw [dite_eq_left hP]
  exact (Classical.choose_spec
    ((M4Core.mem_intervalPoints_iff p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X).mp
      (by simpa only [M4Core.dilatedIntervalPoints] using hP))).1

lemma pointY_spec {A B : ℤ} {p u X : ℕ} [Fact p.Prime]
    {P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point}
    (hP : P ∈ M4Core.dilatedIntervalPoints A B p u X) :
    ∃ hns : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular
        (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
        (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P),
      P = WeierstrassCurve.Affine.Point.some
        (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
        (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P) hns := by
  unfold pointX pointY
  rw [dite_eq_left hP, dite_eq_left hP]
  exact Classical.choose_spec
    (Classical.choose_spec
      ((M4Core.mem_intervalPoints_iff p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X).mp
        (by simpa only [M4Core.dilatedIntervalPoints] using hP))).2

lemma pointY_sq {A B : ℤ} {p u X : ℕ} [Fact p.Prime]
    {P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point}
    (hP : P ∈ M4Core.dilatedIntervalPoints A B p u X) :
    (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P) ^ 2 =
      (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p) ^ 3 +
        ((A * (u : ℤ) ^ 4 : ℤ) : ZMod p) *
          ((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p) +
        ((B * (u : ℤ) ^ 6 : ℤ) : ZMod p)) := by
  obtain ⟨hns, -⟩ := pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hP
  have hEq : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Equation
      (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
      (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P) := hns.1
  have hEq' : (M1TwoTorsionSemaev.shortWeierstrass
      (((A * (u : ℤ) ^ 4 : ℤ) : ZMod p)) (((B * (u : ℤ) ^ 6 : ℤ) : ZMod p))).Equation
      (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
      (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P) := by
    simpa only [M4Core.shortWeierstrassMod, M3HasseChebyshev.shortWeierstrass,
      M1TwoTorsionSemaev.shortWeierstrass] using hEq
  exact (M1TwoTorsionSemaev.shortWeierstrass_equation _ _ _ _).mp hEq'

private lemma card_sq_eq_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    (Finset.univ.filter (fun y : F => y ^ 2 = c)).card ≤ 2 := by
  classical
  by_cases hne : (Finset.univ.filter (fun y : F => y ^ 2 = c)).Nonempty
  · obtain ⟨a, ha⟩ := hne
    rw [Finset.mem_filter] at ha
    have hsub : (Finset.univ.filter (fun y : F => y ^ 2 = c)) ⊆ {a, -a} := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hyc : y ^ 2 = a ^ 2 := by rw [hy.2, ha.2]
      have hfac : (y - a) * (y + a) = 0 := by
        calc (y - a) * (y + a) = y ^ 2 - a ^ 2 := by ring
          _ = 0 := by rw [hyc, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · have hya : y = a := by
          linear_combination h
        simp [hya]
      · have hya : y = -a := by
          linear_combination h
        simp [hya]
    calc (Finset.univ.filter (fun y : F => y ^ 2 = c)).card
        ≤ ({a, -a} : Finset F).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Nat.zero_le 2

lemma pointX_fiber_card_le_two {A B : ℤ} {p u X : ℕ} [Fact p.Prime] (a : ℤ) :
    ((M4Core.dilatedIntervalPoints A B p u X).filter
      (fun P => pointX (A := A) (B := B) (p := p) (u := u) (X := X) P = a)).card ≤ 2 := by
  classical
  let S := (M4Core.dilatedIntervalPoints A B p u X).filter
    (fun P => pointX (A := A) (B := B) (p := p) (u := u) (X := X) P = a)
  let T : Finset (ZMod p) :=
    Finset.univ.filter (fun y : ZMod p =>
      y ^ 2 = ((a : ZMod p) ^ 3 +
        ((A * (u : ℤ) ^ 4 : ℤ) : ZMod p) * (a : ZMod p) +
        ((B * (u : ℤ) ^ 6 : ℤ) : ZMod p)))
  have hmaps : Set.MapsTo
      (pointY (A := A) (B := B) (p := p) (u := u) (X := X))
      (S : Set (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point)
      (T : Set (ZMod p)) := by
    intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    obtain ⟨hPF, hPx⟩ := hP
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsq := pointY_sq (A := A) (B := B) (p := p) (u := u) (X := X) hPF
    simpa only [hPx] using hsq
  have hinj : (S : Set (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point).InjOn
      (pointY (A := A) (B := B) (p := p) (u := u) (X := X)) := by
    intro P hP Q hQ hy
    rw [Finset.mem_coe, Finset.mem_filter] at hP hQ
    obtain ⟨hPF, hPx⟩ := hP
    obtain ⟨hQF, hQx⟩ := hQ
    obtain ⟨hnsP, hPeq⟩ := pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hPF
    obtain ⟨hnsQ, hQeq⟩ := pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hQF
    rw [hPeq, hQeq, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [hPx, hQx], hy⟩
  have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
  exact le_trans hcard (card_sq_eq_le_two _)

lemma pointX_neg {A B : ℤ} {p u X : ℕ} [Fact p.Prime] (hXp : X < p)
    (P : (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point) :
    pointX (A := A) (B := B) (p := p) (u := u) (X := X) (-P) =
      pointX (A := A) (B := B) (p := p) (u := u) (X := X) P := by
  by_cases hP : P ∈ M4Core.dilatedIntervalPoints A B p u X
  · have hnegP : -P ∈ M4Core.dilatedIntervalPoints A B p u X :=
      M4Core.intervalPoints_sym p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X hP
    obtain ⟨hnsP, hPeq⟩ := pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hP
    obtain ⟨hnsN, hNeq⟩ := pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hnegP
    have hNegEq : -P = WeierstrassCurve.Affine.Point.some
        (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
        ((M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).negY
          (((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
          (pointY (A := A) (B := B) (p := p) (u := u) (X := X) P))
        ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hnsP) :=
      congrArg Neg.neg hPeq
    have hxMod :
        ((pointX (A := A) (B := B) (p := p) (u := u) (X := X) (-P) : ℤ) : ZMod p) =
        ((pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p) := by
      have h := hNeq.symm.trans hNegEq
      exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _ |>.mp h).1
    have hmemP := Finset.mem_Icc.mp (pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) hP)
    have hmemN := Finset.mem_Icc.mp (pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) hnegP)
    have hdiff : ((pointX (A := A) (B := B) (p := p) (u := u) (X := X) (-P) -
        pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p) = 0 := by
      push_cast; rw [hxMod, sub_self]
    have hdvd : (p : ℤ) ∣ (pointX (A := A) (B := B) (p := p) (u := u) (X := X) (-P) -
        pointX (A := A) (B := B) (p := p) (u := u) (X := X) P) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff
    obtain ⟨k, hk⟩ := hdvd
    have hlt : |pointX (A := A) (B := B) (p := p) (u := u) (X := X) (-P) -
        pointX (A := A) (B := B) (p := p) (u := u) (X := X) P| < (p : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have h2 : (p : ℤ) ≤ |(p : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
        exact le_mul_of_one_le_right (Int.natCast_nonneg p) h1
      rw [← hk] at h2
      omega
    rw [hk0, mul_zero] at hk
    omega
  · have hnegP : -P ∉ M4Core.dilatedIntervalPoints A B p u X := by
      intro hmem
      have hback := M4Core.intervalPoints_sym p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X hmem
      rw [neg_neg] at hback
      exact hP hback
    unfold pointX
    rw [dite_eq_right hnegP, dite_eq_right hP]

private lemma additiveEnergy_le_zeroSumPairTuples {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (r : ℕ) (hsym : ∀ P ∈ F, -P ∈ F) :
    M4Core.additiveEnergy F r ≤ (zeroSumPairTuples F r).card := by
  classical
  let fib : G → Finset (Fin r → G) := fun y =>
    (Fintype.piFinset (fun _ : Fin r => F)).filter (fun t => ∑ i, t i = y)
  let mF := Composition.mF F r
  have hEq : M4Core.additiveEnergy F r =
      (mF.sigma (fun y => fib y ×ˢ fib y)).card := by
    rw [M4Core.additiveEnergy, Composition.mF, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.card_product, sq]
    congr 1
  let g : (Σ y : G, (Fin r → G) × (Fin r → G)) → (Fin r → G) × (Fin r → G) :=
    fun z => (z.2.1, fun i => -z.2.2 i)
  have hmem : ∀ z ∈ mF.sigma (fun y => fib y ×ˢ fib y), g z ∈ zeroSumPairTuples F r := by
    intro z hz
    rw [Finset.mem_sigma] at hz
    obtain ⟨hzy, hzfib⟩ := hz
    rw [Finset.mem_product] at hzfib
    obtain ⟨hzt, hzu⟩ := hzfib
    rw [Finset.mem_filter] at hzt hzu
    obtain ⟨hztW, hztsum⟩ := hzt
    obtain ⟨hzuW, hzusum⟩ := hzu
    rw [Fintype.mem_piFinset] at hztW hzuW
    rw [zeroSumPairTuples, Finset.mem_filter, Finset.mem_product]
    constructor
    · constructor
      · rw [Fintype.mem_piFinset]
        exact hztW
      · rw [Fintype.mem_piFinset]
        intro i
        exact hsym _ (hzuW i)
    · rw [Finset.sum_neg_distrib, hztsum, hzusum]
      simp
  have hinj : Set.InjOn g ↑(mF.sigma (fun y => fib y ×ˢ fib y)) := by
    intro z hz w hw hzw
    rw [Finset.mem_coe, Finset.mem_sigma] at hz hw
    obtain ⟨hzy, hzfib⟩ := hz
    obtain ⟨hwy, hwfib⟩ := hw
    rw [Finset.mem_product] at hzfib hwfib
    obtain ⟨hzt, hzu⟩ := hzfib
    obtain ⟨hwt, hwu⟩ := hwfib
    rw [Finset.mem_filter] at hzt hzu hwt hwu
    change (z.2.1, fun i => -z.2.2 i) = (w.2.1, fun i => -w.2.2 i) at hzw
    rw [Prod.mk.injEq] at hzw
    obtain ⟨ht, hu⟩ := hzw
    have hu' : z.2.2 = w.2.2 := by
      funext i
      have := congrFun hu i
      exact neg_inj.mp this
    have hy : z.1 = w.1 := by
      calc z.1 = ∑ i, z.2.1 i := hzt.2.symm
        _ = ∑ i, w.2.1 i := by rw [ht]
        _ = w.1 := hwt.2
    rcases z with ⟨y, t, u⟩
    rcases w with ⟨y', t', u'⟩
    simp only at hy ht hu'
    subst hy
    subst ht
    subst hu'
    rfl
  exact hEq.trans_le (Finset.card_le_card_of_injOn g hmem hinj)

private lemma sn_eval_dvd_of_zeroSum {p : ℕ} [Fact p.Prime] (a b : ℤ) {r : ℕ}
    (x : Fin (2 * r) → ℤ) (y : Fin (2 * r) → ZMod p)
    (hN : 3 ≤ 2 * r)
    (hns : ∀ i, (M4Core.shortWeierstrassMod p a b).Nonsingular ((x i : ZMod p)) (y i))
    (hsum : ∑ i, WeierstrassCurve.Affine.Point.some ((x i : ZMod p)) (y i) (hns i) = 0) :
    (p : ℤ) ∣ (MvPolynomial.eval (M1SemaevEval.pointEval (2 * r) x a b)
      (M1SemaevSn.Sn (2 * r)) : ℤ) := by
  have hSn : MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
      (M1SemaevEval.pointEval (2 * r) (fun i => (x i : ZMod p)) (a : ZMod p) (b : ZMod p))
      (M1SemaevSn.Sn (2 * r)) = 0 :=
    M4Semaev.Sn_eq_zero_of_sum_zero_uncond (2 * r) hN (a : ZMod p) (b : ZMod p)
      (fun i => (x i : ZMod p)) y hns hsum
  have hcast : (((MvPolynomial.eval (M1SemaevEval.pointEval (2 * r) x a b)
      (M1SemaevSn.Sn (2 * r)) : ℤ) : ZMod p)) = 0 := by
    rw [← eval₂_pointEval_intCast]
    exact hSn
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast

private lemma mem_charZeroAbscissaTuples_of_eval_eq_zero {a b : ℤ} {X n : ℕ}
    (hn : 3 ≤ n) (hΔ : 4 * (a : M4Char0.Qbar) ^ 3 + 27 * (b : M4Char0.Qbar) ^ 2 ≠ 0)
    {x : Fin n → ℤ} (hx : ∀ i, x i ∈ Finset.Icc (1 : ℤ) (X : ℤ))
    (hNval : MvPolynomial.eval (M1SemaevEval.pointEval n x a b)
      (M1SemaevSn.Sn n) = 0) :
    x ∈ M4Char0.charZeroAbscissaTuples a b X n := by
  classical
  rw [M4Char0.mem_charZeroAbscissaTuples]
  refine ⟨hx, ?_⟩
  let xK : Fin n → M4Char0.Qbar := fun i => (x i : M4Char0.Qbar)
  have hSnK : MvPolynomial.eval₂ (Int.castRingHom M4Char0.Qbar)
      (M1SemaevEval.pointEval n xK (a : M4Char0.Qbar) (b : M4Char0.Qbar))
      (M1SemaevSn.Sn n) = 0 := by
    rw [eval₂_pointEval_intCast]
    simp [hNval]
  obtain ⟨y, hns, hsum⟩ :=
    M4Semaev.exists_zero_sum_of_Sn_eq_zero (K := M4Char0.Qbar) (by norm_num)
      n hn (a : M4Char0.Qbar) (b : M4Char0.Qbar) hΔ (fun i => (x i : M4Char0.Qbar)) hSnK
  exact ⟨y, hns, hsum⟩

private lemma log_abs_three_mul_le (Δ0 : ℤ) (hΔ0 : Δ0 ≠ 0) (u P : ℕ)
    (hu : 0 < u) (huP : u < P) (hP : 400000 ≤ P)
    (hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16) :
    Real.log |(((3 * Δ0 * (u : ℤ) : ℤ) : ℝ))| ≤ (P : ℝ) / 8 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have huRpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hΔabs : (0 : ℝ) < |(Δ0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ0)
  have hcast : (((3 * Δ0 * (u : ℤ) : ℤ) : ℝ)) = 3 * (Δ0 : ℝ) * (u : ℝ) := by
    push_cast; ring
  rw [hcast, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)),
    Real.log_mul (by positivity) (ne_of_gt huRpos),
    Real.log_mul (by norm_num) (ne_of_gt hΔabs)]
  have hlogu : Real.log (u : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log huRpos (by exact_mod_cast (le_of_lt huP))
  have hlogP : Real.log (P : ℝ) ≤ (P : ℝ) / 16 := by
    have hlog := Real.log_natCast_le_rpow_div P (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have hsq : (P : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (P : ℝ) := by
      rw [Real.rpow_div_two_eq_sqrt _ (le_of_lt hPpos)]; norm_num
    rw [hsq] at hlog
    have hlog2 : Real.log (P : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
      rw [div_eq_mul_inv] at hlog
      nlinarith [hlog]
    have hsqrt_le : 2 * Real.sqrt (P : ℝ) ≤ (P : ℝ) / 16 := by
      have hP1024 : (1024 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1024 ≤ P)
      have hsqr : Real.sqrt (P : ℝ) ^ 2 = (P : ℝ) := Real.sq_sqrt (le_of_lt hPpos)
      nlinarith [Real.sqrt_nonneg (P : ℝ), hsqr, hP1024]
    exact le_trans hlog2 hsqrt_le
  have hconst' : Real.log 3 + Real.log |(Δ0 : ℝ)| ≤ (P : ℝ) / 16 := by
    simpa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hΔabs)] using hconst
  linarith

private noncomputable def goodP (A B : ℤ) (P u : ℕ) : Finset ℕ := by
  classical
  exact (M3Final.dyadicBlock P).filter
    (fun (p : ℕ) => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))

private lemma mem_goodP {A B : ℤ} {P u p : ℕ} :
    p ∈ goodP A B P u ↔
      p ∈ M3Final.dyadicBlock P ∧ M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ) := by
  classical
  rw [goodP, Finset.mem_filter]

private lemma goodP_card_lower (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P u : ℕ) (hP : 400000 ≤ P) (hu : 0 < u) (huP : u < P)
    (hconst : Real.log (3 * |(((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ))|) ≤ (P : ℝ) / 16) :
    (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P u).card := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let N : ℤ := 3 * Δ0 * (u : ℤ)
  let block := M3Final.dyadicBlock P
  let GoodP := goodP A B P u
  let bad := block.filter (fun p => ¬ (M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hNne : N ≠ 0 := by
    have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hu
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΔ) huZ
  have hP2 : 2 ≤ P := by omega
  have hbadsub : bad ⊆ (Finset.Ico P (2 * P)).filter
      (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpblock, hpbad⟩ := hp
    rw [M3Final.mem_dyadicBlock] at hpblock
    obtain ⟨hPle, hp2P, hpprime, hpne2⟩ := hpblock
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hPle, hp2P⟩, hpprime, ?_⟩
    by_cases hpu : (p : ℤ) ∣ (u : ℤ)
    · exact dvd_mul_of_dvd_right hpu _
    · have hnotgood : ¬ M4Core.IsGoodPrime A B p := by
        intro hg
        exact hpbad ⟨hg, hpu⟩
      by_cases h3 : 3 < p
      · have hdiv : (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) := by
          by_contra h
          exact hnotgood ⟨hpprime, h3, h⟩
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨3 * (u : ℤ) * k, ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = (p : ℤ) * (3 * (u : ℤ) * k)
        rw [hk]; ring
      · have hp3 : p = 3 := by
          have hpge2 : 2 ≤ p := hpprime.two_le
          omega
        subst hp3
        refine ⟨(4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ), ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = 3 * ((4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ))
        ring
  have hbadcard : (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤
        (((Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbadsub
      _ ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) :=
          M3Char0Dyadic.primes_dividing_nonzero_int_card_le N hNne P hP2
  have hlogN : Real.log |(N : ℝ)| ≤ (P : ℝ) / 8 := by
    simpa [N, Δ0] using log_abs_three_mul_le Δ0 (by simpa [Δ0] using hΔ) u P hu huP hP
      (by simpa [Δ0] using hconst)
  have hlogPpos : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hbad_le : (bad.card : ℝ) ≤ (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := hbadcard
      _ ≤ ((P : ℝ) / 8) / Real.log (P : ℝ) :=
          div_le_div_of_nonneg_right hlogN (le_of_lt hlogPpos)
      _ = (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have hsum : GoodP.card + bad.card = block.card := by
    simpa [GoodP, bad, goodP] using
      (Finset.card_filter_add_card_filter_not (s := block)
        (p := fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hcastsum : (GoodP.card : ℝ) + (bad.card : ℝ) = (block.card : ℝ) := by
    exact_mod_cast hsum
  have hdyad : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (block.card : ℝ) := by
    simpa [block] using M3Final.dyadicBlock_card_lower P hP
  have hquarter : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) =
      (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) +
        (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
    linarith
  simpa [GoodP] using this

private lemma exists_point_sum_zero_of_zeroSumPair {A B : ℤ} {p u X m : ℕ} [Fact p.Prime]
    {q : (Fin m → (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point) ×
      (Fin m → (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point)}
    (hq : q ∈ zeroSumPairTuples (M4Core.dilatedIntervalPoints A B p u X) m) :
    ∃ (y : Fin (2 * m) → ZMod p)
      (hns : ∀ i, (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular
        (((abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i : ℤ) : ZMod p))
        (y i)),
      (∑ i, WeierstrassCurve.Affine.Point.some
        (((abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i : ℤ) : ZMod p))
        (y i) (hns i)) = 0 := by
  classical
  let F := M4Core.dilatedIntervalPoints A B p u X
  let g : Fin (2 * m) → (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point :=
    fun i => if h : i.val < m then q.1 ⟨i.val, h⟩
      else q.2 ⟨i.val - m, by omega⟩
  have hqmem : q ∈ ((Fintype.piFinset (fun _ : Fin m => F)) ×ˢ
      (Fintype.piFinset (fun _ : Fin m => F))).filter
      (fun q => (∑ i, q.1 i) + (∑ i, q.2 i) = 0) := by
    simpa [zeroSumPairTuples, F] using hq
  rw [Finset.mem_filter, Finset.mem_product] at hqmem
  obtain ⟨⟨hq1, hq2⟩, hqsum⟩ := hqmem
  rw [Fintype.mem_piFinset] at hq1 hq2
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : i.val < m
    · simp only [g, dite_eq_left h]; exact hq1 ⟨i.val, h⟩
    · simp only [g, dite_eq_right h]; exact hq2 ⟨i.val - m, by omega⟩
  let y : Fin (2 * m) → ZMod p := fun i =>
    pointY (A := A) (B := B) (p := p) (u := u) (X := X) (g i)
  have hx : ∀ i, abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i =
      pointX (A := A) (B := B) (p := p) (u := u) (X := X) (g i) := by
    intro i
    by_cases h : i.val < m
    · simp only [abscissaTuple, g, dite_eq_left h]
    · simp only [abscissaTuple, g, dite_eq_right h]
  let hns : ∀ i, (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular
      (((abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i : ℤ) : ZMod p))
      (y i) := fun i => by
    rw [hx i]
    exact (pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) (hg i)).choose
  refine ⟨y, hns, ?_⟩
  have hpt : ∀ i, WeierstrassCurve.Affine.Point.some
      (((abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i : ℤ) : ZMod p))
      (y i) (hns i) = g i := by
    intro i
    have hspec := (pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) (hg i)).choose_spec
    simpa [y, hns, hx i] using hspec.symm
  calc (∑ i, WeierstrassCurve.Affine.Point.some
        (((abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i : ℤ) : ZMod p))
        (y i) (hns i)) = ∑ i, g i := by
        exact Finset.sum_congr rfl (fun i _ => hpt i)
    _ = 0 := by
        rw [sum_fin_two_mul]
        have h1 : (∑ i : Fin m, g ⟨i.val, by omega⟩) = ∑ i, q.1 i := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [g, dite_eq_left i.isLt]
        have h2 : (∑ i : Fin m, g ⟨m + i.val, by omega⟩) = ∑ i, q.2 i := by
          apply Finset.sum_congr rfl
          intro i _
          have hidx : (⟨m + i.val - m, by omega⟩ : Fin m) = i := by
            ext; simp
          simp only [g, dite_eq_right (by omega : ¬ m + i.val < m), hidx]
        rw [h1, h2]
        exact hqsum

private noncomputable def incidenceTuples (A B : ℤ) (p u X m : ℕ) : Finset (Fin (2 * m) → ℤ) := by
  classical
  exact (allAbscissaTuples X (2 * m)).filter (fun x =>
    MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x
      (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)) (M1SemaevSn.Sn (2 * m)) ≠ 0 ∧
    (p : ℤ) ∣ (MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x
      (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)) (M1SemaevSn.Sn (2 * m)) : ℤ))

private lemma dilated_disc_ne_zero {A B : ℤ} {u : ℕ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : 0 < u) :
    4 * ((A * (u : ℤ) ^ 4 : ℤ) : M4Char0.Qbar) ^ 3 +
      27 * ((B * (u : ℤ) ^ 6 : ℤ) : M4Char0.Qbar) ^ 2 ≠ 0 := by
  have huQ : ((u : M4Char0.Qbar) ≠ 0) := by exact_mod_cast ne_of_gt hu
  have hfac : 4 * ((A * (u : ℤ) ^ 4 : ℤ) : M4Char0.Qbar) ^ 3 +
      27 * ((B * (u : ℤ) ^ 6 : ℤ) : M4Char0.Qbar) ^ 2 =
      ((u : M4Char0.Qbar) ^ 12) *
        (4 * (A : M4Char0.Qbar) ^ 3 + 27 * (B : M4Char0.Qbar) ^ 2) := by
    push_cast; ring
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero 12 huQ) (by exact_mod_cast hΔ)


private noncomputable def oddCharZeroTuples (A B : ℤ) (X n : ℕ) : Finset (Fin n → ℤ) :=
  (M4Char0.charZeroAbscissaTuples A B X n).filter
    (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin n => x i = a)).card)

private lemma image_subset_charZero_union_incidence {A B : ℤ} {p u X m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : 0 < u) :
    ((zeroSumPairTuples (M4Core.dilatedIntervalPoints A B p u X) m).image
      (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m)) ⊆
      M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m) ∪
        incidenceTuples A B p u X m := by
  classical
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  let F := M4Core.dilatedIntervalPoints A B p u X
  have hqmem : q ∈ ((Fintype.piFinset (fun _ : Fin m => F)) ×ˢ
      (Fintype.piFinset (fun _ : Fin m => F))).filter
      (fun q => (∑ i, q.1 i) + (∑ i, q.2 i) = 0) := by
    simpa [zeroSumPairTuples, F] using hq
  rw [Finset.mem_filter, Finset.mem_product] at hqmem
  obtain ⟨⟨hq1, hq2⟩, hqsum⟩ := hqmem
  rw [Fintype.mem_piFinset] at hq1 hq2
  have hxmem : ∀ i, abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q i ∈
      Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro i
    by_cases h : i.val < m
    · simp only [abscissaTuple, dite_eq_left h]
      exact pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) (hq1 ⟨i.val, h⟩)
    · simp only [abscissaTuple, dite_eq_right h]
      exact pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) (hq2 ⟨i.val - m, by omega⟩)
  rw [Finset.mem_union]
  by_cases hNval : MvPolynomial.eval (M1SemaevEval.pointEval (2 * m)
      (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q)
      (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)) (M1SemaevSn.Sn (2 * m)) = 0
  · left
    exact mem_charZeroAbscissaTuples_of_eval_eq_zero (by omega)
      (dilated_disc_ne_zero hΔ hu) hxmem hNval
  · right
    rw [incidenceTuples, Finset.mem_filter]
    refine ⟨?_, hNval, ?_⟩
    · rw [allAbscissaTuples, Fintype.mem_piFinset]
      exact hxmem
    · obtain ⟨y, hns, hsum⟩ := exists_point_sum_zero_of_zeroSumPair hq
      exact sn_eval_dvd_of_zeroSum (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
        (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m q)
        y (by omega) hns hsum


private lemma image_odd_subset_charZero_union_incidence {A B : ℤ} {p u X r : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : 0 < u) :
    ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p u X)
        (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).image
      (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r)) ⊆
      oddCharZeroTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * r) ∪
        incidenceTuples A B p u X r := by
  classical
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  let F := M4Core.dilatedIntervalPoints A B p u X
  have hqmem : q ∈ M1CleanTransfer.oddMultZeroSumTuples F
      (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r := by
    simpa [F] using hq
  rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqmem
  obtain ⟨-, hq1, hq2, hqsum, a, haodd⟩ := hqmem
  have hxmem : ∀ i, abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r q i ∈
      Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro i
    by_cases h : i.val < r
    · simp only [abscissaTuple, dite_eq_left h]
      exact pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) (hq1 ⟨i.val, h⟩)
    · simp only [abscissaTuple, dite_eq_right h]
      exact pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) (hq2 ⟨i.val - r, by omega⟩)
  rw [Finset.mem_union]
  by_cases hNval : MvPolynomial.eval (M1SemaevEval.pointEval (2 * r)
      (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r q)
      (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)) (M1SemaevSn.Sn (2 * r)) = 0
  · left
    rw [oddCharZeroTuples, Finset.mem_filter]
    refine ⟨mem_charZeroAbscissaTuples_of_eval_eq_zero (by omega)
      (dilated_disc_ne_zero hΔ hu) hxmem hNval, ⟨a, ?_⟩⟩
    rw [abscissaTuple_filter_card]
    simpa only [M1CleanTransfer.abscissaMultiplicity] using haodd
  · right
    rw [incidenceTuples, Finset.mem_filter]
    refine ⟨?_, hNval, ?_⟩
    · rw [allAbscissaTuples, Fintype.mem_piFinset]
      exact hxmem
    · have hqZ : q ∈ zeroSumPairTuples F r := by
        rw [zeroSumPairTuples, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, ?_⟩, hqsum⟩
        · rw [Fintype.mem_piFinset]
          exact hq1
        · rw [Fintype.mem_piFinset]
          exact hq2
      obtain ⟨y, hns, hsum⟩ := exists_point_sum_zero_of_zeroSumPair hqZ
      exact sn_eval_dvd_of_zeroSum (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
        (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r q)
        y (by omega) hns hsum

private lemma energy_le_charZero_add_incidence {A B : ℤ} {p u X m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : 0 < u) :
    (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p u X) m : ℝ) ≤
      (4 : ℝ) ^ m *
        ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card +
          (incidenceTuples A B p u X m).card) := by
  classical
  let F := M4Core.dilatedIntervalPoints A B p u X
  have hsym : ∀ P ∈ F, -P ∈ F := by
    intro P hP
    simpa only [F, M4Core.dilatedIntervalPoints] using
      (M4Core.intervalPoints_sym p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X hP)
  have hE := additiveEnergy_le_zeroSumPairTuples F m hsym
  have hZ := zeroSumPairTuples_card_le F
    (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) (r := m)
    (pointX_fiber_card_le_two (A := A) (B := B) (p := p) (u := u) (X := X))
  have himg := image_subset_charZero_union_incidence (A := A) (B := B) (p := p)
    (u := u) (X := X) (m := m) hm hΔ hu
  calc (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p u X) m : ℝ)
      ≤ (zeroSumPairTuples F m).card := by exact_mod_cast hE
    _ ≤ (4 : ℝ) ^ m *
        ((zeroSumPairTuples F m).image
          (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m)).card := by
        exact_mod_cast hZ
    _ ≤ (4 : ℝ) ^ m *
        ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card +
          (incidenceTuples A B p u X m).card) := by
        have hcard : ((zeroSumPairTuples F m).image
            (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m)).card ≤
            (M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card +
              (incidenceTuples A B p u X m).card :=
          le_trans (Finset.card_le_card himg) (Finset.card_union_le _ _)
        have hcardR : (((zeroSumPairTuples F m).image
            (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) m)).card : ℝ) ≤
            (M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card +
              (incidenceTuples A B p u X m).card := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_left hcardR (by positivity)


private lemma odd_le_charZero_add_incidence {A B : ℤ} {p u X r : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : 0 < u) :
    (M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p u X)
        (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).card ≤
      (4 : ℝ) ^ r *
        ((oddCharZeroTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * r)).card +
          (incidenceTuples A B p u X r).card) := by
  classical
  let F := M4Core.dilatedIntervalPoints A B p u X
  have hZ := oddMultZeroSumTuples_card_le F
    (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) (r := r)
    (pointX_fiber_card_le_two (A := A) (B := B) (p := p) (u := u) (X := X))
  have himg := image_odd_subset_charZero_union_incidence (A := A) (B := B) (p := p)
    (u := u) (X := X) (r := r) hr hΔ hu
  calc (M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p u X)
        (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).card
      ≤ (4 : ℝ) ^ r *
          ((M1CleanTransfer.oddMultZeroSumTuples F
            (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).image
              (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r)).card := by
        exact_mod_cast hZ
    _ ≤ (4 : ℝ) ^ r *
        ((oddCharZeroTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * r)).card +
          (incidenceTuples A B p u X r).card) := by
        have hcard : ((M1CleanTransfer.oddMultZeroSumTuples F
            (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).image
              (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r)).card ≤
            (oddCharZeroTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * r)).card +
              (incidenceTuples A B p u X r).card :=
          le_trans (Finset.card_le_card himg) (Finset.card_union_le _ _)
        have hcardR : (((M1CleanTransfer.oddMultZeroSumTuples F
            (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r).image
              (abscissaTuple (pointX (A := A) (B := B) (p := p) (u := u) (X := X)) r)).card : ℝ) ≤
            (oddCharZeroTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * r)).card +
              (incidenceTuples A B p u X r).card := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_left hcardR (by positivity)

private lemma incidence_sum_le {A B : ℤ} {P m u X : ℕ} (H0 C_S : ℝ)
    (hC_Spos : 0 < C_S)
    (hm : 2 ≤ m) (hX : 1 ≤ X) (hP2 : 2 ≤ P)
    (ha : |((A * (u : ℤ) ^ 4 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 2)
    (hb : |((B * (u : ℤ) ^ 6 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 3)
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X)) :
    (∑ p ∈ goodP A B P u, ((incidenceTuples A B p u X m).card : ℝ)) ≤
      ((allAbscissaTuples X (2 * m)).card : ℝ) *
        (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
  classical
  let Nval : (Fin (2 * m) → ℤ) → ℤ := fun x =>
    MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x
      (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)) (M1SemaevSn.Sn (2 * m))
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hswapN : (∑ p ∈ goodP A B P u, (incidenceTuples A B p u X m).card) =
      ∑ x ∈ allAbscissaTuples X (2 * m),
        ((goodP A B P u).filter (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x)).card := by
    simp only [incidenceTuples, Nval, Finset.card_filter]
    rw [Finset.sum_comm]
  have hswap : (∑ p ∈ goodP A B P u, ((incidenceTuples A B p u X m).card : ℝ)) =
      ∑ x ∈ allAbscissaTuples X (2 * m),
        (((goodP A B P u).filter (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x)).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hswapN
    simpa only [Nat.cast_sum] using hcast
  rw [hswap]
  have hcnt : ∀ x ∈ allAbscissaTuples X (2 * m),
      ((goodP A B P u).filter (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x)).card ≤
        C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ) := by
    intro x hx
    by_cases hN0 : Nval x = 0
    · simp only [hN0, ne_eq, not_true_eq_false, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero]
      have h2X : (1 : ℝ) < 2 * (X : ℝ) := by
        have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        nlinarith
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      have hlog2X : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos h2X
      exact div_nonneg (by positivity) (le_of_lt hlogP)
    · have hsub : (goodP A B P u).filter
          (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x) ⊆
          (Finset.Ico P (2 * P)).filter (fun (p : ℕ) => Nat.Prime p ∧ (p : ℤ) ∣ Nval x) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpgood, hpN⟩ := hp
        rw [mem_goodP] at hpgood
        obtain ⟨hpblock, hpgoodprime, hpu⟩ := hpgood
        rw [M3Final.mem_dyadicBlock] at hpblock
        obtain ⟨hPle, hp2P, hpprime, hpne2⟩ := hpblock
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hPle, hp2P⟩, hpprime, hpN.2⟩
      have hxabs : ∀ i, |(x i : ℝ)| ≤ (X : ℝ) := by
        intro i
        rw [allAbscissaTuples, Fintype.mem_piFinset] at hx
        have hxi := Finset.mem_Icc.mp (hx i)
        have hxi1 : (0 : ℝ) ≤ (x i : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) hxi.1)
        rw [abs_of_nonneg hxi1]
        exact_mod_cast hxi.2
      calc (((goodP A B P u).filter
            (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x)).card : ℝ)
          ≤ (((Finset.Ico P (2 * P)).filter (fun (p : ℕ) => Nat.Prime p ∧ (p : ℤ) ∣ Nval x)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ Real.log |(Nval x : ℝ)| / Real.log (P : ℝ) :=
            M3Char0Dyadic.primes_dividing_nonzero_int_card_le (Nval x) hN0 P hP2
        _ ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ) := by
            exact div_le_div_of_nonneg_right
              (hC_S m (X : ℝ) (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) x hm (by exact_mod_cast hX) ha hb hxabs hN0)
              (le_of_lt hlogP)
  calc (∑ x ∈ allAbscissaTuples X (2 * m),
        ((goodP A B P u).filter (fun (p : ℕ) => Nval x ≠ 0 ∧ (p : ℤ) ∣ Nval x)).card : ℝ)
      ≤ ∑ x ∈ allAbscissaTuples X (2 * m),
          C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ) :=
        Finset.sum_le_sum hcnt
    _ = ((allAbscissaTuples X (2 * m)).card : ℝ) *
          (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma avg_energy_le {A B : ℤ} {P m u X : ℕ} (H0 C_S D_E : ℝ)
    (hC_Spos : 0 < C_S) (_hD_E : 1 ≤ D_E)
    (hm : 2 ≤ m) (hu : 1 ≤ u) (hX : 1 ≤ X) (_hXP : X < P) (hu2X : u ^ 2 ≤ X)
    (hP : 400000 ≤ P) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (ha : |((A * (u : ℤ) ^ 4 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 2)
    (hb : |((B * (u : ℤ) ^ 6 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 3)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X))
    (hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P u).card) :
    let GoodP := goodP A B P u
    (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
      (4 : ℝ) ^ m *
          (D_E ^ (2 * m) * (X : ℝ) ^ m *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
        (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let GoodP := goodP A B P u
  have hP2 : 2 ≤ P := by omega
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hGoodposNat : 0 < GoodP.card := by
    have hpos : (0 : ℝ) < (GoodP.card : ℝ) := by
      have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by positivity
      exact lt_of_lt_of_le hbase (by simpa [GoodP] using hgoodcardR)
    exact_mod_cast hpos
  have hGoodposR : 0 < (GoodP.card : ℝ) := by exact_mod_cast hGoodposNat
  have hcardAll : ((allAbscissaTuples X (2 * m)).card : ℝ) ≤ (X : ℝ) ^ (2 * m) := by
    have hnat : (allAbscissaTuples X (2 * m)).card ≤ X ^ (2 * m) := by
      rw [allAbscissaTuples, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
        rw [Int.card_Icc]
        omega
      rw [Finset.prod_const, hc, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hlog2Xnonneg : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hIncAttach : (∑ p ∈ GoodP.attach, ((incidenceTuples A B p.1 u X m).card : ℝ)) =
      ∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ) := by
    simpa using Finset.sum_attach (s := GoodP)
      (f := fun p => ((incidenceTuples A B p u X m).card : ℝ))
  have hsumE : (∑ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ))) ≤
      (4 : ℝ) ^ m *
        ((GoodP.card : ℝ) *
          ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
          (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ))) := by
    have hterm : ∀ p ∈ GoodP.attach,
        (letI : Fact p.1.Prime :=
           ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
         (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
          (4 : ℝ) ^ m *
            (((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
              ((incidenceTuples A B p.1 u X m).card : ℝ)) := by
      intro p hp
      letI : Fact p.1.Prime :=
        ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
      exact energy_le_charZero_add_incidence (A := A) (B := B) (p := p.1) (u := u)
        (X := X) (m := m) hm hΔ (by omega : 0 < u)
    calc (∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)))
        ≤ ∑ p ∈ GoodP.attach, (4 : ℝ) ^ m *
            (((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
              ((incidenceTuples A B p.1 u X m).card : ℝ)) := Finset.sum_le_sum hterm
      _ = ∑ p ∈ GoodP.attach,
            ((4 : ℝ) ^ m *
              ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
              (4 : ℝ) ^ m * ((incidenceTuples A B p.1 u X m).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          ring
      _ = (∑ p ∈ GoodP.attach,
            (4 : ℝ) ^ m *
              ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ)) +
          (∑ p ∈ GoodP.attach, (4 : ℝ) ^ m * ((incidenceTuples A B p.1 u X m).card : ℝ)) :=
          Finset.sum_add_distrib
      _ = (4 : ℝ) ^ m *
            ((GoodP.card : ℝ) *
              ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ)) +
          (4 : ℝ) ^ m * (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
          rw [← Finset.mul_sum]
          rw [hIncAttach]
          ring
      _ = (4 : ℝ) ^ m *
          ((GoodP.card : ℝ) *
            ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
            (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ))) := by
          ring
  have hInc : (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)) ≤
      ((allAbscissaTuples X (2 * m)).card : ℝ) *
        (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
    simpa [GoodP] using incidence_sum_le (A := A) (B := B) (P := P) (m := m) (u := u)
      (X := X) H0 C_S hC_Spos hm hX hP2 ha hb hC_S
  have hIncAvg : (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)) /
        (GoodP.card : ℝ) ≤
      8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
        (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    have hlogG : (P : ℝ) / 8 ≤ Real.log (P : ℝ) * (GoodP.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgoodcardR (le_of_lt hlogP)
      field_simp at hmul ⊢
      nlinarith
    have hrecip : 1 / (Real.log (P : ℝ) * (GoodP.card : ℝ)) ≤ 8 / (P : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)) / (GoodP.card : ℝ)
        ≤ (((allAbscissaTuples X (2 * m)).card : ℝ) *
            (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ))) /
              (GoodP.card : ℝ) := by
          exact div_le_div_of_nonneg_right hInc (le_of_lt hGoodposR)
      _ = ((allAbscissaTuples X (2 * m)).card : ℝ) *
            (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ))) *
              (1 / (Real.log (P : ℝ) * (GoodP.card : ℝ))) := by
          field_simp
      _ ≤ ((allAbscissaTuples X (2 * m)).card : ℝ) *
            (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ))) *
              (8 / (P : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hrecip
          positivity
      _ = 8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
            (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          ring
  calc (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ))
      ≤ (1 / (GoodP.card : ℝ)) *
          ((4 : ℝ) ^ m *
            ((GoodP.card : ℝ) *
              ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
              (∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (4 : ℝ) ^ m *
          ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) +
          (4 : ℝ) ^ m *
            ((∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)) / (GoodP.card : ℝ)) := by
        set Cc : ℝ := ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ)
        set Ssum : ℝ := ∑ p ∈ GoodP, ((incidenceTuples A B p u X m).card : ℝ)
        field_simp [ne_of_gt hGoodposR]
    _ ≤ (4 : ℝ) ^ m *
          (D_E ^ (2 * m) * (X : ℝ) ^ m *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          (4 : ℝ) ^ m *
            (8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
              (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hChar0 u m X hu hm hX hu2X) (by positivity)
        · exact mul_le_mul_of_nonneg_left hIncAvg (by positivity)
    _ ≤ (4 : ℝ) ^ m *
          (D_E ^ (2 * m) * (X : ℝ) ^ m *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        have hsecond : (4 : ℝ) ^ m *
            (8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
              (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ))) ≤
            (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          have hnon : 0 ≤ 8 * (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            positivity
          have h : 8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
                (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)) ≤
              8 * (X : ℝ) ^ (2 * m) *
                (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hcardAll hnon
          have h4 : (4 : ℝ) ^ m * (4 : ℝ) ^ m = (16 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          calc (4 : ℝ) ^ m * (8 * ((allAbscissaTuples X (2 * m)).card : ℝ) *
                (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ)))
              ≤ (4 : ℝ) ^ m * (8 * (X : ℝ) ^ (2 * m) *
                (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
                exact mul_le_mul_of_nonneg_left h (by positivity)
            _ = (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
                Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
                rw [← h4]; ring
        exact add_le_add_right hsecond _


private lemma avg_odd_le {A B : ℤ} {P r X : ℕ} (H0 C_S C_E C_E' : ℝ)
    (hC_Spos : 0 < C_S) (_hC_E : 1 ≤ C_E) (_hCE' : 1 ≤ C_E')
    (hr : 2 ≤ r) (hX : 1 ≤ X) (hP : 400000 ≤ P)
    (hH0 : 1 ≤ H0) (hA0 : |(A : ℝ)| ≤ H0) (hB0 : |(B : ℝ)| ≤ H0)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r))
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X))
    (hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P 1).card) :
    let GoodP := goodP A B P 1
    (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
      (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (8 * C_S) * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let GoodP := goodP A B P 1
  let Cnt : ℝ := (oddCharZeroTuples A B X (2 * r)).card
  have hP2 : 2 ≤ P := by omega
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hGoodposNat : 0 < GoodP.card := by
    have hpos : (0 : ℝ) < (GoodP.card : ℝ) := by
      have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by positivity
      exact lt_of_lt_of_le hbase (by simpa [GoodP] using hgoodcardR)
    exact_mod_cast hpos
  have hGoodposR : 0 < (GoodP.card : ℝ) := by exact_mod_cast hGoodposNat
  have hcardAll : ((allAbscissaTuples X (2 * r)).card : ℝ) ≤ (X : ℝ) ^ (2 * r) := by
    have hnat : (allAbscissaTuples X (2 * r)).card ≤ X ^ (2 * r) := by
      rw [allAbscissaTuples, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
        rw [Int.card_Icc]
        omega
      rw [Finset.prod_const, hc, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hlog2Xnonneg : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hIncAttach : (∑ p ∈ GoodP.attach, ((incidenceTuples A B p.1 1 X r).card : ℝ)) =
      ∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ) := by
    simpa using Finset.sum_attach (s := GoodP)
      (f := fun p => ((incidenceTuples A B p 1 X r).card : ℝ))
  have hterm : ∀ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (4 : ℝ) ^ r * (Cnt + ((incidenceTuples A B p.1 1 X r).card : ℝ)) := by
    intro p hp
    letI : Fact p.1.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
    have h := odd_le_charZero_add_incidence (A := A) (B := B) (p := p.1) (u := 1)
      (X := X) (r := r) hr hΔ (by norm_num : 0 < 1)
    simpa [Cnt] using h
  have hsumE : (∑ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))) ≤
      (4 : ℝ) ^ r *
        ((GoodP.card : ℝ) * Cnt +
          (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ))) := by
    calc (∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)))
        ≤ ∑ p ∈ GoodP.attach,
            (4 : ℝ) ^ r * (Cnt + ((incidenceTuples A B p.1 1 X r).card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ∑ p ∈ GoodP.attach,
            ((4 : ℝ) ^ r * Cnt +
              (4 : ℝ) ^ r * ((incidenceTuples A B p.1 1 X r).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          ring
      _ = (∑ p ∈ GoodP.attach, (4 : ℝ) ^ r * Cnt) +
          (∑ p ∈ GoodP.attach, (4 : ℝ) ^ r * ((incidenceTuples A B p.1 1 X r).card : ℝ)) :=
          Finset.sum_add_distrib
      _ = (4 : ℝ) ^ r * ((GoodP.card : ℝ) * Cnt) +
          (4 : ℝ) ^ r * (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
          rw [← Finset.mul_sum]
          rw [hIncAttach]
          ring
      _ = (4 : ℝ) ^ r *
          ((GoodP.card : ℝ) * Cnt +
            (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ))) := by
          ring
  have ha : |((A * (1 : ℤ) ^ 4 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 2 := by
    rw [show ((A * (1 : ℤ) ^ 4 : ℤ) : ℝ) = (A : ℝ) by push_cast; ring]
    have hX2 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith
    calc |(A : ℝ)| ≤ H0 := hA0
      _ = H0 * 1 := by ring
      _ ≤ H0 * (X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hX2 (le_trans zero_le_one hH0)
  have hb : |((B * (1 : ℤ) ^ 6 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 3 := by
    rw [show ((B * (1 : ℤ) ^ 6 : ℤ) : ℝ) = (B : ℝ) by push_cast; ring]
    have hX3 : (1 : ℝ) ≤ (X : ℝ) ^ 3 := by
      have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith
    calc |(B : ℝ)| ≤ H0 := hB0
      _ = H0 * 1 := by ring
      _ ≤ H0 * (X : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hX3 (le_trans zero_le_one hH0)
  have hInc : (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)) ≤
      ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
    simpa [GoodP] using incidence_sum_le (A := A) (B := B) (P := P) (m := r) (u := 1)
      (X := X) H0 C_S hC_Spos hr hX hP2 ha hb hC_S
  have hIncAvg : (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)) /
        (GoodP.card : ℝ) ≤
      8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    have hlogG : (P : ℝ) / 8 ≤ Real.log (P : ℝ) * (GoodP.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgoodcardR (le_of_lt hlogP)
      field_simp at hmul ⊢
      nlinarith
    have hrecip : 1 / (Real.log (P : ℝ) * (GoodP.card : ℝ)) ≤ 8 / (P : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)) / (GoodP.card : ℝ)
        ≤ (((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ))) /
              (GoodP.card : ℝ) := by
          exact div_le_div_of_nonneg_right hInc (le_of_lt hGoodposR)
      _ = ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (1 / (Real.log (P : ℝ) * (GoodP.card : ℝ))) := by
          field_simp
      _ ≤ ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (8 / (P : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hrecip
          positivity
      _ = 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          ring
  calc (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
      ≤ (1 / (GoodP.card : ℝ)) *
          ((4 : ℝ) ^ r *
            ((GoodP.card : ℝ) * Cnt +
              (∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (4 : ℝ) ^ r * Cnt +
          (4 : ℝ) ^ r *
            ((∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)) / (GoodP.card : ℝ)) := by
        set Cc : ℝ := Cnt
        set Ssum : ℝ := ∑ p ∈ GoodP, ((incidenceTuples A B p 1 X r).card : ℝ)
        field_simp [ne_of_gt hGoodposR]
    _ ≤ (4 : ℝ) ^ r *
          (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) +
          (4 : ℝ) ^ r *
            (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
              (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (by simpa [Cnt] using hNonpaired r X hr hX) (by positivity)
        · exact mul_le_mul_of_nonneg_left hIncAvg (by positivity)
    _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (8 * C_S) * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        apply add_le_add
        · calc (4 : ℝ) ^ r *
              (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
              = ((4 : ℝ) ^ r * C_E ^ (2 * r)) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by ring
            _ ≤ C_E' ^ (2 * r) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
                apply mul_le_mul_of_nonneg_right hCEpow
                exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
            _ = (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r) := by ring
        · have hnon : 0 ≤ 8 * (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            positivity
          have h : 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) ≤
              8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hcardAll hnon
          have h4 : (4 : ℝ) ^ r * (4 : ℝ) ^ r = (16 : ℝ) ^ r := by
            rw [← mul_pow]; norm_num
          calc (4 : ℝ) ^ r * (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)))
              ≤ (4 : ℝ) ^ r * (8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
                exact mul_le_mul_of_nonneg_left h (by positivity)
            _ = (8 * C_S) * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
                Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
                rw [← h4]; ring


theorem prop_dyadic_energy_of_charZero (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (D_E : ℝ) (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) :
    ∃ C₀ D_E' : ℝ, 0 < C₀ ∧ 1 ≤ D_E' ∧ ∃ P₀ : ℕ,
      ∀ (P m u X : ℕ), P₀ ≤ P → 2 ≤ m → 1 ≤ u → 1 ≤ X → X < P → u ^ 2 ≤ X →
        let GoodP := (M3Final.dyadicBlock P).filter
          (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))
        0 < GoodP.card ∧
        (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
          C₀ * ((X : ℝ) ^ m * D_E' ^ (2 * m) *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
            (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let H0 : ℝ := max 1 (max |(A : ℝ)| |(B : ℝ)|)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  obtain ⟨C_S, hC_Spos, hC_S⟩ := M4Semaev.log_abs_Sn_eval_le H0 hH0
  let C₀ : ℝ := max 1 (8 * C_S)
  let D_E' : ℝ := max 1 (2 * D_E)
  let P₀ : ℕ := max 400000 (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1)
  refine ⟨C₀, D_E', ?_, ?_, P₀, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · exact le_max_left _ _
  · intro P m u X hP0 hm hu hX hXP hu2X
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))
    have hP : 400000 ≤ P := le_trans (le_max_left _ _) hP0
    have huP : u < P := by
      have hu2 : u ^ 2 ≤ X := hu2X
      have hu_le : u ≤ u ^ 2 := by nlinarith [hu]
      omega
    have hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16 := by
      have hceil : 16 * Real.log (3 * |(Δ0 : ℝ)|) ≤
          (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) :=
        Nat.le_ceil _
      have hP0R : (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1 ≤ P := by
          exact le_trans (le_max_right _ _) hP0
        exact_mod_cast hle
      nlinarith
    have hgoodcard := goodP_card_lower A B hΔ P u hP (by omega) huP
      (by simpa [Δ0] using hconst)
    have hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
      simpa [GoodP, goodP] using hgoodcard
    have hgoodpos : 0 < GoodP.card := by
      have hposR : (0 : ℝ) < (GoodP.card : ℝ) := by
        have hlogP : 0 < Real.log (P : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < P))
        have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) :=
          div_pos (by positivity) hlogP
        exact lt_of_lt_of_le hbase hgoodcardR
      exact_mod_cast hposR
    have ha : |((A * (u : ℤ) ^ 4 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 2 := by
      have hA : |(A : ℝ)| ≤ H0 := le_trans (le_max_left _ _) (le_max_right _ _)
      have hu4 : ((u : ℝ) ^ 4) ≤ (X : ℝ) ^ 2 := by
        have hu2R : ((u : ℝ) ^ 2) ≤ (X : ℝ) := by exact_mod_cast hu2X
        have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 2) hu2R 2
        convert h using 1; ring
      rw [show ((A * (u : ℤ) ^ 4 : ℤ) : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 by push_cast; ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)]
      exact mul_le_mul hA hu4 (by positivity) (le_trans zero_le_one hH0)
    have hb : |((B * (u : ℤ) ^ 6 : ℤ) : ℝ)| ≤ H0 * (X : ℝ) ^ 3 := by
      have hB : |(B : ℝ)| ≤ H0 := le_trans (le_max_right _ _) (le_max_right _ _)
      have hu6 : ((u : ℝ) ^ 6) ≤ (X : ℝ) ^ 3 := by
        have hu2R : ((u : ℝ) ^ 2) ≤ (X : ℝ) := by exact_mod_cast hu2X
        have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 2) hu2R 3
        convert h using 1; ring
      rw [show ((B * (u : ℤ) ^ 6 : ℤ) : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 by push_cast; ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)]
      exact mul_le_mul hB hu6 (by positivity) (le_trans zero_le_one hH0)
    have hAvg := avg_energy_le (A := A) (B := B) (P := P) (m := m) (u := u)
      (X := X) H0 C_S D_E hC_Spos hD_E hm hu hX hXP hu2X hP
      (by simpa [Δ0] using hΔ) ha hb hChar0 hC_S hgoodcardR
    refine ⟨hgoodpos, ?_⟩
    have hAvg' : (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
        (4 : ℝ) ^ m *
          (D_E ^ (2 * m) * (X : ℝ) ^ m *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
      simpa [GoodP, goodP] using hAvg
    have hDE' : (4 : ℝ) ^ m * D_E ^ (2 * m) ≤ D_E' ^ (2 * m) := by
      have hDEle : 2 * D_E ≤ D_E' := le_max_right _ _
      have hpow : (2 * D_E) ^ (2 * m) ≤ D_E' ^ (2 * m) :=
        pow_le_pow_left₀ (by nlinarith [hD_E]) hDEle _
      have h2 : (2 * D_E) ^ (2 * m) = (4 : ℝ) ^ m * D_E ^ (2 * m) := by
        rw [mul_pow]
        have h2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
          rw [pow_mul]
          norm_num
        rw [h2m]
      rw [h2] at hpow
      exact hpow
    have hC₀ : 8 * C_S ≤ C₀ := le_max_right _ _
    have hCE' : 0 ≤ 8 * C_S := by positivity
    calc (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ))
        ≤ (4 : ℝ) ^ m *
          (D_E ^ (2 * m) * (X : ℝ) ^ m *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := hAvg'
      _ = ((4 : ℝ) ^ m * D_E ^ (2 * m)) *
            ((X : ℝ) ^ m *
              (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          (8 * C_S) * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring
      _ ≤ D_E' ^ (2 * m) *
            ((X : ℝ) ^ m *
              (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) +
          C₀ * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hDE'
            (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ m *
              (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
        · have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
          have hT : 0 ≤ (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
              Real.log (2 * (X : ℝ)) / (P : ℝ) := by
            apply div_nonneg
            · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (by positivity)) hlog2X
            · positivity
          exact mul_le_mul_of_nonneg_right hC₀ hT
      _ ≤ C₀ * (D_E' ^ (2 * m) *
            ((X : ℝ) ^ m *
              (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))) +
          C₀ * ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        apply add_le_add_left
        have hC₀1 : 1 ≤ C₀ := le_max_left _ _
        have hdf : 0 ≤ ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by positivity
        have hrpow : 0 ≤ (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)) := by
          apply mul_nonneg
          · positivity
          · exact Real.rpow_nonneg (by positivity) _
        have hB : 0 ≤ D_E' ^ (2 * m) *
            ((X : ℝ) ^ m *
              (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))) := by
          have hXm : 0 ≤ (X : ℝ) ^ m := by positivity
          exact mul_nonneg (by positivity) (mul_nonneg hXm (add_nonneg hdf hrpow))
        calc D_E' ^ (2 * m) *
              ((X : ℝ) ^ m *
                (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                  (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
            = 1 * (D_E' ^ (2 * m) *
              ((X : ℝ) ^ m *
                (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                  (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))) := by ring
          _ ≤ C₀ * (D_E' ^ (2 * m) *
              ((X : ℝ) ^ m *
                (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
                  (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))) := by
              exact mul_le_mul_of_nonneg_right hC₀1 hB
      _ = C₀ * ((X : ℝ) ^ m * D_E' ^ (2 * m) *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
            (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring


theorem prop_dyadic_oddMult_of_nonpaired (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧ ∃ P₀ : ℕ,
      ∀ (P r X : ℕ), P₀ ≤ P → 2 ≤ r → 1 ≤ X → X < P →
        let GoodP := (M3Final.dyadicBlock P).filter
          (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
        0 < GoodP.card ∧
        (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             ((M1CleanTransfer.oddMultZeroSumTuples
                (M4Core.dilatedIntervalPoints A B p.1 1 X)
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
          C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let H0 : ℝ := max 1 (max |(A : ℝ)| |(B : ℝ)|)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  obtain ⟨C_S, hC_Spos, hC_S⟩ := M4Semaev.log_abs_Sn_eval_le H0 hH0
  let C₀ : ℝ := max 1 (8 * C_S)
  let C_E' : ℝ := max 1 (2 * C_E)
  let P₀ : ℕ := max 400000 (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1)
  have hNonpaired' : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
    intro r X hr hX
    simpa [oddCharZeroTuples] using hNonpaired r X hr hX
  refine ⟨C₀, C_E', ?_, ?_, P₀, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · exact le_max_left _ _
  · intro P r X hP0 hr hX hXP
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
    have hP : 400000 ≤ P := le_trans (le_max_left _ _) hP0
    have hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16 := by
      have hceil : 16 * Real.log (3 * |(Δ0 : ℝ)|) ≤
          (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) :=
        Nat.le_ceil _
      have hP0R : (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1 ≤ P := by
          exact le_trans (le_max_right _ _) hP0
        exact_mod_cast hle
      nlinarith
    have hgoodcard := goodP_card_lower A B hΔ P 1 hP (by norm_num) (by omega : 1 < P)
      (by simpa [Δ0] using hconst)
    have hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
      simpa [GoodP, goodP] using hgoodcard
    have hgoodpos : 0 < GoodP.card := by
      have hposR : (0 : ℝ) < (GoodP.card : ℝ) := by
        have hlogP : 0 < Real.log (P : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < P))
        have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) :=
          div_pos (by positivity) hlogP
        exact lt_of_lt_of_le hbase hgoodcardR
      exact_mod_cast hposR
    have hA0 : |(A : ℝ)| ≤ H0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hB0 : |(B : ℝ)| ≤ H0 := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r) := by
      have hCEle : 2 * C_E ≤ C_E' := le_max_right _ _
      have hpow : (2 * C_E) ^ (2 * r) ≤ C_E' ^ (2 * r) :=
        pow_le_pow_left₀ (by nlinarith [hC_E]) hCEle _
      have h2 : (2 * C_E) ^ (2 * r) = (4 : ℝ) ^ r * C_E ^ (2 * r) := by
        rw [mul_pow]
        have h2r : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
          rw [pow_mul]
          norm_num
        rw [h2r]
      rw [h2] at hpow
      exact hpow
    have hAvg := avg_odd_le (A := A) (B := B) (P := P) (r := r) (X := X)
      H0 C_S C_E C_E' hC_Spos hC_E (le_max_left _ _) hr hX hP hH0 hA0 hB0
      (by simpa [Δ0] using hΔ) hNonpaired' hCEpow hC_S hgoodcardR
    refine ⟨hgoodpos, ?_⟩
    have hAvg' : (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples
              (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (8 * C_S) * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
      simpa [GoodP, goodP] using hAvg
    have hC₀ : 8 * C_S ≤ C₀ := le_max_right _ _
    have hC₀1 : 1 ≤ C₀ := le_max_left _ _
    have hT : 0 ≤ (r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
        Real.log (2 * (X : ℝ)) / (P : ℝ) := by
      have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)) hlog2X
      · positivity
    have hfirst_nonneg : 0 ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
        (2 * r : ℝ) ^ (2 * r) := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (by positivity)
    calc (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             ((M1CleanTransfer.oddMultZeroSumTuples
                (M4Core.dilatedIntervalPoints A B p.1 1 X)
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
        ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (8 * C_S) * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := hAvg'
      _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            C₀ * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_right hC₀ hT
      _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)) +
            C₀ * ((r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_left
          calc (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)
              = 1 * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by ring
            _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by
                exact mul_le_mul_of_nonneg_right hC₀1 hfirst_nonneg
      _ = C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring

end EllipticCoverage.M4Energy
