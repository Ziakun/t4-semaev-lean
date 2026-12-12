-- SPDX-License-Identifier: Apache-2.0
module

public import T4.WeightedFibres
public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy

@[expose] public section

/-! ## WeightedSplitting -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Basic tuple, casting, and characteristic-zero lemmas adapted from
-- sulmone/ai-research, a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9,
-- EllipticCoverage/M4Energy/ConcreteDyadicEnergy.lean.

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace T4.Weighted

open EllipticCoverage EllipticCoverage.M4Energy Finset
open scoped BigOperators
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

def allAbscissaTuples (X : ℕ) (n : ℕ) : Finset (Fin n → ℤ) :=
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

noncomputable def oddCharZeroTuples (A B : ℤ) (X n : ℕ) : Finset (Fin n → ℤ) :=
  (M4Char0.charZeroAbscissaTuples A B X n).filter
    (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin n => x i = a)).card)

/-- Concatenation keeps the order within and between the two halves. -/
private def joinPair {G : Type*} {r : ℕ} (q : (Fin r → G) × (Fin r → G)) :
    Fin (2 * r) → G := fun i =>
  if h : i.val < r then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - r, by omega⟩

private lemma joinPair_injective {G : Type*} {r : ℕ} :
    Function.Injective (joinPair (G := G) (r := r)) := by
  intro q t h
  apply Prod.ext
  · funext i
    simpa [joinPair] using congrFun h ⟨i.val, by omega⟩
  · funext i
    simpa [joinPair] using congrFun h ⟨r + i.val, by omega⟩

private lemma joinPair_sum {G : Type*} [AddCommGroup G] {r : ℕ}
    (q : (Fin r → G) × (Fin r → G)) :
    (∑ i, joinPair q i) = (∑ i, q.1 i) + (∑ i, q.2 i) := by
  rw [sum_fin_two_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [joinPair]

/-- The integer value is computed *before* reducing the abscissas. -/
noncomputable def snValue (A B : ℤ) {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)

/-- The zero convention for factorization is compatible with the explicit
split below. An integer zero contributes only to the characteristic-zero term. -/
noncomputable def weight (A B : ℤ) (p X r : ℕ) : ℕ :=
  ∑ x ∈ allAbscissaTuples X (2 * r), (snValue A B x).natAbs.factorization p

/-- Split the *point tuples* before counting. The factor 4^r only applies
to the integer-zero part. For every other fibre the map to zeroLifts
is injective, so the valuation pays for the full fibre. -/
theorem odd_le_charZero_add_weight {A B : ℤ} {p X r : ℕ} [Fact p.Prime]
    (hV2 : V2 A B) (hp : M4Core.IsGoodPrime A B p)
    (hr : 2 ≤ r) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p 1 X)
        (pointX (A := A) (B := B) (p := p) (u := 1) (X := X)) r).card ≤
      4 ^ r * (oddCharZeroTuples A B X (2 * r)).card + 2 * weight A B p X r := by
  classical
  let a := A * ((1 : ℕ) : ℤ) ^ 4
  let b := B * ((1 : ℕ) : ℤ) ^ 6
  let F := M4Core.dilatedIntervalPoints A B p 1 X
  let f := pointX (A := A) (B := B) (p := p) (u := 1) (X := X)
  let xs := abscissaTuple f r
  let s := M1CleanTransfer.oddMultZeroSumTuples F f r
  let z := s.filter fun q => snValue A B (xs q) = 0
  let t := s.filter fun q => snValue A B (xs q) ≠ 0
  have hsplit : z.card + t.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s)
      (p := fun q => snValue A B (xs q) = 0)
  have hg : ∀ q ∈ s, ∀ i, joinPair q i ∈ F := by
    intro q hq i
    rw [show s = M1CleanTransfer.oddMultZeroSumTuples F f r from rfl,
      M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hq
    obtain ⟨-, hq1, hq2, -⟩ := hq
    by_cases h : i.val < r
    · simp only [joinPair, dite_eq_left h]
      exact hq1 _
    · simp only [joinPair, dite_eq_right h]
      exact hq2 _
  have hxs : ∀ q i, xs q i = f (joinPair q i) := by
    intro q i
    by_cases h : i.val < r <;> simp [xs, abscissaTuple, joinPair, h]
  have hmem : ∀ q ∈ s, ∀ i, xs q i ∈ Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro q hq i
    rw [hxs]
    exact pointX_mem (A := A) (B := B) (p := p) (u := 1) (X := X) (hg q hq i)
  have hz : z.card ≤ 4 ^ r * (oddCharZeroTuples A B X (2 * r)).card := by
    have hsub : z.image xs ⊆ oddCharZeroTuples A B X (2 * r) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqs, hN⟩ := Finset.mem_filter.mp hq
      rw [oddCharZeroTuples, Finset.mem_filter]
      refine ⟨mem_charZeroAbscissaTuples_of_eval_eq_zero (by omega)
        (by exact_mod_cast hΔ) (hmem q hqs) hN, ?_⟩
      change q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r at hqs
      rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
      obtain ⟨-, -, -, -, c, hc⟩ := hqs
      refine ⟨c, ?_⟩
      dsimp only [xs]
      rw [abscissaTuple_filter_card]
      exact hc
    refine le_trans (pairTuples_card_le F f z ?_
      (pointX_fiber_card_le_two (A := A) (B := B) (p := p) (u := 1) (X := X)))
        (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
    intro q hq
    have hqs : q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r := (Finset.mem_filter.mp hq).1
    rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
    exact ⟨hqs.2.1, hqs.2.2.1⟩
  have ht : t.card ≤ 2 * weight A B p X r := by
    have hmaps : (t : Set _).MapsTo xs (allAbscissaTuples X (2 * r)) := by
      intro q hq
      exact Fintype.mem_piFinset.mpr (hmem q (Finset.mem_filter.mp hq).1)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, weight, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro x _
    by_cases hn : snValue A B x = 0
    · have hempty : t.filter (fun q => xs q = x) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hqt, hqx⟩ := Finset.mem_filter.mp hq
        exact (Finset.mem_filter.mp hqt).2 (hqx ▸ hn)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    have hinj : (t.filter (fun q => xs q = x)).card ≤ (zeroLifts a b p x).card := by
      refine Finset.card_le_card_of_injOn joinPair ?_ joinPair_injective.injOn
      intro q hq
      obtain ⟨hqt, hqx⟩ := Finset.mem_filter.mp hq
      have hqs : q ∈ s := (Finset.mem_filter.mp hqt).1
      have hgf := hg q hqs
      change q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r at hqs
      rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinPair_sum q |>.trans hqs.2.2.2.1, ?_⟩
      intro i
      rw [← hqx, hxs]
      exact ⟨_, pointY_spec (A := A) (B := B) (p := p) (u := 1) (X := X) (hgf i)⟩
    have hV' : V2 a b := by simpa [a, b] using hV2
    have hp' : M4Core.IsGoodPrime a b p := by simpa [a, b] using hp
    have hn' : snValue a b x ≠ 0 := by simpa [a, b] using hn
    have hv := hV' p hp' (2 * r) (by omega) x hn'
    have heq : snValue a b x = snValue A B x := by simp [a, b]
    change (zeroLifts a b p x).card ≤ 2 * padicValNat p (snValue a b x).natAbs at hv
    rw [heq] at hv
    rw [Nat.factorization_def _ hp.1]
    exact le_trans hinj hv
  change s.card ≤ _
  rw [← hsplit]
  exact Nat.add_le_add hz ht

end T4.Weighted
end
