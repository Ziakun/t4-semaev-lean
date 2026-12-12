-- SPDX-License-Identifier: Apache-2.0
module

public import T4.LiftChoice
public import T4.WeightedFibres

@[expose] public section

/-! ## SignFibres -/
section
/-!
Counting signs above zero-sum tuples. The leading coordinate of the full tuple is
determined by all other coordinates. It contributes no stabilizer factor, even
when its two possible values coincide. No finiteness assumption on the group.
-/

set_option autoImplicit false

namespace T4.Signs

open Finset
open scoped Classical
noncomputable section

variable {ι E : Type*} [AddCommGroup E]

def signed (Q : ι → E) (σ : ι → Bool) (i : ι) : E := if σ i then Q i else -Q i

def opposite (σ : ι → Bool) (i : ι) : Bool := !(σ i)

theorem opposite_opposite (σ : ι → Bool) : opposite (opposite σ) = σ := by
  funext i
  simp [opposite]

theorem signed_opposite (Q : ι → E) (σ : ι → Bool) (i : ι) :
    signed Q (opposite σ) i = -signed Q σ i := by
  cases h : σ i <;> simp [signed, opposite, h]

variable [Fintype ι]

theorem sum_opposite (Q : ι → E) (σ : ι → Bool) :
    (∑ i, signed Q (opposite σ) i) = -(∑ i, signed Q σ i) := by
  simp only [signed_opposite, Finset.sum_neg_distrib]

/-- Number of positions fixed by negation, excluding the completion coordinate. -/
def z (Q : ι → E) : ℕ := (univ.filter fun i => Q i = -Q i).card

/-- All actual tuples admitting a zero-sum completion by a point above the last abscissa. -/
def tuples (Q : ι → E) (L : E) : Finset (ι → E) :=
  (Fintype.piFinset fun i => ({Q i, -Q i} : Finset E)).filter fun P =>
    (∑ i, P i) = L ∨ (∑ i, P i) = -L

theorem mem_tuples {Q : ι → E} {L : E} {P : ι → E} :
    P ∈ tuples Q L ↔
      (∀ i, P i = Q i ∨ P i = -Q i) ∧ ((∑ i, P i) = L ∨ (∑ i, P i) = -L) := by
  simp only [tuples, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton]

/-- Sign labels before quotienting by the simultaneous change of every sign. -/
def labels (Q : ι → E) (L : E) : Finset (ι → Bool) :=
  univ.filter fun σ => (∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L

theorem mem_labels {Q : ι → E} {L : E} {σ : ι → Bool} :
    σ ∈ labels Q L ↔ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  simp only [labels, mem_filter, mem_univ, true_and]

def reps (Q : ι → E) (L : E) (j : ι) : Finset (ι → Bool) :=
  (labels Q L).filter fun σ => σ j = true

theorem mem_reps {Q : ι → E} {L : E} {j : ι} {σ : ι → Bool} :
    σ ∈ reps Q L j ↔
      σ j = true ∧ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  rw [reps, mem_filter, mem_labels, and_comm]

theorem opposite_mem {Q : ι → E} {L : E} {σ : ι → Bool} (h : σ ∈ labels Q L) :
    opposite σ ∈ labels Q L := by
  rw [mem_labels, sum_opposite]
  rcases mem_labels.mp h with h' | h'
  · exact Or.inr (congrArg Neg.neg h')
  · exact Or.inl (by rw [h', neg_neg])

theorem two_mul_card_reps (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = (labels Q L).card := by
  have h : (reps Q L j).card = ((labels Q L).filter fun σ => ¬σ j = true).card := by
    refine card_bij' (fun σ _ => opposite σ) (fun σ _ => opposite σ) ?_ ?_
      (fun σ _ => opposite_opposite σ) (fun σ _ => opposite_opposite σ)
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
  rw [two_mul]
  exact (congrArg ((reps Q L j).card + ·) h).trans
    (card_filter_add_card_filter_not (s := labels Q L) (fun σ => σ j = true))

private theorem local_card (q p : E) (hp : p = q ∨ p = -q) :
    (univ.filter fun b : Bool => (if b then q else -q) = p).card =
      if q = -q then 2 else 1 := by
  by_cases h : q = -q
  · have hh : p = q := hp.elim id (fun he => he.trans h.symm)
    rw [ite_eq_left h, hh]
    simp [h.symm]
  · rw [ite_eq_right h]
    rcases hp with hp | hp
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = q) = {true} := by
        ext b
        cases b <;> simp [Ne.symm h]
      rw [hs, card_singleton]
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = -q) = {false} := by
        ext b
        cases b <;> simp [h]
      rw [hs, card_singleton]

/-- The label fibre has two independent choices precisely at self-opposite coordinates. -/
theorem label_fibre_card {Q : ι → E} {L : E} {P : ι → E} (hP : P ∈ tuples Q L) :
    ((labels Q L).filter fun σ => signed Q σ = P).card = 2 ^ z Q := by
  let C : ι → Finset Bool := fun i => univ.filter fun b =>
    (if b then Q i else -Q i) = P i
  have hf : ((labels Q L).filter fun σ => signed Q σ = P) = Fintype.piFinset C := by
    ext σ
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h i
      exact mem_filter.mpr ⟨mem_univ _, congrFun h.2 i⟩
    · intro h
      have he : signed Q σ = P := funext fun i => (mem_filter.mp (h i)).2
      refine ⟨mem_labels.mpr ?_, he⟩
      rw [he]
      exact (mem_tuples.mp hP).2
  rw [hf, Fintype.card_piFinset]
  calc
    _ = ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) :=
      Finset.prod_congr rfl fun i _ => local_card _ _ ((mem_tuples.mp hP).1 i)
    _ = 2 ^ z Q := by
      rw [← Finset.prod_filter, Finset.prod_const]
      rfl

theorem sign_count (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = 2 ^ z Q * (tuples Q L).card := by
  have h : Set.MapsTo (signed Q) ↑(labels Q L) ↑(tuples Q L) := by
    intro σ hσ
    refine mem_tuples.mpr ⟨?_, mem_labels.mp hσ⟩
    intro i
    cases hsi : σ i <;> simp [signed, hsi]
  rw [two_mul_card_reps, card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _P ∈ tuples Q L, 2 ^ z Q :=
      Finset.sum_congr rfl fun _ hP => label_fibre_card hP
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

variable {n : ℕ}

def complete (P : Fin n → E) : Fin (n+1) → E := Fin.cons (-(∑ i, P i)) P

theorem complete_injective : Function.Injective (complete (n := n) (E := E)) := by
  intro P P' h
  funext i
  simpa only [complete, Fin.cons_succ] using congrFun h i.succ

def fullTuples (Q : Fin n → E) (L : E) : Finset (Fin (n+1) → E) :=
  (tuples Q L).image complete

theorem mem_fullTuples {Q : Fin n → E} {L : E} {P : Fin (n+1) → E} :
    P ∈ fullTuples Q L ↔
      ((P 0 = L ∨ P 0 = -L) ∧ (∀ i : Fin n, P i.succ = Q i ∨ P i.succ = -Q i)) ∧
        (∑ i, P i) = 0 := by
  rw [fullTuples, mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨ht, hs⟩ := mem_tuples.mp hT
    simp only [complete, Fin.cons_zero, Fin.cons_succ, Fin.sum_cons, neg_add_cancel]
    refine ⟨⟨?_, ht⟩, trivial⟩
    rcases hs with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  · rintro ⟨⟨hl, ht⟩, hs⟩
    rw [Fin.sum_univ_succ] at hs
    have he : P 0 = -(∑ i : Fin n, P i.succ) := eq_neg_of_add_eq_zero_left hs
    have he' : (∑ i : Fin n, P i.succ) = -P 0 := by rw [he, neg_neg]
    refine ⟨fun i => P i.succ, mem_tuples.mpr ⟨ht, ?_⟩, ?_⟩
    · rw [he']
      rcases hl with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl (by rw [h, neg_neg])
    · funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [complete, Fin.cons_zero] using he.symm
      · simp only [complete, Fin.cons_succ]

theorem sign_count_full (Q : Fin n → E) (L : E) (j : Fin n) :
    2 * (reps Q L j).card = 2 ^ z Q * (fullTuples Q L).card := by
  rw [fullTuples, card_image_of_injective _ complete_injective, sign_count]

end
end T4.Signs
end

/-! ## ConcreteSigns -/
section
/-! The concrete affine fibres at a prime are exactly the tuples counted by signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Signs

open EllipticCoverage T4.Weighted T4.Separation

theorem xOpt_eq_some_iff {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ ∃ y, ∃ h : W.Nonsingular x y, P = .some x y h := by
  constructor
  · intro h
    cases P with
    | zero => cases h
    | some u v huv =>
      have he : u = x := Option.some.inj h
      subst x
      exact ⟨v, huv, rfl⟩
  · rintro ⟨y, h, rfl⟩
    rfl

variable {A B : ℤ} {p n : ℕ} [Fact p.Prime]

theorem mem_zeroLifts_iff {x : Fin n → ℤ}
    {P : Fin n → (M4Core.shortWeierstrassMod p A B).Point} :
    P ∈ zeroLifts A B p x ↔
      (∑ i, P i) = 0 ∧ ∀ i, xOpt (P i) = some (x i : ZMod p) := by
  simp only [zeroLifts, Finset.mem_filter, Finset.mem_univ, true_and, xOpt_eq_some_iff]

variable {x : Fin (n+1) → ℤ}
    {Q : Fin (n+1) → (M4Core.shortWeierstrassMod p A B).Point}

theorem zeroLifts_eq_fullTuples (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) :
    zeroLifts A B p x = fullTuples (fun i : Fin n => Q i.succ) (Q 0) := by
  ext P
  rw [mem_zeroLifts_iff, mem_fullTuples, and_comm, and_congr_left_iff]
  intro _
  have he (i : Fin (n+1)) :
      xOpt (P i) = some (x i : ZMod p) ↔ P i = Q i ∨ P i = -Q i := by
    rw [← hQ i, xOpt_eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [he]

theorem sign_count_zeroLifts (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (j : Fin n) :
    2 * (reps (fun i : Fin n => Q i.succ) (Q 0) j).card =
      2 ^ z (fun i : Fin n => Q i.succ) * (zeroLifts A B p x).card := by
  rw [zeroLifts_eq_fullTuples hQ, sign_count_full]

end T4.Signs
end
