-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: local-brain (GLM-5.3-Flash), job ec-cov-m3-composition-brain

Composition stage 1, part A: the purely combinatorial sumset estimates that the
paper's Theorem 1.1 (`thm:main`) and Theorem 1.2 (`t:factorial`) compositions
need and that the upstream M3 capstone blocks do not supply.

* `cs_coverage` : the Cauchy-Schwarz coverage inequality
  `|F|^(2m) ≤ |mF| · E_m(F)`, where `E_m(F) = ∑_y N(y)^2` is the second moment
  of the ordered-word representation counts;
* `energy_pos` : the second moment is positive for nonempty `F`;
* `card_mF_le_choose` : the multiset (stars-and-bars) upper bound
  `|mF| ≤ choose(|F| + m - 1, m)`;
* `card_mF_ge_choose_sub_collisions` : the uniqueness bound
  `|mF| ≥ choose(|F|+m-1, m) - #(collision pairs of distinct multisets)`;
* `coverage_lower_bound_finite` : the explicit-constant finite composition
  (size estimate + energy estimate + Hasse-type group bound ⇒ coverage lower
  bound at the paper's exponent), the finite form of the last step of the
  proof of `thm:main` in `sec:proofs` of `elliptic_interval_sums.tex`.
-/
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

@[expose] public section

set_option linter.unusedSectionVars false

namespace EllipticCoverage.Composition

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-! ### General fibre counting -/

/-- **General fibre-counting lemma.** For any map `f` out of a finite set `s`,
`|image f| ≥ |s| - #(collision pairs)`, where collision pairs are ordered pairs
of distinct elements of `s` with equal `f`-value. -/
theorem sumset_card_ge_of_collision_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    s.card - ((s ×ˢ s).filter (fun w => w.1 ≠ w.2 ∧ f w.1 = f w.2)).card
      ≤ (s.image f).card := by
  classical
  set uniq : Finset α := s.filter (fun a => ∀ a' ∈ s, f a' = f a → a' = a) with huniq
  set nonuniq : Finset α := s.filter (fun a => ∃ a' ∈ s, a' ≠ a ∧ f a' = f a) with hnonuniq
  have hpart : s ⊆ uniq ∪ nonuniq := by
    intro a ha
    by_cases h : ∀ a' ∈ s, f a' = f a → a' = a
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨ha, h⟩))
    · push Not at h
      obtain ⟨a', ha', hval, hne⟩ := h
      exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨ha, ⟨a', ha', hne, hval⟩⟩))
  have hdisj : Disjoint uniq nonuniq := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    have haN : a ∈ nonuniq := hab ▸ hb
    obtain ⟨a', ha', hne, hval⟩ := (Finset.mem_filter.1 haN).2
    exact absurd ((Finset.mem_filter.1 ha).2 a' ha' hval) hne
  have hcard : s.card = uniq.card + nonuniq.card := by
    have h1 : uniq ∪ nonuniq ⊆ s := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
    rw [le_antisymm hpart h1, Finset.card_union_of_disjoint hdisj]
  have hinjU : Set.InjOn f (uniq : Set α) := by
    intro a ha b hb hfa
    have ha' : a ∈ uniq := by simpa [huniq] using ha
    have hb' : b ∈ uniq := by simpa [huniq] using hb
    exact (Finset.mem_filter.1 hb').2 a (Finset.mem_filter.1 ha').1 hfa
  have hle : uniq.card ≤ (s.image f).card := by
    calc uniq.card = (uniq.image f).card := (Finset.card_image_of_injOn hinjU).symm
      _ ≤ (s.image f).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hnonuniq_le : nonuniq.card ≤
      ((s ×ˢ s).filter (fun w => w.1 ≠ w.2 ∧ f w.1 = f w.2)).card := by
    classical
    have htot : ∀ a : α, ∃ w : α, a ∈ nonuniq → (w ∈ s ∧ w ≠ a ∧ f w = f a) := by
      intro a
      by_cases h : a ∈ nonuniq
      · obtain ⟨a', ha', hne, hval⟩ := (Finset.mem_filter.1 h).2
        exact ⟨a', fun _ => ⟨ha', hne, hval⟩⟩
      · exact ⟨a, fun hN => absurd hN h⟩
    set W : α → α := fun a => Classical.choose (htot a) with hW
    have hWspec : ∀ a ∈ nonuniq, W a ∈ s ∧ W a ≠ a ∧ f (W a) = f a := by
      intro a ha
      exact Classical.choose_spec (htot a) ha
    have hinjG : Function.Injective (fun a : α => (a, W a)) := fun a b h =>
      congrArg Prod.fst h
    have himg : nonuniq.image (fun a : α => (a, W a)) ⊆
        (s ×ˢ s).filter (fun w => w.1 ≠ w.2 ∧ f w.1 = f w.2) :=
      Finset.image_subset_iff.2 (by
        intro a ha
        have hspec := hWspec a ha
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(Finset.mem_filter.1 ha).1, hspec.1⟩,
          Ne.symm hspec.2.1, (hspec.2.2).symm⟩)
    calc nonuniq.card = (nonuniq.image (fun a : α => (a, W a))).card :=
          (Finset.card_image_of_injective nonuniq hinjG).symm
      _ ≤ ((s ×ˢ s).filter (fun w => w.1 ≠ w.2 ∧ f w.1 = f w.2)).card :=
          Finset.card_le_card himg
  calc s.card - ((s ×ˢ s).filter (fun w => w.1 ≠ w.2 ∧ f w.1 = f w.2)).card
      ≤ uniq.card := by
        rw [hcard]; omega
    _ ≤ (s.image f).card := hle

/-! ### Sumset definitions -/

/-- The set of ordered `m`-words with entries in `F`. -/
def words (F : Finset G) (m : ℕ) : Finset (Fin m → G) := Fintype.piFinset (fun _ => F)

/-- The `m`-fold sumset of `F`. -/
def mF (F : Finset G) (m : ℕ) : Finset G := (words F m).image (fun t => ∑ i, t i)

/-- The number of ordered `m`-words from `F` summing to `y`. -/
def fiberCard (F : Finset G) (m : ℕ) (y : G) : ℕ :=
  (words F m).filter (fun t => ∑ i, t i = y) |>.card

/-- Multisets of cardinality `m` with entries in `F`, encoded as `ℕ`-valued
finsupps with support in `F` and total `m`; their multiset sums cover `mF`. -/
def multisetSums (F : Finset G) (m : ℕ) : Finset G :=
  ((F.finsuppAntidiag m).image
    (fun f : G →₀ ℕ => Multiset.sum (Finsupp.toMultiset f)))

/-- Ordered pairs of *distinct* size-`m` multisets from `F` with the same sum. -/
def collisionPairs (F : Finset G) (m : ℕ) : Finset ((G →₀ ℕ) × (G →₀ ℕ)) :=
  ((F.finsuppAntidiag m) ×ˢ (F.finsuppAntidiag m)).filter
    (fun w => w.1 ≠ w.2 ∧
      Multiset.sum (Finsupp.toMultiset w.1) = Multiset.sum (Finsupp.toMultiset w.2))

lemma card_words (F : Finset G) (m : ℕ) : (words F m).card = F.card ^ m := by
  rw [words, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma sum_fiberCard (F : Finset G) (m : ℕ) :
    ∑ y ∈ mF F m, (fiberCard F m y : ℕ) = (words F m).card := by
  show (∑ y ∈ (words F m).image (fun t => ∑ i, t i),
    (((words F m).filter (fun t => ∑ i, t i = y)).card : ℕ)) = (words F m).card
  exact (Finset.card_eq_sum_card_image (fun t => ∑ i, t i) (words F m)).symm

/-- **Cauchy-Schwarz coverage inequality:** `|F|^(2m) ≤ |mF| · E_m(F)`, where
`E_m(F) = ∑_y N(y)^2` is the second moment of the representation counts. -/
theorem cs_coverage (F : Finset G) (m : ℕ) :
    ((F.card ^ m : ℕ) : ℝ) ^ 2 ≤
      ((mF F m).card : ℝ) * ∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2) := by
  have hsum : (∑ y ∈ mF F m, (fiberCard F m y : ℝ)) = ((F.card ^ m : ℕ) : ℝ) := by
    rw [← Nat.cast_sum (R := ℝ), sum_fiberCard, card_words]
  have h := sq_sum_le_card_mul_sum_sq (s := mF F m)
    (f := fun y => ((fiberCard F m y : ℕ) : ℝ))
  calc ((F.card ^ m : ℕ) : ℝ) ^ 2
      = (∑ y ∈ mF F m, ((fiberCard F m y : ℕ) : ℝ)) ^ 2 := by rw [hsum]
    _ ≤ ((mF F m).card : ℝ) * ∑ y ∈ mF F m, (((fiberCard F m y : ℕ) : ℝ) ^ 2) := h

/-- The second moment is positive for nonempty `F`. -/
lemma energy_pos (F : Finset G) (m : ℕ) (hF : 0 < F.card) :
    0 < ∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2) := by
  classical
  have hne : F ≠ ∅ := by
    intro hcon
    rw [hcon] at hF
    simp at hF
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hmem : ((m : ℕ) • a) ∈ mF F m := by
    refine Finset.mem_image.2 ⟨(fun _ => a), Fintype.mem_piFinset.2 (fun i => ha), ?_⟩
    simp [Finset.sum_const]
  have hfib : (1 : ℝ) ≤ ((fiberCard F m ((m : ℕ) • a) : ℕ) : ℝ) := by
    have h1 : (1:ℕ) ≤ fiberCard F m ((m : ℕ) • a) := by
      show 1 ≤ ((words F m).filter (fun t => ∑ i, t i = ((m : ℕ) • a))).card
      have ht : (fun _ => a) ∈ (words F m).filter
          (fun t => ∑ i, t i = ((m : ℕ) • a)) := by
        refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun i => ha), ?_⟩
        simp [Finset.sum_const]
      have h2 := Finset.card_le_card (Finset.singleton_subset_iff.2 ht)
      rwa [Finset.card_singleton] at h2
    exact_mod_cast h1
  have hnonneg : ∀ y ∈ mF F m, (0:ℝ) ≤ ((fiberCard F m y : ℝ) ^ 2) := fun y _ => by positivity
  calc (0:ℝ) < (1:ℝ) := by norm_num
    _ ≤ ((fiberCard F m ((m : ℕ) • a) : ℝ) ^ 2) := by
        have := hfib
        nlinarith
    _ ≤ ∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2) :=
        Finset.single_le_sum hnonneg hmem

lemma mF_subset_multisetSums (F : Finset G) (m : ℕ) : mF F m ⊆ multisetSums F m := by
  intro y hy
  rw [mF, Finset.mem_image] at hy
  obtain ⟨t, ht, hsum⟩ := hy
  rw [multisetSums, Finset.mem_image]
  set s : Multiset G := (List.ofFn t : Multiset G) with hs
  have hcard : s.card = m := by simp [hs, List.length_ofFn]
  have hsup : (Multiset.toFinsupp s).support ⊆ F := by
    intro a ha
    rw [Multiset.toFinsupp_support] at ha
    have ham : a ∈ s := Multiset.mem_toFinset.1 ha
    rw [hs, Multiset.mem_coe] at ham
    simp only [List.mem_ofFn] at ham
    obtain ⟨i, rfl⟩ := ham
    exact (Fintype.mem_piFinset.1 ht) i
  have hsub2 : s.toFinset ⊆ F := by
    intro a ha
    exact hsup (by rw [Multiset.toFinsupp_support]; exact ha)
  have hmem : Multiset.toFinsupp s ∈ F.finsuppAntidiag m := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, hsup⟩
    have h1 : ∑ a ∈ s.toFinset, s.count a = ∑ a ∈ F, Multiset.toFinsupp s a := by
      refine Finset.sum_subset hsub2 ?_
      intro a ha haf
      exact Multiset.count_eq_zero.2 (fun hc => haf (Multiset.mem_toFinset.2 hc))
    rw [← h1, Multiset.toFinset_sum_count_eq]
    exact hcard
  refine ⟨Multiset.toFinsupp s, hmem, ?_⟩
  rw [Multiset.toFinsupp_toMultiset]
  have h2 : Multiset.sum s = ∑ i, t i := by simp [hs, List.sum_ofFn]
  rw [h2]
  exact hsum

lemma list_sum_get {G : Type*} [AddCommMonoid G] (L : List G) (n : ℕ) (hL : L.length = n) :
    (∑ i : Fin n, L[↑i]'(by rw [hL]; exact i.isLt)) = L.sum := by
  subst hL
  induction L with
  | nil => simp
  | cons a L ih =>
    show (∑ i : Fin (L.length + 1), (a :: L)[↑i]'(by
      rw [show (a :: L).length = L.length + 1 from rfl]; exact i.isLt)) = (a :: L).sum
    rw [Fin.sum_univ_succ]
    simp

lemma multisetSums_subset_mF (F : Finset G) (m : ℕ) : multisetSums F m ⊆ mF F m := by
  intro y hy
  rw [multisetSums, Finset.mem_image] at hy
  obtain ⟨f, hf, hsum⟩ := hy
  have hfm : ∑ a ∈ F, f a = m := (Finset.mem_finsuppAntidiag.1 hf).1
  have hsup : f.support ⊆ F := (Finset.mem_finsuppAntidiag.1 hf).2
  have hucard : (Finsupp.toMultiset f).card = m := by
    rw [Finsupp.card_toMultiset]
    have h2 : Finsupp.sum f (fun _ => id) = ∑ a ∈ f.support, f a := by
      rw [Finsupp.sum]; rfl
    rw [h2, ← hfm, Finset.sum_subset hsup
      (fun a _ haf => Finsupp.notMem_support_iff.1 haf)]
  have huprop : ∀ a ∈ Finsupp.toMultiset f, a ∈ F := by
    intro a ha
    rw [Finsupp.mem_toMultiset] at ha
    exact hsup ha
  show y ∈ (words F m).image (fun t => ∑ i, t i)
  have hlen : ((Finsupp.toMultiset f).toList).length = m := by
    rw [Multiset.length_toList]; exact hucard
  have hilt : ∀ i : Fin m, i < ((Finsupp.toMultiset f).toList).length := by
    intro i; rw [hlen]; exact i.isLt
  refine Finset.mem_image.2
    ⟨fun i => ((Finsupp.toMultiset f).toList)[↑i]'(hilt i), ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 ?_
    intro i
    exact huprop _ (Multiset.mem_toList.1 (List.getElem_mem (hilt i)))
  · have h2 : (∑ i : Fin m, ((Finsupp.toMultiset f).toList)[↑i]'(hilt i))
        = ((Finsupp.toMultiset f).toList).sum :=
      list_sum_get ((Finsupp.toMultiset f).toList) m hlen
    rw [h2, Multiset.sum_toList]
    exact hsum

/-- **Multiset (stars-and-bars) upper bound:** `|mF| ≤ choose(|F| + m - 1, m)`. -/
theorem card_mF_le_choose (F : Finset G) (m : ℕ) :
    (mF F m).card ≤ Nat.choose (F.card + m - 1) m := by
  calc (mF F m).card ≤ (multisetSums F m).card :=
        Finset.card_le_card (mF_subset_multisetSums F m)
    _ ≤ (F.finsuppAntidiag m).card := Finset.card_image_le
    _ = Nat.choose (F.card + m - 1) m := Finset.card_finsuppAntidiag_nat_eq_choose m

/-- **Uniqueness bound:** `|mF| ≥ choose(|F|+m-1, m) - #(collision pairs)`, where
collision pairs are ordered pairs of distinct multisets with equal multiset sum. -/
theorem card_mF_ge_choose_sub_collisions (F : Finset G) (m : ℕ) :
    Nat.choose (F.card + m - 1) m - (collisionPairs F m).card ≤ (mF F m).card := by
  have hgen := sumset_card_ge_of_collision_pairs (F.finsuppAntidiag m)
    (fun f : G →₀ ℕ => Multiset.sum (Finsupp.toMultiset f))
  have h1 : (F.finsuppAntidiag m).card - (collisionPairs F m).card
      ≤ (multisetSums F m).card := hgen
  rw [Finset.card_finsuppAntidiag_nat_eq_choose] at h1
  calc Nat.choose (F.card + m - 1) m - (collisionPairs F m).card
      ≤ (multisetSums F m).card := h1
    _ ≤ (mF F m).card := Finset.card_le_card (multisetSums_subset_mF F m)

/-! ### Explicit-constant coverage composition (finite form of `thm:main`) -/

/-- **Explicit-constant finite composition of the coverage step.** Given the
size estimate `|F| ≥ X(1-η)` (`X_p^m ≥ p(1-κ)`), the second-moment energy
estimate `E_m(F) ≤ C₀ · 16^m · (log p)^b`, the Hasse-type upper bound
`Gcard ≤ 2p` on the group order, and the exponent transfer `16^m ≤ (log p)^B2`,
the coverage fraction obeys
`|mF|/Gcard ≥ p·(1-κ)^2·(1-η)^(2m) / (2·C₀·(log p)^(b+B2))`
with all constants explicit. This is the finite form of the final Cauchy-Schwarz
plus Hasse step in the proof of Theorem 1.1 (`thm:main`). -/
theorem coverage_lower_bound_finite (F : Finset G) (m : ℕ)
    (X η κ C₀ p b B2 Gcard : ℝ)
    (_hX : 0 < X) (_hη : η ≤ 1) (_hκ : κ ≤ 1) (hC₀ : 0 < C₀) (_hb : 0 ≤ b) (_hB2 : 0 ≤ B2)
    (hF : 0 < F.card)
    (hlogp : 1 ≤ Real.log (p:ℝ))
    (hsize : X * (1 - η) ≤ (F.card : ℝ))
    (henergy : (∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2))
      ≤ C₀ * (16:ℝ) ^ m * (Real.log (p:ℝ)) ^ b)
    (hpow : (p:ℝ) * (1 - κ) ≤ X ^ m)
    (hG : Gcard ≤ 2 * (p:ℝ)) (hGpos : 0 < Gcard)
    (hsixteen : (16:ℝ) ^ m ≤ (Real.log (p:ℝ)) ^ B2) :
    ((mF F m).card : ℝ) / Gcard ≥
      (p:ℝ) * (1 - κ) ^ 2 * (1 - η) ^ (2 * m) / (2 * C₀ * (Real.log (p:ℝ)) ^ (b + B2)) := by
  have hLpos : 0 < Real.log (p:ℝ) := lt_of_lt_of_le zero_lt_one hlogp
  have hp : 0 < (p:ℝ) := by linarith
  have hηm : (0:ℝ) ≤ (1 - η) ^ (m:ℕ) := pow_nonneg (by linarith) _
  set E : ℝ := ∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2) with hEdef
  have hEpos : 0 < E := energy_pos F m hF
  have hcs := cs_coverage F m
  have h2 : ((F.card ^ m : ℕ) : ℝ) = ((F.card : ℝ) ^ (m:ℕ)) := Nat.cast_pow _ _
  have h3 : ((p:ℝ) * (1 - κ) * ((1 - η) ^ (m:ℕ))) ≤ ((F.card : ℝ) ^ (m:ℕ)) := by
    calc ((p:ℝ) * (1 - κ) * ((1 - η) ^ (m:ℕ)))
        ≤ (X * (1 - η)) ^ (m:ℕ) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hpow hηm
      _ ≤ ((F.card : ℝ) ^ (m:ℕ)) := pow_le_pow_left₀ (by positivity) hsize _
  have h3' : ((p:ℝ) * (1 - κ) * ((1 - η) ^ (m:ℕ))) ≤ ((F.card ^ m : ℕ) : ℝ) := by
    rw [h2]; exact h3
  set x : ℝ := ((p:ℝ) * (1 - κ) * ((1 - η) ^ (m:ℕ))) ^ 2 with hx
  have hxpos : 0 ≤ x := by positivity
  have hxsq : x ≤ ((F.card ^ m : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3' 2
  have hxle : x ≤ ((mF F m).card : ℝ) * E := le_trans hxsq hcs
  have hxexp : x = (p:ℝ) ^ 2 * (1 - κ) ^ 2 * (1 - η) ^ (2 * m) := by
    rw [hx, mul_pow, mul_pow, ← pow_mul, mul_comm m 2]
  set Dsmall : ℝ := C₀ * (16:ℝ) ^ m * (Real.log (p:ℝ)) ^ b with hDs
  set Dbig : ℝ := C₀ * (Real.log (p:ℝ)) ^ (b + B2) with hDb
  have hDsmall : Dsmall ≤ Dbig := by
    have hLb : (0:ℝ) ≤ (Real.log (p:ℝ)) ^ b := by positivity
    calc Dsmall
        ≤ C₀ * ((Real.log (p:ℝ)) ^ B2) * ((Real.log (p:ℝ)) ^ b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsixteen hC₀.le) hLb
      _ = C₀ * ((Real.log (p:ℝ)) ^ B2 * (Real.log (p:ℝ)) ^ b) := by ring
      _ = C₀ * (Real.log (p:ℝ)) ^ (b + B2) := by
          rw [← Real.rpow_add hLpos, add_comm B2 b]
  have h2p : 0 < 2 * (p:ℝ) := by linarith
  have hA : ((mF F m).card : ℝ) / Gcard ≥ x / (2 * (p:ℝ) * E) := by
    rw [ge_iff_le, div_le_div_iff₀ (mul_pos h2p hEpos) hGpos]
    calc x * Gcard ≤ ((mF F m).card * E) * Gcard :=
          mul_le_mul_of_nonneg_right hxle hGpos.le
      _ ≤ ((mF F m).card * E) * (2 * (p:ℝ)) :=
          mul_le_mul_of_nonneg_left hG (mul_nonneg ((mF F m).card.cast_nonneg) hEpos.le)
      _ = ((mF F m).card) * (2 * (p:ℝ) * E) := by ring
  have hB : x / (2 * (p:ℝ) * E) ≥ x / (2 * (p:ℝ) * Dsmall) := by
    rw [ge_iff_le, div_le_div_iff₀ (mul_pos h2p (by positivity)) (mul_pos h2p hEpos)]
    calc x * (2 * (p:ℝ) * E) = (2 * (p:ℝ)) * (x * E) := by ring
      _ ≤ (2 * (p:ℝ)) * (x * Dsmall) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy hxpos) h2p.le
      _ = x * (2 * (p:ℝ) * Dsmall) := by ring
  have hC : x / (2 * (p:ℝ) * Dsmall) ≥ x / (2 * (p:ℝ) * Dbig) := by
    rw [ge_iff_le, div_le_div_iff₀ (mul_pos h2p (by positivity)) (mul_pos h2p (by positivity))]
    calc x * (2 * (p:ℝ) * Dsmall) = (2 * (p:ℝ)) * (x * Dsmall) := by ring
      _ ≤ (2 * (p:ℝ)) * (x * Dbig) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDsmall hxpos) h2p.le
      _ = x * (2 * (p:ℝ) * Dbig) := by ring
  have hD : x / (2 * (p:ℝ) * Dbig)
      = (p:ℝ) * (1 - κ) ^ 2 * (1 - η) ^ (2 * m) / (2 * C₀ * (Real.log (p:ℝ)) ^ (b + B2)) := by
    rw [hxexp, hDb]
    field_simp
  exact le_trans hD.symm.le (le_trans hC.le (le_trans hB.le hA.le))

end EllipticCoverage.Composition
