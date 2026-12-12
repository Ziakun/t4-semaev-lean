-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M1FactorialWords.CleanWords

@[expose] public section

/-!
# Clean-word transfer bounds

This file closes the combinatorial gaps §2, §3, §7 and §8 of the
`M1FactorialWords` development: the composed `(r!)²` distinct-abscissa
injection, the same-abscissa collision bound, the non-clean `r²` bound, and
the resulting uniqueness/sumset lower bounds.
-/

namespace EllipticCoverage.M1CleanTransfer

set_option linter.unusedSectionVars false

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {α : Type*} [DecidableEq α]

/-! ## Auxiliary counting definitions -/

/-- The multiplicity of an abscissa `a` in an ordered signed pair. -/
def abscissaMultiplicity {r : ℕ} (p : (Fin r → G) × (Fin r → G))
    (xCoord : G → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => xCoord (p.1 i) = a)).card +
    (Finset.univ.filter (fun i : Fin r => xCoord (p.2 i) = a)).card

/-- Ordered `2r`-tuples in `F` with zero total and some odd abscissa
multiplicity. -/
noncomputable def oddMultZeroSumTuples (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset ((Fin r → G) × (Fin r → G)) := by
  classical
  exact (Finset.univ : Finset ((Fin r → G) × (Fin r → G))).filter
    (fun p => (∀ i, p.1 i ∈ F) ∧ (∀ i, p.2 i ∈ F) ∧
      (∑ i, p.1 i) + (∑ i, p.2 i) = 0 ∧
      ∃ a : α, Odd (abscissaMultiplicity p xCoord a))

/-! ## Enumeration facts -/

lemma enumTuple_injective {W : Finset G} {r : ℕ} {f : Fin r → G}
    (hf : f ∈ M1FactorialWords.enumTuple W r) : Function.Injective f := by
  classical
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hf
  intro i j hij
  exact e.injective (Subtype.ext hij)

lemma enumTuple_image {W : Finset G} {r : ℕ} {f : Fin r → G}
    (hf : f ∈ M1FactorialWords.enumTuple W r) : Finset.univ.image f = W := by
  classical
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hf
  ext P
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hP
    exact ⟨e.symm ⟨P, hP⟩, by simp⟩

lemma card_filter_enumTuple {xCoord : G → α} {W : Finset G} {r : ℕ} {f : Fin r → G}
    (hf : f ∈ M1FactorialWords.enumTuple W r) (a : α) :
    (Finset.univ.filter (fun i : Fin r => xCoord (f i) = a)).card =
      M1FactorialWords.multiplicityAt W xCoord a := by
  classical
  have hinj : Function.Injective f := enumTuple_injective hf
  have himage : Finset.univ.image f = W := enumTuple_image hf
  rw [M1FactorialWords.multiplicityAt, ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext P
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, hi⟩
    rw [← himage]
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  · intro hP
    obtain ⟨hPmem, hPa⟩ := hP
    rw [← himage] at hPmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hPmem
    exact ⟨i, by simpa using hPa, rfl⟩

/-! ## Item 1: the composed `(r!)²` injection -/

lemma signedPairs_recover {W₁ W₂ : Finset G} {r : ℕ} {f g : Fin r → G}
    (hf : (f, g) ∈ M1FactorialWords.signedPairs W₁ W₂ r) :
    W₁ = Finset.univ.image f ∧
      W₂ = (Finset.univ.image g).image Neg.neg := by
  classical
  obtain ⟨hf₁, hg⟩ := Finset.mem_product.1 hf
  obtain ⟨g₀, hg₀, hgeq⟩ := Finset.mem_image.1 hg
  constructor
  · exact (enumTuple_image hf₁).symm
  · have hg_eq : g = fun i => -g₀ i := hgeq.symm
    calc
      W₂ = Finset.univ.image g₀ := (enumTuple_image hg₀).symm
      _ = (Finset.univ.image g).image Neg.neg := by
        rw [hg_eq, Finset.image_image]
        congr 1
        funext i
        simp

lemma abscissaMultiplicity_signedPair {xCoord : G → α} {W₁ W₂ : Finset G} {r : ℕ}
    {f g : Fin r → G} (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hf : (f, g) ∈ M1FactorialWords.signedPairs W₁ W₂ r) (a : α) :
    abscissaMultiplicity (f, g) xCoord a =
      M1FactorialWords.multiplicityAt W₁ xCoord a +
        M1FactorialWords.multiplicityAt W₂ xCoord a := by
  classical
  unfold abscissaMultiplicity
  obtain ⟨hf₁, hg⟩ := Finset.mem_product.1 hf
  obtain ⟨g₀, hg₀, hgeq⟩ := Finset.mem_image.1 hg
  have hgeq' : g = fun i => -g₀ i := by
    funext i
    exact congrFun hgeq.symm i
  rw [card_filter_enumTuple hf₁ a]
  congr 1
  calc
    (Finset.univ.filter (fun i : Fin r => xCoord (g i) = a)).card
        = (Finset.univ.filter (fun i : Fin r => xCoord (g₀ i) = a)).card := by
          rw [hgeq']
          simp [hx_neg]
    _ = M1FactorialWords.multiplicityAt W₂ xCoord a := card_filter_enumTuple hg₀ a

lemma mem_collisionPairs_iff {F : Finset G} {xCoord : G → α} {r : ℕ}
    {p : Finset G × Finset G} :
    p ∈ M1FactorialWords.collisionPairs F xCoord r ↔
      p.1 ∈ M1FactorialWords.cleanWords F xCoord r ∧
        p.2 ∈ M1FactorialWords.cleanWords F xCoord r ∧
        p.1 ≠ p.2 ∧ M1FactorialWords.wordSum p.1 = M1FactorialWords.wordSum p.2 := by
  simp [M1FactorialWords.collisionPairs, and_assoc]

lemma card_left_of_mem_distinctAbscissaPairs {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hp : p ∈ M1FactorialWords.distinctAbscissaPairs F xCoord r) :
    p.1.card = r := by
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  exact (M1FactorialWords.mem_cleanWords.1 (mem_collisionPairs_iff.1 hcol).1).2.1

lemma card_right_of_mem_distinctAbscissaPairs {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hp : p ∈ M1FactorialWords.distinctAbscissaPairs F xCoord r) :
    p.2.card = r := by
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  exact (M1FactorialWords.mem_cleanWords.1 (mem_collisionPairs_iff.1 hcol).2.1).2.1

lemma signedPairs_mem_oddMultZeroSumTuples {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hF_sym : ∀ P ∈ F, -P ∈ F)
    (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hp : p ∈ M1FactorialWords.distinctAbscissaPairs F xCoord r)
    {f g : Fin r → G} (hfg : (f, g) ∈ M1FactorialWords.signedPairs p.1 p.2 r) :
    (f, g) ∈ oddMultZeroSumTuples F xCoord r := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, hclean₂, -, hsum⟩ := mem_collisionPairs_iff.1 hcol
  have hneimg : p.1.image xCoord ≠ p.2.image xCoord := (Finset.mem_filter.1 hp).2
  obtain ⟨hp₁sub, _hp₁card, hp₁inj⟩ := M1FactorialWords.mem_cleanWords.1 hclean₁
  obtain ⟨hp₂sub, _hp₂card, hp₂inj⟩ := M1FactorialWords.mem_cleanWords.1 hclean₂
  obtain ⟨hf₁, hg⟩ := Finset.mem_product.1 hfg
  obtain ⟨g₀, hg₀, hgeq⟩ := Finset.mem_image.1 hg
  have hfimage : Finset.univ.image f = p.1 := enumTuple_image hf₁
  have hg₀image : Finset.univ.image g₀ = p.2 := enumTuple_image hg₀
  have hfF : ∀ i, f i ∈ F := by
    intro i
    have : f i ∈ Finset.univ.image f := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    rw [hfimage] at this
    exact hp₁sub this
  have hgF : ∀ i, g i ∈ F := by
    intro i
    have hgi : g i = -g₀ i := congrFun hgeq.symm i
    rw [hgi]
    have hg₀i : g₀ i ∈ p.2 := by
      rw [← hg₀image]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    exact hF_sym (g₀ i) (hp₂sub hg₀i)
  have hsum0 : (∑ i, f i) + (∑ i, g i) = 0 :=
    M1FactorialWords.signedPairs_sum_zero hsum hfg
  obtain ⟨a, haodd⟩ :=
    M1FactorialWords.distinctAbscissaCollision_odd_multiplicity hp₁inj hp₂inj hneimg
  have hmult := abscissaMultiplicity_signedPair (W₁ := p.1) (W₂ := p.2) hx_neg hfg a
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hfF, hgF, hsum0, ⟨a, ?_⟩⟩
  rwa [hmult]

lemma signedBlocks_pairwiseDisjoint (F : Finset G) (xCoord : G → α) (r : ℕ) :
    ((M1FactorialWords.distinctAbscissaPairs F xCoord r : Finset (Finset G × Finset G)) :
        Set (Finset G × Finset G)).PairwiseDisjoint
      (fun p => M1FactorialWords.signedPairs p.1 p.2 r) := by
  classical
  intro p hp q hq hpq
  rw [Function.onFun]
  apply Finset.disjoint_left.mpr
  intro t ht1 ht2
  apply hpq
  obtain ⟨hp1, hp2⟩ := signedPairs_recover ht1
  obtain ⟨hq1, hq2⟩ := signedPairs_recover ht2
  exact Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)

/-- **Item 1.** The disjoint `(r!)²` signed-pair blocks inject into the
zero-sum tuples with an odd abscissa multiplicity. -/
theorem distinctAbscissaPairs_mul_factorial_sq_le_oddMult
    (F : Finset G) (xCoord : G → α) (r : ℕ)
    (hF_sym : ∀ P ∈ F, -P ∈ F)
    (hx_neg : ∀ P : G, xCoord (-P) = xCoord P) :
    (M1FactorialWords.distinctAbscissaPairs F xCoord r).card *
        (Nat.factorial r * Nat.factorial r) ≤
      (oddMultZeroSumTuples F xCoord r).card := by
  classical
  let s := M1FactorialWords.distinctAbscissaPairs F xCoord r
  let t : Finset G × Finset G → Finset ((Fin r → G) × (Fin r → G)) :=
    fun p => M1FactorialWords.signedPairs p.1 p.2 r
  have hdisj : (s : Set (Finset G × Finset G)).PairwiseDisjoint t :=
    signedBlocks_pairwiseDisjoint F xCoord r
  have hcard : (s.biUnion t).card = s.card * (Nat.factorial r * Nat.factorial r) := by
    rw [Finset.card_biUnion hdisj]
    calc
      (∑ p ∈ s, (t p).card) = ∑ p ∈ s, Nat.factorial r * Nat.factorial r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        exact M1FactorialWords.signedPairs_card
          (card_left_of_mem_distinctAbscissaPairs hp)
          (card_right_of_mem_distinctAbscissaPairs hp)
      _ = s.card * (Nat.factorial r * Nat.factorial r) := by
        simp [Finset.sum_const]
  have hsub : s.biUnion t ⊆ oddMultZeroSumTuples F xCoord r := by
    intro e he
    obtain ⟨p, hp, hpe⟩ := Finset.mem_biUnion.1 he
    exact signedPairs_mem_oddMultZeroSumTuples hF_sym hx_neg hp hpe
  calc
    s.card * (Nat.factorial r * Nat.factorial r) = (s.biUnion t).card := hcard.symm
    _ ≤ (oddMultZeroSumTuples F xCoord r).card := Finset.card_le_card hsub


/-! ## Same-abscissa fibers -/

/-- A canonical partner of `P` in the same abscissa fiber of `F`.  When no
other point exists this is just `P`; on elliptic curves it is `-P` away from
two-torsion, and gives a uniform way to handle the pathological two-torsion
case. -/
noncomputable def otherPoint (F : Finset G) (xCoord : G → α) (P : G) : G :=
  if h : ∃ Q ∈ F, Q ≠ P ∧ xCoord Q = xCoord P then Classical.choose h else P

lemma otherPoint_mem {F : Finset G} {xCoord : G → α} {P : G} (hP : P ∈ F) :
    otherPoint F xCoord P ∈ F := by
  classical
  by_cases h : ∃ Q ∈ F, Q ≠ P ∧ xCoord Q = xCoord P
  · rw [otherPoint, dite_eq_left h]
    exact (Classical.choose_spec h).1
  · rw [otherPoint, dite_eq_right h]
    exact hP

lemma otherPoint_xCoord {F : Finset G} {xCoord : G → α} {P : G} (_hP : P ∈ F) :
    xCoord (otherPoint F xCoord P) = xCoord P := by
  classical
  by_cases h : ∃ Q ∈ F, Q ≠ P ∧ xCoord Q = xCoord P
  · rw [otherPoint, dite_eq_left h]
    exact (Classical.choose_spec h).2.2
  · rw [otherPoint, dite_eq_right h]

lemma otherPoint_ne {F : Finset G} {xCoord : G → α} {P : G}
    (h : ∃ Q ∈ F, Q ≠ P ∧ xCoord Q = xCoord P) :
    otherPoint F xCoord P ≠ P := by
  classical
  rw [otherPoint, dite_eq_left h]
  exact (Classical.choose_spec h).2.1

/-- Every point of `F` with the same abscissa as `P` is either `P` or the
canonical other point. -/
lemma eq_or_eq_otherPoint {F : Finset G} {xCoord : G → α} {P Q : G}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hP : P ∈ F) (hQ : Q ∈ F) (hx : xCoord Q = xCoord P) :
    Q = P ∨ Q = otherPoint F xCoord P := by
  classical
  by_cases hQP : Q = P
  · exact Or.inl hQP
  · right
    let R := otherPoint F xCoord P
    have hRmem : R ∈ F := otherPoint_mem hP
    have hRx : xCoord R = xCoord P := otherPoint_xCoord hP
    have hRP : R ≠ P := by
      apply otherPoint_ne
      exact ⟨Q, hQ, hQP, hx⟩
    by_contra hQR
    have hsub : ({P, Q, R} : Finset G) ⊆
        F.filter (fun X => xCoord X = xCoord P) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hP, rfl⟩
      · exact Finset.mem_filter.2 ⟨hQ, hx⟩
      · exact Finset.mem_filter.2 ⟨hRmem, hRx⟩
    have hcard3 : ({P, Q, R} : Finset G).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨P, Q, R, Ne.symm hQP, Ne.symm hRP, hQR, rfl⟩
    have hle : (F.filter (fun X => xCoord X = xCoord P)).card ≤ 2 :=
      hx_fiber (xCoord P)
    have hge : 3 ≤ (F.filter (fun X => xCoord X = xCoord P)).card := by
      rw [← hcard3]
      exact Finset.card_le_card hsub
    omega

lemma otherPoint_eq_neg_of_ne_neg {F : Finset G} {xCoord : G → α} {P : G}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hP : P ∈ F) (hne : P ≠ -P) :
    otherPoint F xCoord P = -P := by
  classical
  have hnegmem : -P ∈ F := hF_sym P hP
  have hnegx : xCoord (-P) = xCoord P := hx_neg P
  have hneq : -P ≠ P := fun h => hne h.symm
  have h := eq_or_eq_otherPoint hx_fiber hP hnegmem hnegx
  rcases h with h | h
  · exact (hneq h).elim
  · exact h.symm

/-! ## The sign-data map for item 2 -/

/-- A canonical point of `W₁` which is not in `W₂`. -/
noncomputable def specialPoint (p : Finset G × Finset G) : G :=
  if h : ∃ P ∈ p.1, P ∉ p.2 then Classical.choose h else 0

lemma specialPoint_mem {p : Finset G × Finset G} (h : ∃ P ∈ p.1, P ∉ p.2) :
    specialPoint p ∈ p.1 := by
  classical
  rw [specialPoint, dite_eq_left h]
  exact (Classical.choose_spec h).1

lemma specialPoint_not_mem {p : Finset G × Finset G} (h : ∃ P ∈ p.1, P ∉ p.2) :
    specialPoint p ∉ p.2 := by
  classical
  rw [specialPoint, dite_eq_left h]
  exact (Classical.choose_spec h).2

lemma exists_mem_not_mem_of_ne_of_card_eq {s t : Finset G}
    (hne : s ≠ t) (hcard : s.card = t.card) : ∃ P ∈ s, P ∉ t := by
  classical
  by_contra h
  push Not at h
  exact hne (Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm))

lemma specialPoint_exists_of_mem_sameAbscissaPairs {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    ∃ P ∈ p.1, P ∉ p.2 := by
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, hclean₂, hne, _⟩ := mem_collisionPairs_iff.1 hcol
  have hc₁ : p.1.card = r := (M1FactorialWords.mem_cleanWords.1 hclean₁).2.1
  have hc₂ : p.2.card = r := (M1FactorialWords.mem_cleanWords.1 hclean₂).2.1
  exact exists_mem_not_mem_of_ne_of_card_eq hne (hc₁.trans hc₂.symm)

abbrev SignData (G : Type*) := Σ _R : Finset G, Finset G

/-- The finite set of possible `(R, T)` sign data, where `T ⊆ R` records the
points which are negated. -/
noncomputable def signData (F : Finset G) (r : ℕ) : Finset (SignData G) :=
  (F.powersetCard (r - 1)).sigma (fun R => R.powerset)

lemma signData_card (F : Finset G) (r : ℕ) :
    (signData F r).card = Nat.choose F.card (r - 1) * 2 ^ (r - 1) := by
  classical
  rw [signData, Finset.card_sigma]
  calc
    (∑ R ∈ F.powersetCard (r - 1), R.powerset.card)
        = ∑ _R ∈ F.powersetCard (r - 1), 2 ^ (r - 1) := by
          refine Finset.sum_congr rfl ?_
          intro R hR
          have hRcard : R.card = r - 1 := (Finset.mem_powersetCard.1 hR).2
          simp [Finset.card_powerset, hRcard]
    _ = (F.powersetCard (r - 1)).card * 2 ^ (r - 1) := by
          simp [Finset.sum_const]
    _ = Nat.choose F.card (r - 1) * 2 ^ (r - 1) := by
          rw [Finset.card_powersetCard]

/-- The canonical `(R, T)` data attached to a same-abscissa collision pair:
`R` is `W₁` with the distinguished point removed, and `T` records the points
of `R` whose partner is the other point in the fiber. -/
noncomputable def sameAbscissaData (p : Finset G × Finset G) : SignData G :=
  let P₀ := specialPoint p
  ⟨p.1.erase P₀, (p.1.filter (fun P => P ∉ p.2)).erase P₀⟩

lemma sameAbscissaData_mem_signData {F : Finset G} {xCoord : G → α} {r : ℕ}
    {p : Finset G × Finset G}
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    sameAbscissaData p ∈ signData F r := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, _hclean₂, _hne, _hsum⟩ := mem_collisionPairs_iff.1 hcol
  have hp₁sub : p.1 ⊆ F := (M1FactorialWords.mem_cleanWords.1 hclean₁).1
  have hp₁card : p.1.card = r := (M1FactorialWords.mem_cleanWords.1 hclean₁).2.1
  have hex := specialPoint_exists_of_mem_sameAbscissaPairs hp
  have hP₀mem : specialPoint p ∈ p.1 := specialPoint_mem hex
  have hRsub : p.1.erase (specialPoint p) ⊆ F := (Finset.erase_subset _ _).trans hp₁sub
  have hRcard : (p.1.erase (specialPoint p)).card = r - 1 := by
    rw [Finset.card_erase_of_mem hP₀mem, hp₁card]
  have hTsub : (p.1.filter (fun P => P ∉ p.2)).erase (specialPoint p) ⊆
      p.1.erase (specialPoint p) := by
    intro P hP
    rw [Finset.mem_erase] at hP ⊢
    exact ⟨hP.1, (Finset.mem_filter.1 hP.2).1⟩
  refine Finset.mem_sigma.2 ⟨?_, ?_⟩
  · exact Finset.mem_powersetCard.2 ⟨hRsub, hRcard⟩
  · exact Finset.mem_powerset.2 hTsub

/-- The partner of `P` on the right word: keep `P` when it already lies in
`W₂`, and replace it by the canonical other point otherwise. -/
noncomputable def partner (F : Finset G) (xCoord : G → α) (W₂ : Finset G) (P : G) : G :=
  if P ∈ W₂ then P else otherPoint F xCoord P

lemma partner_of_mem {F : Finset G} {xCoord : G → α} {W₂ : Finset G} {P : G}
    (hP : P ∈ W₂) : partner F xCoord W₂ P = P := by
  simp [partner, hP]

lemma partner_of_not_mem {F : Finset G} {xCoord : G → α} {W₂ : Finset G} {P : G}
    (hP : P ∉ W₂) : partner F xCoord W₂ P = otherPoint F xCoord P := by
  simp [partner, hP]

/-- If `P` is in the left word but not the right word, its canonical partner
is in the right word. -/
lemma otherPoint_mem_right_of_sameImage {F W₁ W₂ : Finset G} {xCoord : G → α}
    (himg : W₁.image xCoord = W₂.image xCoord)
    (hW₁F : W₁ ⊆ F) (hW₂F : W₂ ⊆ F)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {P : G} (hP₁ : P ∈ W₁) (hPnot₂ : P ∉ W₂) :
    otherPoint F xCoord P ∈ W₂ := by
  classical
  have hxmem : xCoord P ∈ W₂.image xCoord := by
    rw [← himg]
    exact Finset.mem_image.2 ⟨P, hP₁, rfl⟩
  obtain ⟨Q, hQ₂, hQx⟩ := Finset.mem_image.1 hxmem
  have hPF : P ∈ F := hW₁F hP₁
  have hQF : Q ∈ F := hW₂F hQ₂
  have hQne : Q ≠ P := fun h => hPnot₂ (h ▸ hQ₂)
  have hx : xCoord Q = xCoord P := hQx
  have h := eq_or_eq_otherPoint hx_fiber hPF hQF hx
  rcases h with hQP | hQO
  · exact (hQne hQP).elim
  · rwa [← hQO]

/-- The converse description: a point of the right word which is missing from
the left word is the canonical partner of a point of the left word which is
missing from the right word. -/
lemma exists_left_not_mem_right_of_mem_right_not_mem_left
    {F W₁ W₂ : Finset G} {xCoord : G → α}
    (himg : W₁.image xCoord = W₂.image xCoord)
    (hW₁F : W₁ ⊆ F) (hW₂F : W₂ ⊆ F)
    (hinj₂ : Set.InjOn xCoord (W₂ : Set G))
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {Q : G} (hQ₂ : Q ∈ W₂) (hQnot₁ : Q ∉ W₁) :
    ∃ P ∈ W₁, P ∉ W₂ ∧ Q = otherPoint F xCoord P := by
  classical
  have hxmem : xCoord Q ∈ W₁.image xCoord := by
    rw [himg]
    exact Finset.mem_image.2 ⟨Q, hQ₂, rfl⟩
  obtain ⟨P, hP₁, hPx⟩ := Finset.mem_image.1 hxmem
  have hPF : P ∈ F := hW₁F hP₁
  have hQF : Q ∈ F := hW₂F hQ₂
  have hPne : P ≠ Q := fun h => hQnot₁ (h ▸ hP₁)
  have hx : xCoord Q = xCoord P := hPx.symm
  have h := eq_or_eq_otherPoint hx_fiber hPF hQF hx
  rcases h with hQP | hQO
  · exact (hPne hQP.symm).elim
  · have hPnot₂ : P ∉ W₂ := by
      intro hP₂
      exact hPne (hinj₂ hP₂ hQ₂ hPx)
    exact ⟨P, hP₁, hPnot₂, hQO⟩

/-- Reconstruct the right word from the left word, the canonical missing point
`P₀`, and the sign of each remaining point. -/
noncomputable def reconstructRight (F : Finset G) (xCoord : G → α)
    (p : Finset G × Finset G) : Finset G :=
  let P₀ := specialPoint p
  insert (otherPoint F xCoord P₀)
    ((p.1.erase P₀).image (fun P => partner F xCoord p.2 P))

lemma sameAbscissa_right_eq_reconstruct {F : Finset G} {xCoord : G → α} {r : ℕ}
    {p : Finset G × Finset G}
    (_hF_sym : ∀ P ∈ F, -P ∈ F) (_hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    p.2 = reconstructRight F xCoord p := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, hclean₂, _hne, _hsum⟩ := mem_collisionPairs_iff.1 hcol
  have himg : p.1.image xCoord = p.2.image xCoord := (Finset.mem_filter.1 hp).2
  have hW₁F : p.1 ⊆ F := (M1FactorialWords.mem_cleanWords.1 hclean₁).1
  have hW₂F : p.2 ⊆ F := (M1FactorialWords.mem_cleanWords.1 hclean₂).1
  have hinj₂ : Set.InjOn xCoord (p.2 : Set G) :=
    (M1FactorialWords.mem_cleanWords.1 hclean₂).2.2
  have hex := specialPoint_exists_of_mem_sameAbscissaPairs hp
  have hP₀mem : specialPoint p ∈ p.1 := specialPoint_mem hex
  have hP₀not : specialPoint p ∉ p.2 := specialPoint_not_mem hex
  ext Q
  constructor
  · intro hQ₂
    by_cases hQ₁ : Q ∈ p.1
    · have hQne : Q ≠ specialPoint p := fun h => hP₀not (h ▸ hQ₂)
      have hQerase : Q ∈ p.1.erase (specialPoint p) :=
        Finset.mem_erase.2 ⟨hQne, hQ₁⟩
      refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_image.2 ⟨Q, hQerase, by simp [partner, hQ₂]⟩
    · obtain ⟨P, hP₁, hPnot₂, hQP⟩ :=
        exists_left_not_mem_right_of_mem_right_not_mem_left himg hW₁F hW₂F
          hinj₂ hx_fiber hQ₂ hQ₁
      by_cases hPP₀ : P = specialPoint p
      · refine Finset.mem_insert.2 (Or.inl ?_)
        rw [hPP₀] at hQP
        exact hQP
      · have hPerase : P ∈ p.1.erase (specialPoint p) :=
          Finset.mem_erase.2 ⟨hPP₀, hP₁⟩
        refine Finset.mem_insert.2 (Or.inr ?_)
        refine Finset.mem_image.2 ⟨P, hPerase, ?_⟩
        rw [hQP]
        simp [partner, hPnot₂]
  · intro hQ
    rcases Finset.mem_insert.1 hQ with hQ | hQ
    · rw [hQ]
      exact otherPoint_mem_right_of_sameImage himg hW₁F hW₂F hx_fiber hP₀mem hP₀not
    · obtain ⟨P, hPerase, hPQ⟩ := Finset.mem_image.1 hQ
      have hP₁ : P ∈ p.1 := (Finset.mem_erase.1 hPerase).2
      rw [← hPQ]
      by_cases hP₂ : P ∈ p.2
      · simp [partner, hP₂]
      · rw [partner_of_not_mem hP₂]
        exact otherPoint_mem_right_of_sameImage himg hW₁F hW₂F hx_fiber hP₁ hP₂


/-- Reconstruct the right word from the sign data `(R,T)` and the distinguished
missing point `P₀`. -/
noncomputable def reconstructFromData (F : Finset G) (xCoord : G → α)
    (d : SignData G) (P₀ : G) : Finset G :=
  insert (otherPoint F xCoord P₀)
    (d.1.image (fun P => if P ∈ d.2 then otherPoint F xCoord P else P))

lemma reconstructRight_eq_reconstructFromData {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (_hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    reconstructRight F xCoord p =
      reconstructFromData F xCoord (sameAbscissaData p) (specialPoint p) := by
  classical
  simp only [reconstructRight, reconstructFromData, sameAbscissaData]
  congr 1
  refine Finset.image_congr ?_
  intro P hP
  have hPne : P ≠ specialPoint p := (Finset.mem_erase.1 hP).1
  have hPmem : P ∈ p.1 := (Finset.mem_erase.1 hP).2
  by_cases hP₂ : P ∈ p.2
  · have hnotT : P ∉ (p.1.filter (fun P => P ∉ p.2)).erase (specialPoint p) := by
      simp [hP₂]
    simp [partner, hP₂, hnotT]
  · have hT : P ∈ (p.1.filter (fun P => P ∉ p.2)).erase (specialPoint p) := by
      simp [hPne, hPmem, hP₂]
    simp [partner, hP₂, hT]

lemma sameAbscissa_right_eq_reconstructFromData {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    p.2 = reconstructFromData F xCoord (sameAbscissaData p) (specialPoint p) := by
  rw [sameAbscissa_right_eq_reconstruct hF_sym hx_neg hx_fiber hp,
    reconstructRight_eq_reconstructFromData hp]


lemma sameAbscissaPairs_eq_of_data_eq {F : Finset G} {xCoord : G → α} {r : ℕ}
    {p p' : Finset G × Finset G}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r)
    (hp' : p' ∈ M1FactorialWords.sameAbscissaPairs F xCoord r)
    (hd : sameAbscissaData p = sameAbscissaData p')
    (hP : specialPoint p = specialPoint p') : p = p' := by
  classical
  have hR : p.1.erase (specialPoint p) = p'.1.erase (specialPoint p') := by
    have h := congrArg Sigma.fst hd
    simpa [sameAbscissaData] using h
  have hP₀mem : specialPoint p ∈ p.1 :=
    specialPoint_mem (specialPoint_exists_of_mem_sameAbscissaPairs hp)
  have hP₀mem' : specialPoint p' ∈ p'.1 :=
    specialPoint_mem (specialPoint_exists_of_mem_sameAbscissaPairs hp')
  have h1 : p.1 = p'.1 := by
    calc
      p.1 = insert (specialPoint p) (p.1.erase (specialPoint p)) :=
        (Finset.insert_erase hP₀mem).symm
      _ = insert (specialPoint p') (p'.1.erase (specialPoint p')) := by rw [hR, hP]
      _ = p'.1 := Finset.insert_erase hP₀mem'
  have h2 : p.2 = p'.2 := by
    rw [sameAbscissa_right_eq_reconstructFromData hF_sym hx_neg hx_fiber hp,
      sameAbscissa_right_eq_reconstructFromData hF_sym hx_neg hx_fiber hp']
    rw [hd, hP]
  exact Prod.ext h1 h2


/-- The common part of the reconstructed right word, before inserting the
partner of the distinguished point. -/
noncomputable def signWord (F : Finset G) (xCoord : G → α) (d : SignData G) : Finset G :=
  d.1.image (fun P => if P ∈ d.2 then otherPoint F xCoord P else P)

lemma reconstructFromData_eq_insert_signWord (F : Finset G) (xCoord : G → α)
    (d : SignData G) (P₀ : G) :
    reconstructFromData F xCoord d P₀ =
      insert (otherPoint F xCoord P₀) (signWord F xCoord d) := rfl

/-- The partner of the distinguished point is new: it cannot already occur in
the common part, because `W₁` is clean and `P₀` is a point of `W₁`. -/
lemma otherPoint_specialPoint_not_mem_signWord_sameData {F : Finset G}
    {xCoord : G → α} {r : ℕ} {p : Finset G × Finset G}
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    otherPoint F xCoord (specialPoint p) ∉
      signWord F xCoord (sameAbscissaData p) := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, _hclean₂, _hne, _hsum⟩ := mem_collisionPairs_iff.1 hcol
  have hW₁F : p.1 ⊆ F := (M1FactorialWords.mem_cleanWords.1 hclean₁).1
  have hinj₁ : Set.InjOn xCoord (p.1 : Set G) :=
    (M1FactorialWords.mem_cleanWords.1 hclean₁).2.2
  have hex := specialPoint_exists_of_mem_sameAbscissaPairs hp
  have hP₀mem : specialPoint p ∈ p.1 := specialPoint_mem hex
  have hP₀F : specialPoint p ∈ F := hW₁F hP₀mem
  intro hmem
  rw [signWord, Finset.mem_image] at hmem
  obtain ⟨P, hPR, hPval⟩ := hmem
  have hPR' : P ∈ p.1.erase (specialPoint p) := by
    simpa [sameAbscissaData] using hPR
  have hPne : P ≠ specialPoint p := (Finset.mem_erase.1 hPR').1
  have hPmem : P ∈ p.1 := (Finset.mem_erase.1 hPR').2
  have hPF : P ∈ F := hW₁F hPmem
  have hxpart :
      xCoord (if P ∈ (sameAbscissaData p).2 then otherPoint F xCoord P else P) =
        xCoord P := by
    by_cases hT : P ∈ (sameAbscissaData p).2
    · simpa [hT] using otherPoint_xCoord (F := F) (xCoord := xCoord) hPF
    · simp [hT]
  have hxP₀ : xCoord (otherPoint F xCoord (specialPoint p)) = xCoord (specialPoint p) :=
    otherPoint_xCoord (F := F) (xCoord := xCoord) hP₀F
  have hxeq : xCoord P = xCoord (specialPoint p) := by
    rw [← hxpart, hPval, hxP₀]
  exact hPne (hinj₁ hPmem hP₀mem hxeq)


/-- The word-sum equality fixes the difference between the distinguished point
and its partner. -/
lemma specialPoint_sub_otherPoint_eq_of_mem_sameAbscissaPairs {F : Finset G}
    {xCoord : G → α} {r : ℕ} {p : Finset G × Finset G}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    otherPoint F xCoord (specialPoint p) - specialPoint p =
      M1FactorialWords.wordSum (sameAbscissaData p).1 -
        M1FactorialWords.wordSum
          (signWord F xCoord (sameAbscissaData p)) := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨_hclean₁, _hclean₂, _hne, hsum⟩ := mem_collisionPairs_iff.1 hcol
  have hex := specialPoint_exists_of_mem_sameAbscissaPairs hp
  have hP₀mem : specialPoint p ∈ p.1 := specialPoint_mem hex
  have hnotmem : otherPoint F xCoord (specialPoint p) ∉
      signWord F xCoord (sameAbscissaData p) :=
    otherPoint_specialPoint_not_mem_signWord_sameData hp
  have hp1 : p.1 = insert (specialPoint p) (sameAbscissaData p).1 := by
    simpa [sameAbscissaData] using (Finset.insert_erase hP₀mem).symm
  have hp2 : p.2 = insert (otherPoint F xCoord (specialPoint p))
      (signWord F xCoord (sameAbscissaData p)) := by
    simpa [reconstructFromData_eq_insert_signWord] using
      sameAbscissa_right_eq_reconstructFromData hF_sym hx_neg hx_fiber hp
  have hsum1 : M1FactorialWords.wordSum p.1 =
      specialPoint p +
        M1FactorialWords.wordSum (sameAbscissaData p).1 := by
    simp only [M1FactorialWords.wordSum]
    rw [hp1, Finset.sum_insert (s := (sameAbscissaData p).1) (Finset.notMem_erase _ _)]
  have hsum2 : M1FactorialWords.wordSum p.2 =
      otherPoint F xCoord (specialPoint p) +
        M1FactorialWords.wordSum
          (signWord F xCoord (sameAbscissaData p)) := by
    simp only [M1FactorialWords.wordSum]
    rw [hp2, Finset.sum_insert (s := signWord F xCoord (sameAbscissaData p)) hnotmem]
  have hEq : otherPoint F xCoord (specialPoint p) +
      M1FactorialWords.wordSum (signWord F xCoord (sameAbscissaData p)) =
      specialPoint p + M1FactorialWords.wordSum (sameAbscissaData p).1 := by
    rw [← hsum2, ← hsum1]
    exact hsum.symm
  rw [sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using hEq


/-- The difference fixed by a sign datum. -/
noncomputable def sameAbscissaDiff (F : Finset G) (xCoord : G → α)
    (d : SignData G) : G :=
  M1FactorialWords.wordSum d.1 -
    M1FactorialWords.wordSum (signWord F xCoord d)

/-- The possible values of the distinguished point for a fixed sign datum. -/
noncomputable def possibleSpecialPoints (F : Finset G) (xCoord : G → α)
    (d : SignData G) : Finset G :=
  M1FactorialWords.twoTorsion G ∪
    F.filter (fun P => (2 : ℕ) • P = -sameAbscissaDiff F xCoord d)

/-- The distinguished point always belongs to its possible set. -/
lemma specialPoint_mem_possibleSpecialPoints {F : Finset G} {xCoord : G → α}
    {r : ℕ} {p : Finset G × Finset G}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hp : p ∈ M1FactorialWords.sameAbscissaPairs F xCoord r) :
    specialPoint p ∈ possibleSpecialPoints F xCoord (sameAbscissaData p) := by
  classical
  have hcol : p ∈ M1FactorialWords.collisionPairs F xCoord r :=
    (Finset.mem_filter.1 hp).1
  obtain ⟨hclean₁, _hclean₂, _hne, _hsum⟩ := mem_collisionPairs_iff.1 hcol
  have hW₁F : p.1 ⊆ F := (M1FactorialWords.mem_cleanWords.1 hclean₁).1
  have hP₀mem : specialPoint p ∈ p.1 :=
    specialPoint_mem (specialPoint_exists_of_mem_sameAbscissaPairs hp)
  have hP₀F : specialPoint p ∈ F := hW₁F hP₀mem
  by_cases hself : specialPoint p = -(specialPoint p)
  · have h2 : (2 : ℕ) • specialPoint p = 0 := by
      rw [two_nsmul]
      nth_rewrite 2 [hself]
      rw [add_neg_cancel]
    refine Finset.mem_union.2 (Or.inl ?_)
    simp [M1FactorialWords.twoTorsion, h2]
  · have hop : otherPoint F xCoord (specialPoint p) = -(specialPoint p) :=
      otherPoint_eq_neg_of_ne_neg hF_sym hx_neg hx_fiber hP₀F hself
    have hdiff := specialPoint_sub_otherPoint_eq_of_mem_sameAbscissaPairs
      hF_sym hx_neg hx_fiber hp
    have hneg : -((2 : ℕ) • specialPoint p) =
        sameAbscissaDiff F xCoord (sameAbscissaData p) := by
      rw [two_nsmul]
      rw [hop] at hdiff
      simpa [sameAbscissaDiff, neg_add, sub_eq_add_neg] using hdiff
    have h2 : (2 : ℕ) • specialPoint p =
        -sameAbscissaDiff F xCoord (sameAbscissaData p) := by
      simpa using congrArg Neg.neg hneg
    refine Finset.mem_union.2 (Or.inr ?_)
    exact Finset.mem_filter.2 ⟨hP₀F, h2⟩

/-- Each sign datum admits at most twice as many distinguished points as there
are two-torsion points. -/
lemma possibleSpecialPoints_card_le (F : Finset G) (xCoord : G → α)
    (d : SignData G) :
    (possibleSpecialPoints F xCoord d).card ≤
      2 * (M1FactorialWords.twoTorsion G).card := by
  classical
  calc
    (possibleSpecialPoints F xCoord d).card
        ≤ (M1FactorialWords.twoTorsion G).card +
            (F.filter (fun P =>
              (2 : ℕ) • P = -sameAbscissaDiff F xCoord d)).card :=
          Finset.card_union_le _ _
    _ ≤ (M1FactorialWords.twoTorsion G).card +
          (M1FactorialWords.twoTorsion G).card := by
        exact Nat.add_le_add_left
          (M1FactorialWords.doubling_fiber_card_le F
            (-sameAbscissaDiff F xCoord d)) _
    _ = 2 * (M1FactorialWords.twoTorsion G).card := by omega


/-- The same-abscissa pairs are controlled by a sign datum and a possible
distinguished point. -/
theorem sameAbscissaPairs_card_le {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hF_sym : ∀ P ∈ F, -P ∈ F) (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hr : 1 ≤ r) :
    (M1FactorialWords.sameAbscissaPairs F xCoord r).card ≤
      r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) := by
  classical
  let key : Finset G × Finset G → (Σ _ : SignData G, G) :=
    fun p => ⟨sameAbscissaData p, specialPoint p⟩
  let target : Finset (Σ _ : SignData G, G) :=
    (signData F r).sigma (fun d => possibleSpecialPoints F xCoord d)
  have hmaps : Set.MapsTo key
      (↑(M1FactorialWords.sameAbscissaPairs F xCoord r) : Set (Finset G × Finset G))
      (↑target : Set (Σ _ : SignData G, G)) := by
    intro p hp
    simp only [target, key, Finset.mem_coe, Finset.mem_sigma]
    exact ⟨sameAbscissaData_mem_signData hp,
      specialPoint_mem_possibleSpecialPoints hF_sym hx_neg hx_fiber hp⟩
  have hinj : Set.InjOn key
      (↑(M1FactorialWords.sameAbscissaPairs F xCoord r) : Set (Finset G × Finset G)) := by
    intro p hp p' hp' hkey
    apply sameAbscissaPairs_eq_of_data_eq hF_sym hx_neg hx_fiber hp hp'
    · have h := congrArg Sigma.fst hkey
      simpa [key] using h
    · have h := congrArg Sigma.snd hkey
      simpa [key] using h
  have hcard := Finset.card_le_card_of_injOn key hmaps hinj
  calc
    (M1FactorialWords.sameAbscissaPairs F xCoord r).card ≤ target.card := hcard
    _ = ∑ d ∈ signData F r, (possibleSpecialPoints F xCoord d).card := by
      rw [Finset.card_sigma]
    _ ≤ ∑ _d ∈ signData F r, 2 * (M1FactorialWords.twoTorsion G).card := by
      exact Finset.sum_le_sum (fun d _ => possibleSpecialPoints_card_le F xCoord d)
    _ = (signData F r).card * (2 * (M1FactorialWords.twoTorsion G).card) := by
      simp [Finset.sum_const]
    _ = (Nat.choose F.card (r - 1) * 2 ^ (r - 1)) *
          (2 * (M1FactorialWords.twoTorsion G).card) := by
      rw [signData_card]
    _ ≤ r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) := by
      set T := (M1FactorialWords.twoTorsion G).card
      have hchoose : Nat.choose F.card (r - 1) ≤ F.card ^ (r - 1) :=
        Nat.choose_le_pow _ _
      have hpow : 2 ^ (r - 1) * (2 * T) = 2 ^ r * T := by
        have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
        calc
          2 ^ (r - 1) * (2 * T) = 2 ^ (r - 1) * 2 * T := by ring
          _ = 2 ^ (r - 1 + 1) * T := by rw [← Nat.pow_succ]
          _ = 2 ^ r * T := by rw [hr']
      calc
        (Nat.choose F.card (r - 1) * 2 ^ (r - 1)) * (2 * T)
            = Nat.choose F.card (r - 1) * (2 ^ (r - 1) * (2 * T)) := by ring
        _ = Nat.choose F.card (r - 1) * (2 ^ r * T) := by rw [hpow]
        _ ≤ F.card ^ (r - 1) * (2 ^ r * T) :=
            Nat.mul_le_mul_right _ hchoose
        _ ≤ r * (F.card ^ (r - 1) * (2 ^ r * T)) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ = r * 2 ^ r * T * F.card ^ (r - 1) := by ring


/-- Ordered `r`-tuples with entries in `F`. -/
def orderedTuples (F : Finset G) (r : ℕ) : Finset (Fin r → G) :=
  Fintype.piFinset (fun _ : Fin r => F)

lemma mem_orderedTuples {F : Finset G} {r : ℕ} {f : Fin r → G} :
    f ∈ orderedTuples F r ↔ ∀ i, f i ∈ F := by
  simp [orderedTuples]

/-- Ordered `r`-tuples that repeat an abscissa. -/
def nonCleanOrderedTuples (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Fin r → G) :=
  (orderedTuples F r).filter
    (fun f => ∃ i j : Fin r, i ≠ j ∧ xCoord (f i) = xCoord (f j))

/-- Ordered `r`-tuples whose abscissas are pairwise distinct. -/
def cleanOrderedTuples (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Fin r → G) :=
  (orderedTuples F r).filter
    (fun f => ¬ ∃ i j : Fin r, i ≠ j ∧ xCoord (f i) = xCoord (f j))

lemma injective_of_mem_cleanOrderedTuples {F : Finset G} {xCoord : G → α} {r : ℕ}
    {f : Fin r → G} (hf : f ∈ cleanOrderedTuples F xCoord r) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  exact (Finset.mem_filter.1 hf).2 ⟨i, j, hne, by rw [hij]⟩

lemma mem_enumTuple_of_clean {F : Finset G} {xCoord : G → α} {r : ℕ}
    {f : Fin r → G} (hf : f ∈ cleanOrderedTuples F xCoord r) :
    f ∈ M1FactorialWords.enumTuple (Finset.univ.image f) r := by
  classical
  have hfOrd : f ∈ orderedTuples F r := (Finset.mem_filter.1 hf).1
  have hfInj : Function.Injective f := injective_of_mem_cleanOrderedTuples hf
  let e : Fin r → ↥(Finset.univ.image f) := fun i =>
    ⟨f i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  have heInj : Function.Injective e := by
    intro i j hij
    exact hfInj (congrArg Subtype.val hij)
  have heSurj : Function.Surjective e := by
    intro y
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 y.2
    exact ⟨i, Subtype.ext hi⟩
  let eEquiv : Fin r ≃ ↥(Finset.univ.image f) := Equiv.ofBijective e ⟨heInj, heSurj⟩
  rw [M1FactorialWords.enumTuple, Finset.mem_image]
  refine ⟨eEquiv, Finset.mem_univ _, ?_⟩
  funext i
  rfl

lemma M1FactorialWords.mem_cleanWords_image_of_clean {F : Finset G} {xCoord : G → α} {r : ℕ}
    {f : Fin r → G} (hf : f ∈ cleanOrderedTuples F xCoord r) :
    (Finset.univ.image f) ∈ M1FactorialWords.cleanWords F xCoord r := by
  classical
  have hfOrd : f ∈ orderedTuples F r := (Finset.mem_filter.1 hf).1
  have hfInj : Function.Injective f := injective_of_mem_cleanOrderedTuples hf
  have hclean : ¬ ∃ i j : Fin r, i ≠ j ∧ xCoord (f i) = xCoord (f j) :=
    (Finset.mem_filter.1 hf).2
  have hcard : (Finset.univ.image f).card = r := by
    rw [Finset.card_image_of_injective _ hfInj, Finset.card_univ, Fintype.card_fin]
  rw [M1FactorialWords.mem_cleanWords]
  refine ⟨?_, hcard, ?_⟩
  · intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    exact mem_orderedTuples.1 hfOrd i
  · intro P hP Q hQ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    by_contra hne
    exact hclean ⟨i, j, fun h => hne (congrArg f h), hx⟩

lemma cleanOrderedTuples_eq_biUnion_enumTuple (F : Finset G) (xCoord : G → α) (r : ℕ) :
    cleanOrderedTuples F xCoord r =
      (M1FactorialWords.cleanWords F xCoord r).biUnion (fun W => M1FactorialWords.enumTuple W r) := by
  classical
  ext f
  constructor
  · intro hf
    exact Finset.mem_biUnion.2
      ⟨Finset.univ.image f, M1FactorialWords.mem_cleanWords_image_of_clean hf, mem_enumTuple_of_clean hf⟩
  · intro hf
    obtain ⟨W, hW, hfEnum⟩ := Finset.mem_biUnion.1 hf
    have hWclean := (M1FactorialWords.mem_cleanWords.1 hW)
    have hWsub : W ⊆ F := hWclean.1
    have hWinj : Set.InjOn xCoord (W : Set G) := hWclean.2.2
    have hfInj : Function.Injective f := enumTuple_injective hfEnum
    have himage : Finset.univ.image f = W := enumTuple_image hfEnum
    rw [cleanOrderedTuples, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_orderedTuples]
      intro i
      have : f i ∈ Finset.univ.image f := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
      rw [himage] at this
      exact hWsub this
    · rintro ⟨i, j, hij, hx⟩
      have hiW : f i ∈ W := by
        have : f i ∈ Finset.univ.image f := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
        rwa [himage] at this
      have hjW : f j ∈ W := by
        have : f j ∈ Finset.univ.image f := Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
        rwa [himage] at this
      exact hij (hfInj (hWinj hiW hjW hx))

lemma cleanOrderedTuples_card (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (cleanOrderedTuples F xCoord r).card =
      (M1FactorialWords.cleanWords F xCoord r).card * Nat.factorial r := by
  classical
  rw [cleanOrderedTuples_eq_biUnion_enumTuple]
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun W hW => M1FactorialWords.enumTuple_card (M1FactorialWords.mem_cleanWords.1 hW).2.1)]
    rw [Finset.sum_const]
    simp
  · intro W hW W' hW' hne
    change Disjoint (M1FactorialWords.enumTuple W r) (M1FactorialWords.enumTuple W' r)
    rw [Finset.disjoint_left]
    intro f hf hf'
    exact hne ((enumTuple_image hf).symm.trans (enumTuple_image hf'))

/-- A target for the injection that fixes one coordinate to `0` and remembers
the ordered pair of repeated positions. -/
def tupleProjectionTarget (F : Finset G) (r : ℕ) :
    Finset (Σ _ : Fin r × Fin r, Fin r → G) :=
  (Finset.univ : Finset (Fin r × Fin r)).sigma
    (fun p => Fintype.piFinset (Function.update (fun _ : Fin r => F) p.2 {0}))

lemma tupleProjectionTarget_fiber_card (F : Finset G) (r : ℕ) (b : Fin r) :
    (Fintype.piFinset
      (Function.update (fun _ : Fin r => F) b {0})).card = F.card ^ (r - 1) := by
  rw [Fintype.card_piFinset]
  have hprod : (∏ k : Fin r, #(Function.update (fun _ : Fin r => F) b {0} k)) =
      ∏ k ∈ (Finset.univ.erase b), F.card := by
    rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin r))
      (fun k => #(Function.update (fun _ : Fin r => F) b {0} k))
      (Finset.mem_univ b)]
    have hb : #(Function.update (fun _ : Fin r => F) b {0} b) = 1 := by
      simp [Function.update]
    rw [hb, mul_one]
    apply Finset.prod_congr rfl
    intro k hk
    have hkb : k ≠ b := (Finset.mem_erase.1 hk).1
    simp [Function.update, hkb]
  rw [hprod, Finset.prod_const]
  congr 1
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
    Fintype.card_fin]

lemma tupleProjectionTarget_card (F : Finset G) (r : ℕ) :
    (tupleProjectionTarget F r).card = r * r * F.card ^ (r - 1) := by
  classical
  rw [tupleProjectionTarget, Finset.card_sigma]
  simp_rw [tupleProjectionTarget_fiber_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
  simp [mul_assoc]


lemma exists_orientedPair_of_mem_nonClean {F : Finset G} {xCoord : G → α}
    {r : ℕ} (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {f : Fin r → G} (hf : f ∈ nonCleanOrderedTuples F xCoord r) :
    ∃ p : Fin r × Fin r, p.1 ≠ p.2 ∧
      ((p.1 > p.2 ∧ f p.2 = f p.1) ∨
        (p.1 < p.2 ∧ f p.2 = otherPoint F xCoord (f p.1))) := by
  classical
  rw [nonCleanOrderedTuples, Finset.mem_filter] at hf
  obtain ⟨hfOrd, i, j, hij, hx⟩ := hf
  have hiF : f i ∈ F := mem_orderedTuples.1 hfOrd i
  have hjF : f j ∈ F := mem_orderedTuples.1 hfOrd j
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · by_cases heq : f i = f j
    · exact ⟨(j, i), hij.symm, Or.inl ⟨hlt, by simpa using heq⟩⟩
    · have hval : f j = otherPoint F xCoord (f i) := by
        rcases eq_or_eq_otherPoint hx_fiber hiF hjF hx.symm with h | h
        · exact (heq h.symm).elim
        · exact h
      exact ⟨(i, j), hij, Or.inr ⟨hlt, hval⟩⟩
  · by_cases heq : f i = f j
    · exact ⟨(i, j), hij, Or.inl ⟨hgt, heq.symm⟩⟩
    · have hval : f i = otherPoint F xCoord (f j) := by
        rcases eq_or_eq_otherPoint hx_fiber hjF hiF hx with h | h
        · exact (heq h).elim
        · exact h
      exact ⟨(j, i), hij.symm, Or.inr ⟨hgt, hval⟩⟩

noncomputable def orientedRepeatedPair {F : Finset G} {xCoord : G → α}
    {r : ℕ} (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {f : Fin r → G} (hf : f ∈ nonCleanOrderedTuples F xCoord r) : Fin r × Fin r :=
  Classical.choose (exists_orientedPair_of_mem_nonClean hx_fiber hf)

lemma orientedRepeatedPair_ne {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {f : Fin r → G} (hf : f ∈ nonCleanOrderedTuples F xCoord r) :
    (orientedRepeatedPair hx_fiber hf).1 ≠
      (orientedRepeatedPair hx_fiber hf).2 :=
  (Classical.choose_spec (exists_orientedPair_of_mem_nonClean hx_fiber hf)).1

lemma orientedRepeatedPair_rel {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    {f : Fin r → G} (hf : f ∈ nonCleanOrderedTuples F xCoord r) :
    ((orientedRepeatedPair hx_fiber hf).1 > (orientedRepeatedPair hx_fiber hf).2 ∧
        f (orientedRepeatedPair hx_fiber hf).2 =
          f (orientedRepeatedPair hx_fiber hf).1) ∨
      ((orientedRepeatedPair hx_fiber hf).1 < (orientedRepeatedPair hx_fiber hf).2 ∧
        f (orientedRepeatedPair hx_fiber hf).2 =
          otherPoint F xCoord (f (orientedRepeatedPair hx_fiber hf).1)) :=
  (Classical.choose_spec (exists_orientedPair_of_mem_nonClean hx_fiber hf)).2


/-- Ordered tuples that repeat an abscissa are bounded by the repeated-position
projection. -/
theorem nonCleanOrderedTuples_card_le {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2) :
    (nonCleanOrderedTuples F xCoord r).card ≤ r * r * F.card ^ (r - 1) := by
  classical
  let key : {f : Fin r → G // f ∈ nonCleanOrderedTuples F xCoord r} →
      (Σ _ : Fin r × Fin r, Fin r → G) :=
    fun f =>
      let p := orientedRepeatedPair hx_fiber f.2
      ⟨p, Function.update f.1 p.2 0⟩
  have hmaps : Set.MapsTo key
      (↑(Finset.univ : Finset {f // f ∈ nonCleanOrderedTuples F xCoord r}) :
        Set {f // f ∈ nonCleanOrderedTuples F xCoord r})
      (↑(tupleProjectionTarget F r) : Set (Σ _ : Fin r × Fin r, Fin r → G)) := by
    intro f _
    dsimp [key]
    simp only [tupleProjectionTarget, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_univ, true_and]
    rw [Fintype.mem_piFinset]
    intro k
    set p := orientedRepeatedPair hx_fiber f.2
    by_cases hk : k = p.2
    · simp [Function.update, hk]
    · have hfOrd : f.1 ∈ orderedTuples F r := (Finset.mem_filter.1 f.2).1
      have hkF : f.1 k ∈ F := mem_orderedTuples.1 hfOrd k
      simp [Function.update, hk, hkF]
  have hinj : (↑(Finset.univ : Finset {f // f ∈ nonCleanOrderedTuples F xCoord r}) :
      Set {f // f ∈ nonCleanOrderedTuples F xCoord r}).InjOn key := by
    intro f _ g _ hkey
    apply Subtype.ext
    funext k
    dsimp [key] at hkey
    set pf := orientedRepeatedPair hx_fiber f.2
    set pg := orientedRepeatedPair hx_fiber g.2
    change (⟨pf, Function.update f.1 pf.2 0⟩ :
        Σ _ : Fin r × Fin r, Fin r → G) =
      ⟨pg, Function.update g.1 pg.2 0⟩ at hkey
    have hpair : pf = pg := congrArg Sigma.fst hkey
    have hfun : Function.update f.1 pf.2 0 =
        Function.update g.1 pg.2 0 := congrArg Sigma.snd hkey
    have relg := orientedRepeatedPair_rel hx_fiber g.2
    change ((pg.1 > pg.2 ∧ g.1 pg.2 = g.1 pg.1) ∨
      (pg.1 < pg.2 ∧ g.1 pg.2 = otherPoint F xCoord (g.1 pg.1))) at relg
    rw [← hpair] at hfun
    rw [← hpair] at relg
    have haa : f.1 pf.1 = g.1 pf.1 := by
      have h := congrFun hfun pf.1
      have hne : pf.1 ≠ pf.2 := orientedRepeatedPair_ne hx_fiber f.2
      simpa [Function.update, hne] using h
    by_cases hk : k = pf.2
    · subst k
      have relf := orientedRepeatedPair_rel hx_fiber f.2
      change ((pf.1 > pf.2 ∧ f.1 pf.2 = f.1 pf.1) ∨
        (pf.1 < pf.2 ∧ f.1 pf.2 = otherPoint F xCoord (f.1 pf.1))) at relf
      rcases relf with ⟨hgtf, heqf⟩ | ⟨hltf, hvalf⟩ <;>
        rcases relg with ⟨hgtg, heqg⟩ | ⟨hltg, hvalg⟩
      · rw [heqf, heqg, haa]
      · exact (lt_asymm hltg hgtf).elim
      · exact (lt_asymm hltf hgtg).elim
      · rw [hvalf, hvalg, haa]
    · have h := congrFun hfun k
      simpa [Function.update, hk] using h
  have hcard := Finset.card_le_card_of_injOn key hmaps hinj
  calc
    (nonCleanOrderedTuples F xCoord r).card
        = (Finset.univ : Finset {f // f ∈ nonCleanOrderedTuples F xCoord r}).card := by
          simp
    _ ≤ (tupleProjectionTarget F r).card := hcard
    _ = r * r * F.card ^ (r - 1) := tupleProjectionTarget_card F r

/-- The clean-word factorial lower bound obtained by removing the repeated-abscissa
ordered tuples from all ordered tuples and grouping the survivors by support. -/
theorem cleanWords_mul_factorial_lower_bound {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2) :
    F.card ^ r - r * r * F.card ^ (r - 1) ≤
      (M1FactorialWords.cleanWords F xCoord r).card * Nat.factorial r := by
  classical
  have hordered : (orderedTuples F r).card = F.card ^ r := by
    rw [orderedTuples, Fintype.card_piFinset_const]
  have hsplit : (cleanOrderedTuples F xCoord r).card +
      (nonCleanOrderedTuples F xCoord r).card = (orderedTuples F r).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := orderedTuples F r)
      (p := fun f : Fin r → G => ¬ ∃ i j : Fin r, i ≠ j ∧ xCoord (f i) = xCoord (f j))
    simpa [cleanOrderedTuples, nonCleanOrderedTuples] using h
  have hcleanOrd : (cleanOrderedTuples F xCoord r).card =
      (orderedTuples F r).card - (nonCleanOrderedTuples F xCoord r).card := by
    omega
  have hnonClean := nonCleanOrderedTuples_card_le (F := F) (xCoord := xCoord)
    (r := r) hx_fiber
  calc
    F.card ^ r - r * r * F.card ^ (r - 1)
        = (orderedTuples F r).card - r * r * F.card ^ (r - 1) := by rw [hordered]
    _ ≤ (orderedTuples F r).card - (nonCleanOrderedTuples F xCoord r).card :=
      Nat.sub_le_sub_left hnonClean _
    _ = (cleanOrderedTuples F xCoord r).card := hcleanOrd.symm
    _ = (M1FactorialWords.cleanWords F xCoord r).card * Nat.factorial r :=
      cleanOrderedTuples_card F xCoord r


/-- Unique clean words have distinct sums among themselves. -/
lemma wordSum_injOn_uniqueCleanWords (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Set.InjOn M1FactorialWords.wordSum
      (↑(M1FactorialWords.uniqueCleanWords F xCoord r) : Set (Finset G)) := by
  classical
  intro W hW W' hW' hsum
  by_contra hne
  have hWclean : W ∈ M1FactorialWords.cleanWords F xCoord r :=
    (Finset.mem_sdiff.1 hW).1
  have hWnot : W ∉ M1FactorialWords.collidingCleanWords F xCoord r :=
    (Finset.mem_sdiff.1 hW).2
  have hW'clean : W' ∈ M1FactorialWords.cleanWords F xCoord r :=
    (Finset.mem_sdiff.1 hW').1
  exact hWnot (Finset.mem_filter.2
    ⟨hWclean, ⟨W', hW'clean, hne, hsum⟩⟩)

/-- The sums of unique clean words are distinct elements of the multiset sumset. -/
lemma uniqueCleanWords_card_le_mSumset (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (M1FactorialWords.uniqueCleanWords F xCoord r).card ≤
      (M1FactorialWords.mSumset F r).card := by
  classical
  let f : {W // W ∈ M1FactorialWords.uniqueCleanWords F xCoord r} → G :=
    fun W => M1FactorialWords.wordSum W.1
  have hinj : Function.Injective f := by
    intro W W' h
    apply Subtype.ext
    exact wordSum_injOn_uniqueCleanWords F xCoord r W.2 W'.2 h
  have hmaps : ∀ W : {W // W ∈ M1FactorialWords.uniqueCleanWords F xCoord r},
      f W ∈ M1FactorialWords.mSumset F r := by
    intro W
    have hWclean := M1FactorialWords.mem_cleanWords.1
      (Finset.mem_sdiff.1 W.2).1
    let s : Sym G r := ⟨W.1.val, by simpa using hWclean.2.1⟩
    have hsym : s ∈ F.sym r := by
      rw [Finset.mem_sym_iff]
      intro a ha
      exact hWclean.1 (by simpa [s] using ha)
    refine M1FactorialWords.mem_mSumset.2 ⟨s, hsym, ?_⟩
    change (↑s : Multiset G).sum = M1FactorialWords.wordSum W.1
    simp [s, M1FactorialWords.wordSum]
  calc
    (M1FactorialWords.uniqueCleanWords F xCoord r).card
        = (Finset.univ : Finset
            {W // W ∈ M1FactorialWords.uniqueCleanWords F xCoord r}).card := by simp
    _ = ((Finset.univ : Finset
            {W // W ∈ M1FactorialWords.uniqueCleanWords F xCoord r}).image f).card := by
      rw [Finset.card_image_of_injective _ hinj]
    _ ≤ (M1FactorialWords.mSumset F r).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨W, -, rfl⟩ := hx
      exact hmaps W

/-- End-to-end lower bound for unique clean words and for the multiset sumset,
combining the clean-word count with the collision-pair uniqueness transfer. -/
theorem uniqueCleanWords_mSumset_card_lower_bound {F : Finset G} {xCoord : G → α} {r : ℕ}
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2) :
    (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
        ((M1FactorialWords.sameAbscissaPairs F xCoord r).card +
          (M1FactorialWords.distinctAbscissaPairs F xCoord r).card)
      ≤ (M1FactorialWords.uniqueCleanWords F xCoord r).card ∧
    (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
        ((M1FactorialWords.sameAbscissaPairs F xCoord r).card +
          (M1FactorialWords.distinctAbscissaPairs F xCoord r).card)
      ≤ (M1FactorialWords.mSumset F r).card := by
  classical
  have hclean := cleanWords_mul_factorial_lower_bound (F := F) (xCoord := xCoord)
    (r := r) hx_fiber
  have hC : (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r ≤
      (M1FactorialWords.cleanWords F xCoord r).card :=
    Nat.div_le_of_le_mul (by simpa [mul_comm] using hclean)
  have hU := M1FactorialWords.uniqueCleanWords_card_lower_bound F xCoord r
  have hmain :
      (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
          ((M1FactorialWords.sameAbscissaPairs F xCoord r).card +
            (M1FactorialWords.distinctAbscissaPairs F xCoord r).card)
        ≤ (M1FactorialWords.uniqueCleanWords F xCoord r).card :=
    le_trans (Nat.sub_le_sub_right hC _) hU
  exact ⟨hmain, le_trans hmain (uniqueCleanWords_card_le_mSumset F xCoord r)⟩



/-- The same lower bound with the collision-pair counts bounded explicitly in terms
of `F.card`, `r!`, the two-torsion order, and the odd-multiplicity zero-sum tuples. -/
theorem uniqueCleanWords_mSumset_card_lower_bound_explicit {F : Finset G} {xCoord : G → α}
    {r : ℕ} (hF_sym : ∀ P ∈ F, -P ∈ F)
    (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hr : 1 ≤ r) :
    (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
        (r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) +
          (oddMultZeroSumTuples F xCoord r).card /
            (Nat.factorial r * Nat.factorial r))
      ≤ (M1FactorialWords.uniqueCleanWords F xCoord r).card ∧
    (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
        (r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) +
          (oddMultZeroSumTuples F xCoord r).card /
            (Nat.factorial r * Nat.factorial r))
      ≤ (M1FactorialWords.mSumset F r).card := by
  classical
  have hbase := uniqueCleanWords_mSumset_card_lower_bound (F := F) (xCoord := xCoord)
    (r := r) hx_fiber
  have hS := sameAbscissaPairs_card_le (F := F) (xCoord := xCoord) (r := r)
    hF_sym hx_neg hx_fiber hr
  have hO := distinctAbscissaPairs_mul_factorial_sq_le_oddMult F xCoord r hF_sym hx_neg
  have hD : (M1FactorialWords.distinctAbscissaPairs F xCoord r).card ≤
      (oddMultZeroSumTuples F xCoord r).card /
        (Nat.factorial r * Nat.factorial r) :=
    (Nat.le_div_iff_mul_le
      (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r))).2 hO
  have hSD :
      (M1FactorialWords.sameAbscissaPairs F xCoord r).card +
          (M1FactorialWords.distinctAbscissaPairs F xCoord r).card
        ≤ r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) +
          (oddMultZeroSumTuples F xCoord r).card /
            (Nat.factorial r * Nat.factorial r) :=
    Nat.add_le_add hS hD
  have hsub :
      (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
          (r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) +
            (oddMultZeroSumTuples F xCoord r).card /
              (Nat.factorial r * Nat.factorial r))
        ≤ (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
          ((M1FactorialWords.sameAbscissaPairs F xCoord r).card +
            (M1FactorialWords.distinctAbscissaPairs F xCoord r).card) :=
    Nat.sub_le_sub_left hSD _
  exact ⟨le_trans hsub hbase.1, le_trans hsub hbase.2⟩


end EllipticCoverage.M1CleanTransfer
