-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

@[expose] public section

/-!
# Clean words on a symmetric subset of a finite abelian group

This file formalizes the finite-abelian-group combinatorics underlying the
*clean-word* `(r!)²` factorial and uniqueness transfer of the Elliptic
Interval Sums manuscript (Milestone 1A).

The ambient data are

* `G` a finite additive abelian group,
* `F : Finset G` a nonempty symmetric subset (`∀ x ∈ F, -x ∈ F`),
* an abstract abscissa `xCoord : G → α` with `xCoord (-P) = xCoord P` and
  fibers of size at most two on `F` (this abstracts the elliptic-curve
  `x`-coordinate cleanly).

An unordered word is a `Finset G`; it is *clean* when its abscissas are
pairwise distinct.  Its sum is the sum of its elements.  We prove

* the multiset (stars-and-bars) upper bound `|mF| ≤ choose (|F|+m-1) m`
  for the `m`-fold sumset (Proposition `prop:obstruction` finite-group core),
* card bounds for clean and non-clean words against the multiset count,
* the doubling-fiber bound `#{P ∈ F | 2 • P = c} ≤ |G[2]|`,
* the odd-multiplicity criterion for distinct abscissa sets,
* the `(r!)²` distinct-ordered-tuple injection for distinct clean words
  with equal sums,
* the abstract uniqueness/support transfer `|support| ≤ U + C + N`.
-/

namespace EllipticCoverage.M1FactorialWords

set_option linter.unusedSectionVars false

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {α : Type*} [DecidableEq α]

/-! ## Sums of words and the `m`-fold sumset -/

/-- The total of an unordered word (a `Finset` of group elements). -/
def wordSum (W : Finset G) : G := ∑ x ∈ W, x

@[simp] lemma wordSum_empty : wordSum (∅ : Finset G) = 0 := by simp [wordSum]

lemma wordSum_neg (W : Finset G) : wordSum (W.image Neg.neg) = -wordSum W := by
  simp only [wordSum]
  rw [Finset.sum_image]
  · simpa using (Finset.sum_neg_distrib (s := W) (f := fun x : G => x))
  · intro x _ y _ h
    simpa using h

lemma wordSum_union {W₁ W₂ : Finset G} (h : Disjoint W₁ W₂) :
    wordSum (W₁ ∪ W₂) = wordSum W₁ + wordSum W₂ := by
  simp [wordSum, Finset.sum_union h]

/-- The `m`-fold sumset `mF`, realized as the image of the size-`m`
multisets supported in `F` under their total. -/
def mSumset (F : Finset G) (m : ℕ) : Finset G :=
  (F.sym m).image (fun s : Sym G m => (s : Multiset G).sum)

lemma mem_mSumset {F : Finset G} {m : ℕ} {x : G} :
    x ∈ mSumset F m ↔ ∃ s ∈ F.sym m, (s : Multiset G).sum = x := by
  simp [mSumset]

/-- The number of size-`m` multisets supported in `F` is the stars-and-bars
number `choose (|F| + m - 1) m`. -/
theorem sym_card (F : Finset G) (m : ℕ) :
    (F.sym m).card = Nat.choose (F.card + m - 1) m := by
  classical
  let e : Sym ↥F m → Sym G m := fun s => Sym.map Subtype.val s
  have he : Function.Injective e := fun a b hab =>
    Sym.map_injective Subtype.val_injective m hab
  have himage : (Finset.univ : Finset (Sym ↥F m)).image e = F.sym m := by
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, -, rfl⟩
      rw [Finset.mem_sym_iff]
      intro a ha
      rw [Sym.mem_map] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact b.2
    · intro hs
      refine ⟨Sym.map (fun x : {a // a ∈ s} => ⟨x.1, ?_⟩) s.attach, mem_univ _, ?_⟩
      · exact (Finset.mem_sym_iff.1 hs) x.1 x.2
      · change Sym.map Subtype.val
          (Sym.map (fun x : {a // a ∈ s} => ⟨x.1, (Finset.mem_sym_iff.1 hs) x.1 x.2⟩)
            s.attach) = s
        rw [Sym.map_map]
        simpa using Sym.attach_map_coe s
  rw [← himage, Finset.card_image_of_injective _ he, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]

/-- **Multiset upper bound** (Proposition `prop:obstruction`, finite-group core):
the `m`-fold sumset has at most `choose (|F| + m - 1) m` elements. -/
theorem mSumset_card_le (F : Finset G) (m : ℕ) :
    (mSumset F m).card ≤ Nat.choose (F.card + m - 1) m := by
  calc
    (mSumset F m).card ≤ (F.sym m).card := Finset.card_image_le
    _ = Nat.choose (F.card + m - 1) m := sym_card F m

/-! ## Clean and non-clean words -/

/-- The clean unordered `r`-words: size-`r` sub-finsets of `F` whose
abscissas are pairwise distinct. -/
def cleanWords (F : Finset G) (xCoord : G → α) (r : ℕ) : Finset (Finset G) :=
  (F.powersetCard r).filter (fun W => Set.InjOn xCoord (W : Set G))

/-- The non-clean unordered `r`-words: clean words with a repeated abscissa. -/
def nonCleanWords (F : Finset G) (xCoord : G → α) (r : ℕ) : Finset (Finset G) :=
  (F.powersetCard r) \ cleanWords F xCoord r

@[simp] lemma mem_cleanWords {F : Finset G} {xCoord : G → α} {r : ℕ} {W : Finset G} :
    W ∈ cleanWords F xCoord r ↔ W ⊆ F ∧ W.card = r ∧ Set.InjOn xCoord (W : Set G) := by
  simp [cleanWords, Finset.mem_powersetCard, and_assoc]

lemma cleanWords_subset_powerset (F : Finset G) (xCoord : G → α) (r : ℕ) :
    cleanWords F xCoord r ⊆ F.powersetCard r := by
  intro W hW
  exact (mem_cleanWords.1 hW).1 |> fun h => by
    exact Finset.mem_powersetCard.2 ⟨h, (mem_cleanWords.1 hW).2.1⟩

lemma nonCleanWords_subset_powerset (F : Finset G) (xCoord : G → α) (r : ℕ) :
    nonCleanWords F xCoord r ⊆ F.powersetCard r := by
  intro W hW
  exact Finset.mem_sdiff.1 hW |>.1

/-- Every clean word is a size-`r` multiset supported in `F`, so the number of
clean words is at most the stars-and-bars count. -/
theorem cleanWords_card_le_multichoose (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (cleanWords F xCoord r).card ≤ Nat.choose (F.card + r - 1) r := by
  classical
  let g : {W // W ∈ cleanWords F xCoord r} → Sym G r := fun W =>
    ⟨W.1.val, by
      have h := (mem_cleanWords.1 W.2).2.1
      simpa using h⟩
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact Finset.val_injective (congrArg Subtype.val hab)
  have hmap : ∀ W : {W // W ∈ cleanWords F xCoord r}, g W ∈ F.sym r := by
    intro W
    rw [Finset.mem_sym_iff]
    intro a ha
    exact (mem_cleanWords.1 W.2).1 ha
  calc
    (cleanWords F xCoord r).card = (cleanWords F xCoord r).attach.card := by simp
    _ = ((cleanWords F xCoord r).attach.image g).card := by
      rw [Finset.card_image_of_injective _ hinj]
    _ ≤ (F.sym r).card := by
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨W, -, rfl⟩ := hy
      exact hmap W
    _ = Nat.choose (F.card + r - 1) r := sym_card F r

/-- Non-clean words are the complement of clean words inside all size-`r`
subsets of `F`. -/
theorem nonCleanWords_card_add_cleanWords_card (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (nonCleanWords F xCoord r).card + (cleanWords F xCoord r).card = (F.powersetCard r).card := by
  have hsub : cleanWords F xCoord r ⊆ F.powersetCard r := cleanWords_subset_powerset F xCoord r
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simpa [nonCleanWords, cleanWords] using h

/-! ## Doubling fibers and two-torsion -/

/-- The two-torsion subgroup `G[2]`, as a finset. -/
def twoTorsion (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter (fun g => (2 : ℕ) • g = 0)

/-- Every fiber of the doubling map on `F` has at most `|G[2]|` elements:
two points with the same double differ by an element of `G[2]`. -/
theorem doubling_fiber_card_le (F : Finset G) (c : G) :
    (F.filter (fun P => (2 : ℕ) • P = c)).card ≤ (twoTorsion G).card := by
  classical
  by_cases h : (F.filter (fun P => (2 : ℕ) • P = c)).Nonempty
  · obtain ⟨P₀, hP₀⟩ := h
    have hP₀' : (2 : ℕ) • P₀ = c := (Finset.mem_filter.1 hP₀).2
    let shift : G → G := fun P => P - P₀
    have hmaps : Set.MapsTo shift
        (↑(F.filter (fun P => (2 : ℕ) • P = c)) : Set G) (↑(twoTorsion G) : Set G) := by
      intro P hP
      have hP' : (2 : ℕ) • P = c := (Finset.mem_filter.1 hP).2
      simp only [Finset.mem_coe, twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [smul_sub, hP', hP₀', sub_self]
    have hinj : (↑(F.filter (fun P => (2 : ℕ) • P = c)) : Set G).InjOn shift := by
      intro P _ Q _ hPQ
      have h1 : P + (-P₀) = Q + (-P₀) := by
        simpa [shift, sub_eq_add_neg] using hPQ
      exact add_right_cancel h1
    exact Finset.card_le_card_of_injOn shift hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact Nat.zero_le _

/-- The abscissa-multiplicity of `a` in a word `W`. -/
def multiplicityAt (W : Finset G) (xCoord : G → α) (a : α) : ℕ :=
  (W.filter (fun P => xCoord P = a)).card

/-- A clean word meets an abscissa at most once. -/
lemma multiplicityAt_eq_one_of_mem_image {W : Finset G} {xCoord : G → α}
    (hinj : Set.InjOn xCoord (W : Set G)) {a : α} (ha : a ∈ W.image xCoord) :
    multiplicityAt W xCoord a = 1 := by
  obtain ⟨P, hP, hPa⟩ := Finset.mem_image.1 ha
  have hfilter : W.filter (fun Q => xCoord Q = a) = {P} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hQ, hQa⟩
      exact hinj hQ hP (by rw [hQa, hPa])
    · intro hQ
      subst hQ
      exact ⟨hP, hPa⟩
  simp [multiplicityAt, hfilter]

lemma multiplicityAt_eq_zero_of_not_mem_image {W : Finset G} {xCoord : G → α}
    {a : α} (ha : a ∉ W.image xCoord) : multiplicityAt W xCoord a = 0 := by
  rw [multiplicityAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP hPa
  exact ha (Finset.mem_image.2 ⟨P, hP, hPa⟩)

/-- **Odd-multiplicity criterion.** If two clean words have different
abscissa-images, then some abscissa occurs an odd number of times in their
union (multiset union). -/
theorem exists_odd_multiplicity_of_image_ne {W₁ W₂ : Finset G} {xCoord : G → α}
    (h₁ : Set.InjOn xCoord (W₁ : Set G)) (h₂ : Set.InjOn xCoord (W₂ : Set G))
    (hne : W₁.image xCoord ≠ W₂.image xCoord) :
    ∃ a : α, Odd (multiplicityAt W₁ xCoord a + multiplicityAt W₂ xCoord a) := by
  classical
  by_cases hsub : W₁.image xCoord ⊆ W₂.image xCoord
  · have hnsub : ¬ W₂.image xCoord ⊆ W₁.image xCoord := by
      intro hcon
      exact hne (Finset.Subset.antisymm hsub hcon)
    obtain ⟨a, ha₂, ha₁⟩ := Finset.not_subset.1 hnsub
    refine ⟨a, ?_⟩
    rw [multiplicityAt_eq_zero_of_not_mem_image ha₁,
      multiplicityAt_eq_one_of_mem_image h₂ ha₂]
    exact odd_one
  · obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.1 hsub
    refine ⟨a, ?_⟩
    rw [multiplicityAt_eq_one_of_mem_image h₁ ha₁,
      multiplicityAt_eq_zero_of_not_mem_image ha₂]
    exact odd_one

/-! ## The `(r!)²` enumeration injection -/

/-- The `r!` distinct orderings of a word `W` of size `r`, as tuples. -/
noncomputable def enumTuple (W : Finset G) (r : ℕ) : Finset (Fin r → G) :=
  (Finset.univ : Finset (Fin r ≃ ↥W)).image (fun e i => (e i : G))

lemma enumTuple_card {W : Finset G} {r : ℕ} (h : W.card = r) :
    (enumTuple W r).card = Nat.factorial r := by
  classical
  have hinj : Function.Injective (fun e : Fin r ≃ ↥W => fun i => (e i : G)) := by
    intro e₁ e₂ hf
    ext i
    exact congrFun hf i
  rw [enumTuple, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcardW : Fintype.card ↥W = r := by
    rw [Fintype.card_coe]
    exact h
  have e₀ : Fin r ≃ ↥W := Fintype.equivOfCardEq (by simp [Fintype.card_fin, hcardW])
  have hc := Fintype.card_equiv e₀
  simpa [Fintype.card_fin] using hc

lemma enumTuple_sum {W : Finset G} {r : ℕ} {f : Fin r → G}
    (hf : f ∈ enumTuple W r) : ∑ i, f i = wordSum W := by
  classical
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hf
  rw [wordSum, ← Finset.sum_coe_sort W (fun x : G => x)]
  exact e.sum_comp (fun x : ↥W => (x : G))

/-- A signed pair of orderings: `r` positive points enumerated from `W₁` and
`r` negated points enumerated from `W₂`.  It has `(r!)²` elements. -/
noncomputable def signedPairs (W₁ W₂ : Finset G) (r : ℕ) :
    Finset ((Fin r → G) × (Fin r → G)) :=
  (enumTuple W₁ r).product ((enumTuple W₂ r).image (fun f i => -f i))

theorem signedPairs_card {W₁ W₂ : Finset G} {r : ℕ}
    (h₁ : W₁.card = r) (h₂ : W₂.card = r) :
    (signedPairs W₁ W₂ r).card = Nat.factorial r * Nat.factorial r := by
  classical
  rw [signedPairs, Finset.product_eq_sprod, Finset.card_product]
  have himg : ((enumTuple W₂ r).image (fun f i => -f i)).card = (enumTuple W₂ r).card := by
    rw [Finset.card_image_of_injective]
    intro f g hfg
    funext i
    simpa using congrFun hfg i
  rw [enumTuple_card h₁, himg, enumTuple_card h₂]

/-- Every signed pair from equal-sum words is a zero-sum signed relation. -/
theorem signedPairs_sum_zero {W₁ W₂ : Finset G} {r : ℕ}
    (hsum : wordSum W₁ = wordSum W₂) {f g : Fin r → G}
    (hf : (f, g) ∈ signedPairs W₁ W₂ r) : ∑ i, f i + ∑ i, g i = 0 := by
  classical
  obtain ⟨hf₁, hg⟩ := Finset.mem_product.1 hf
  obtain ⟨g₀, hg₀, hgeq⟩ := Finset.mem_image.1 hg
  have hfsum : ∑ i, f i = wordSum W₁ := enumTuple_sum hf₁
  have hgsum : ∑ i, g i = -wordSum W₂ := by
    have hgeq' : g = fun i => -g₀ i := hgeq.symm
    rw [hgeq']
    simp only
    rw [Finset.sum_neg_distrib, enumTuple_sum hg₀]
  rw [hfsum, hgsum, hsum, add_neg_cancel]

/-- A pair of distinct clean words with the same sum. -/
def collisionPairs (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Finset G × Finset G) :=
  ((cleanWords F xCoord r).product (cleanWords F xCoord r)).filter
    (fun p => p.1 ≠ p.2 ∧ wordSum p.1 = wordSum p.2)

/-- Collision pairs whose two words have the same abscissa-image. -/
def sameAbscissaPairs (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Finset G × Finset G) :=
  (collisionPairs F xCoord r).filter (fun p => p.1.image xCoord = p.2.image xCoord)

/-- Collision pairs whose two words have different abscissa-images. -/
def distinctAbscissaPairs (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Finset G × Finset G) :=
  (collisionPairs F xCoord r).filter (fun p => p.1.image xCoord ≠ p.2.image xCoord)

/-- Clean words that collide with another clean word of the same sum. -/
def collidingCleanWords (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Finset G) :=
  (cleanWords F xCoord r).filter
    (fun W => ∃ W' ∈ cleanWords F xCoord r, W ≠ W' ∧ wordSum W = wordSum W')

/-- Clean words that are the unique clean word with their sum. -/
def uniqueCleanWords (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Finset G) :=
  cleanWords F xCoord r \ collidingCleanWords F xCoord r

lemma collidingCleanWords_card_le_collisionPairs (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (collidingCleanWords F xCoord r).card ≤ (collisionPairs F xCoord r).card := by
  classical
  have hsubset : collidingCleanWords F xCoord r ⊆
      (collisionPairs F xCoord r).image Prod.fst := by
    intro W hW
    rw [collidingCleanWords, Finset.mem_filter] at hW
    obtain ⟨hWclean, W', hW'clean, hne, hsum⟩ := hW
    refine Finset.mem_image.2 ⟨(W, W'), ?_, rfl⟩
    rw [collisionPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨hWclean, hW'clean⟩, hne, hsum⟩
  calc
    (collidingCleanWords F xCoord r).card
        ≤ ((collisionPairs F xCoord r).image Prod.fst).card := Finset.card_le_card hsubset
    _ ≤ (collisionPairs F xCoord r).card := Finset.card_image_le

lemma collisionPairs_card_le_same_add_distinct (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (collisionPairs F xCoord r).card ≤
      (sameAbscissaPairs F xCoord r).card + (distinctAbscissaPairs F xCoord r).card := by
  classical
  have hpart : sameAbscissaPairs F xCoord r ∪ distinctAbscissaPairs F xCoord r =
      collisionPairs F xCoord r := by
    rw [sameAbscissaPairs, distinctAbscissaPairs]
    exact Finset.filter_union_filter_not_eq _ _
  rw [← hpart]
  exact Finset.card_union_le _ _

/-- **Uniqueness and support transfer.**  The number of unique clean `r`-words
is at least the number of clean words minus the number of same-abscissa and
distinct-abscissa collision pairs.  This is the finite combinatorial content of
`|C| ≥ U + N + |B|`-type transfer statements. -/
theorem uniqueCleanWords_card_lower_bound (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (cleanWords F xCoord r).card -
        ((sameAbscissaPairs F xCoord r).card + (distinctAbscissaPairs F xCoord r).card)
      ≤ (uniqueCleanWords F xCoord r).card := by
  classical
  have hsub : collidingCleanWords F xCoord r ⊆ cleanWords F xCoord r :=
    Finset.filter_subset _ _
  have hcard : (uniqueCleanWords F xCoord r).card =
      (cleanWords F xCoord r).card - (collidingCleanWords F xCoord r).card := by
    rw [uniqueCleanWords, Finset.card_sdiff_of_subset hsub]
  have hcoll : (collidingCleanWords F xCoord r).card ≤
      (sameAbscissaPairs F xCoord r).card + (distinctAbscissaPairs F xCoord r).card :=
    le_trans (collidingCleanWords_card_le_collisionPairs F xCoord r)
      (collisionPairs_card_le_same_add_distinct F xCoord r)
  rw [hcard]
  omega

/-- The signed-pair odd-multiplicity output: distinct-abscissa clean collisions
produce an odd abscissa multiplicity in the union of the two abscissa-multisets. -/
theorem distinctAbscissaCollision_odd_multiplicity {W₁ W₂ : Finset G} {xCoord : G → α}
    (h₁ : Set.InjOn xCoord (W₁ : Set G)) (h₂ : Set.InjOn xCoord (W₂ : Set G))
    (hne : W₁.image xCoord ≠ W₂.image xCoord) :
    ∃ a : α, Odd (multiplicityAt W₁ xCoord a + multiplicityAt W₂ xCoord a) :=
  exists_odd_multiplicity_of_image_ne h₁ h₂ hne

end EllipticCoverage.M1FactorialWords
