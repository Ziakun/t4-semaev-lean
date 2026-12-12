-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.M4Core.Asymptotics
public import EllipticCoverage.M1CleanTransfer.WordTransfer
public import EllipticCoverage.M1FactorialWords.CleanWords
public import EllipticCoverage.M3DensityAssembly.FactorialAndExtraTheorems
public import EllipticCoverage.M3DensityAssembly.DyadicBlockSum
public import EllipticCoverage.M3Final.SizeChebyshevClose

@[expose] public section

/-!
# Concrete dyadic collisions and factorial density (Milestone 4, Wave 4C-3)

This file bridges the `M1CleanTransfer` clean-word factorial bounds to the
concrete dyadic averaging estimate `prop_dyadic_oddMult_of_nonpaired` of
`M4Energy.ConcreteDyadicEnergy`.

The main combinatorial content is the passage from *unique clean words*
(unique among clean words for their sum) to *globally unique unordered
multisets*: every failure of global uniqueness for a unique clean word
must be witnessed by a non-clean multiset.  Dividing the resulting count
lower bound by `|F.sym r|` (resp. by `|mSumset F r|`) gives the word-level
(resp. target-level) uniqueness fraction.

The dyadic Markov transfer turns any uniform bound on the *normalized*
averaged odd-multiplicity count into a bound on the fraction of bad primes,
at threshold the square root of the averaged bound.
-/

namespace EllipticCoverage.M4Collisions

open Finset Filter Topology

attribute [local instance] Classical.propDecidable

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {α : Type*} [DecidableEq α]

/-! ## Unordered multisets and clean-word embeddings -/

/-- The canonical size-`r` unordered multiset attached to a clean word, with a
default value outside the clean words (which we never use). -/
noncomputable def cleanSymOf (F : Finset G) (xCoord : G → α) (r : ℕ)
    (W : Finset G) : Sym G r :=
  if h : W ∈ M1FactorialWords.cleanWords F xCoord r then
    ⟨W.val, (M1FactorialWords.mem_cleanWords.1 h).2.1⟩
  else ⟨Multiset.replicate r (0 : G), by simp⟩

@[simp] lemma cleanSymOf_of_mem {F : Finset G} {xCoord : G → α} {r : ℕ}
    {W : Finset G} (h : W ∈ M1FactorialWords.cleanWords F xCoord r) :
    cleanSymOf F xCoord r W =
      ⟨W.val, (M1FactorialWords.mem_cleanWords.1 h).2.1⟩ := by
  apply Sym.ext
  simp [cleanSymOf, h]

lemma cleanSymOf_apply_coe {F : Finset G} {xCoord : G → α} {r : ℕ}
    {W : Finset G} (h : W ∈ M1FactorialWords.cleanWords F xCoord r) :
    (cleanSymOf F xCoord r W : Multiset G) = W.val := by
  rw [cleanSymOf_of_mem h]
  rfl

lemma cleanSymOf_mem_sym {F : Finset G} {xCoord : G → α} {r : ℕ}
    {W : Finset G} (h : W ∈ M1FactorialWords.cleanWords F xCoord r) :
    cleanSymOf F xCoord r W ∈ F.sym r := by
  rw [Finset.mem_sym_iff]
  intro a ha
  have ha' : a ∈ W.val := by
    rw [← cleanSymOf_apply_coe h]
    exact Sym.mem_coe.2 ha
  exact (M1FactorialWords.mem_cleanWords.1 h).1 ha'

/-- The image of the clean words in `F.sym r`. -/
noncomputable def cleanSym (F : Finset G) (xCoord : G → α) (r : ℕ) :
    Finset (Sym G r) :=
  (M1FactorialWords.cleanWords F xCoord r).attach.image
    (fun W => cleanSymOf F xCoord r W.1)

lemma mem_cleanSym_iff {F : Finset G} {xCoord : G → α} {r : ℕ} {s : Sym G r} :
    s ∈ cleanSym F xCoord r ↔
      ∃ W ∈ M1FactorialWords.cleanWords F xCoord r,
        cleanSymOf F xCoord r W = s := by
  classical
  rw [cleanSym, Finset.mem_image]
  constructor
  · rintro ⟨W, -, rfl⟩
    exact ⟨W.1, W.2, rfl⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨⟨W, hW⟩, Finset.mem_attach _ _, rfl⟩

lemma cleanSym_card (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (cleanSym F xCoord r).card =
      (M1FactorialWords.cleanWords F xCoord r).card := by
  classical
  have hinj : Function.Injective
      (fun W : {W // W ∈ M1FactorialWords.cleanWords F xCoord r} =>
        cleanSymOf F xCoord r W.1) := by
    intro a b hab
    apply Subtype.ext
    have h : (cleanSymOf F xCoord r a.1 : Multiset G) =
        (cleanSymOf F xCoord r b.1 : Multiset G) :=
      congrArg (fun s : Sym G r => (s : Multiset G)) hab
    rw [cleanSymOf_apply_coe a.2, cleanSymOf_apply_coe b.2] at h
    exact Finset.val_injective h
  rw [cleanSym, Finset.card_image_of_injective _ hinj]
  simp

/-- The multisets whose sum has exactly one representation in `F.sym r`. -/
noncomputable def globallyUniqueMultisets (F : Finset G) (r : ℕ) :
    Finset (Sym G r) :=
  (F.sym r).filter fun s : Sym G r =>
    ((F.sym r).filter fun t : Sym G r =>
      (t : Multiset G).sum = (s : Multiset G).sum).card = 1

omit [Fintype G] in
lemma uniqueWordFraction_eq (F : Finset G) (r : ℕ) :
    M4Core.uniqueWordFraction F r =
      ((globallyUniqueMultisets F r).card : ℝ) / ((F.sym r).card : ℝ) := by
  unfold M4Core.uniqueWordFraction globallyUniqueMultisets
  rfl

/-- The multiset-target analogue of `M4Core.uniqueTargetFraction`: the fraction
of elements of `mSumset F r` with exactly one unordered multiset
representation.  (This is the target-level quantity in the manuscript; note
that `M4Core.uniqueTargetFraction` instead counts *ordered* representations.) -/
noncomputable def uniqueMultisetTargetFraction (F : Finset G) (r : ℕ) : ℝ :=
  ((globallyUniqueMultisets F r).card : ℝ) /
    ((M1FactorialWords.mSumset F r).card : ℝ)

/-! ## Global uniqueness of unique clean words -/

/-- A globally non-unique unique clean word admits a non-clean partner with the
same sum. -/
lemma exists_nonclean_partner {F : Finset G} {xCoord : G → α} {r : ℕ}
    {W : Finset G} (hW : W ∈ M1FactorialWords.uniqueCleanWords F xCoord r)
    (hnot : cleanSymOf F xCoord r W ∉ globallyUniqueMultisets F r) :
    ∃ t ∈ F.sym r,
      t ≠ cleanSymOf F xCoord r W ∧
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum ∧
      t ∉ cleanSym F xCoord r := by
  classical
  have hWclean : W ∈ M1FactorialWords.cleanWords F xCoord r :=
    (Finset.mem_sdiff.1 hW).1
  have hWnot : W ∉ M1FactorialWords.collidingCleanWords F xCoord r :=
    (Finset.mem_sdiff.1 hW).2
  have hsym := cleanSymOf_mem_sym hWclean
  have hmem : cleanSymOf F xCoord r W ∈
      (F.sym r).filter (fun t : Sym G r =>
        (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum) := by
    simp only [Finset.mem_filter]
    exact ⟨hsym, by simp⟩
  have hcardne : ((F.sym r).filter (fun t : Sym G r =>
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum)).card ≠ 1 := by
    intro hc
    exact hnot (by
      simp only [globallyUniqueMultisets, Finset.mem_filter]
      exact ⟨hsym, hc⟩)
  have hcardpos : 0 < ((F.sym r).filter (fun t : Sym G r =>
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum)).card :=
    Finset.card_pos.2 ⟨_, hmem⟩
  have hcard2 : 1 < ((F.sym r).filter (fun t : Sym G r =>
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum)).card := by
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard2
  have hchoose : ∃ t ∈ F.sym r,
      t ≠ cleanSymOf F xCoord r W ∧
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum := by
    by_cases hne : a ≠ cleanSymOf F xCoord r W
    · exact ⟨a, (Finset.mem_filter.1 ha).1, hne, (Finset.mem_filter.1 ha).2⟩
    · exact ⟨b, (Finset.mem_filter.1 hb).1, by
        intro hEq
        exact hab (by rw [show a = cleanSymOf F xCoord r W from not_not.1 hne, hEq]),
        (Finset.mem_filter.1 hb).2⟩
  obtain ⟨t, htsym, htne, htsum⟩ := hchoose
  refine ⟨t, htsym, htne, htsum, ?_⟩
  intro htclean
  obtain ⟨W', hW'clean, hW'eq⟩ := mem_cleanSym_iff.1 htclean
  have htval : (t : Multiset G) = W'.val := by
    rw [← hW'eq, cleanSymOf_apply_coe hW'clean]
  have hsumW : M1FactorialWords.wordSum W =
      M1FactorialWords.wordSum W' := by
    have h1 : (t : Multiset G).sum = M1FactorialWords.wordSum W := by
      rw [htsum, cleanSymOf_apply_coe hWclean, M1FactorialWords.wordSum]
      simp
    rw [← h1, htval, M1FactorialWords.wordSum]
    simp
  have hW'eqW : W' = W := by
    by_contra hne
    exact hWnot (Finset.mem_filter.2
      ⟨hWclean, ⟨W', hW'clean, Ne.symm hne, hsumW⟩⟩)
  have ht_eq : (t : Multiset G) = (cleanSymOf F xCoord r W : Multiset G) := by
    rw [htval, hW'eqW, cleanSymOf_apply_coe hWclean]
  exact htne (Subtype.ext ht_eq)

/-- **Combinatorial global-uniqueness transfer.**  The number of globally
unique unordered multisets is at least the number of unique clean words minus
the number of non-clean multisets. -/
theorem uniqueCleanWords_sub_nonclean_le_globallyUnique
    (F : Finset G) (xCoord : G → α) (r : ℕ) :
    (M1FactorialWords.uniqueCleanWords F xCoord r).card -
        ((F.sym r).card -
          (M1FactorialWords.cleanWords F xCoord r).card)
      ≤ (globallyUniqueMultisets F r).card := by
  classical
  let U := M1FactorialWords.uniqueCleanWords F xCoord r
  let good : Finset (Finset G) :=
    U.filter (fun W => cleanSymOf F xCoord r W ∈ globallyUniqueMultisets F r)
  let bad : Finset (Finset G) :=
    U.filter (fun W => cleanSymOf F xCoord r W ∉ globallyUniqueMultisets F r)
  let Y : Finset (Sym G r) := (F.sym r) \ cleanSym F xCoord r
  have hexists : ∀ W, W ∈ bad → ∃ t ∈ F.sym r,
      t ≠ cleanSymOf F xCoord r W ∧
      (t : Multiset G).sum = (cleanSymOf F xCoord r W : Multiset G).sum ∧
      t ∉ cleanSym F xCoord r := fun W hW =>
    exists_nonclean_partner (F := F) (xCoord := xCoord) (r := r)
      (Finset.mem_filter.1 hW).1 (Finset.mem_filter.1 hW).2
  let partner : Finset G → Sym G r := fun W =>
    if h : W ∈ bad then Classical.choose (hexists W h) else cleanSymOf F xCoord r W
  have hpartner_eq : ∀ W (hW : W ∈ bad), partner W = Classical.choose (hexists W hW) := by
    intro W hW
    simp only [partner]
    exact dite_eq_left hW
  have hpartner_mem : Set.MapsTo partner (↑bad : Set (Finset G))
      (↑Y : Set (Sym G r)) := by
    intro W hW
    have hspec := Classical.choose_spec (hexists W hW)
    rw [hpartner_eq W hW]
    simp only [Y, Finset.mem_coe, Finset.mem_sdiff]
    exact ⟨hspec.1, hspec.2.2.2⟩
  have hpartner_inj : (↑bad : Set (Finset G)).InjOn partner := by
    intro W₁ hW₁ W₂ hW₂ hEq
    have hspec₁ := Classical.choose_spec (hexists W₁ hW₁)
    have hspec₂ := Classical.choose_spec (hexists W₂ hW₂)
    have hsum₁ : (partner W₁ : Multiset G).sum =
        M1FactorialWords.wordSum W₁ := by
      rw [hpartner_eq W₁ hW₁, hspec₁.2.2.1]
      rw [cleanSymOf_apply_coe (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hW₁).1).1, M1FactorialWords.wordSum]
      simp
    have hsum₂ : (partner W₂ : Multiset G).sum =
        M1FactorialWords.wordSum W₂ := by
      rw [hpartner_eq W₂ hW₂, hspec₂.2.2.1]
      rw [cleanSymOf_apply_coe (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hW₂).1).1, M1FactorialWords.wordSum]
      simp
    rw [hEq] at hsum₁
    have hword : M1FactorialWords.wordSum W₁ = M1FactorialWords.wordSum W₂ := by
      rw [← hsum₁, ← hsum₂]
    exact M1CleanTransfer.wordSum_injOn_uniqueCleanWords F xCoord r
      (Finset.mem_filter.1 hW₁).1 (Finset.mem_filter.1 hW₂).1 hword
  have hbad_card : bad.card ≤ Y.card :=
    Finset.card_le_card_of_injOn partner hpartner_mem hpartner_inj
  have hY_card : Y.card = (F.sym r).card -
      (M1FactorialWords.cleanWords F xCoord r).card := by
    have hsub : cleanSym F xCoord r ⊆ F.sym r := by
      intro s hs
      obtain ⟨W, hW, rfl⟩ := mem_cleanSym_iff.1 hs
      exact cleanSymOf_mem_sym hW
    dsimp only [Y]
    rw [Finset.card_sdiff_of_subset hsub, cleanSym_card]
  have hgood_inj : (↑good : Set (Finset G)).InjOn
      (fun W => cleanSymOf F xCoord r W) := by
    intro W₁ hW₁ W₂ hW₂ hEq
    have h1 : (cleanSymOf F xCoord r W₁ : Multiset G) =
        (cleanSymOf F xCoord r W₂ : Multiset G) :=
      congrArg (fun s : Sym G r => (s : Multiset G)) hEq
    rw [cleanSymOf_apply_coe (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hW₁).1).1,
      cleanSymOf_apply_coe (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hW₂).1).1] at h1
    exact Finset.val_injective h1
  have hgood_map : Set.MapsTo (fun W => cleanSymOf F xCoord r W)
      (↑good : Set (Finset G)) (↑(globallyUniqueMultisets F r) : Set (Sym G r)) := by
    intro W hW
    exact (Finset.mem_filter.1 hW).2
  have hgood_card : good.card ≤ (globallyUniqueMultisets F r).card :=
    Finset.card_le_card_of_injOn _ hgood_map hgood_inj
  have hsplit : U.card = good.card + bad.card := by
    simp only [good, bad]
    rw [Finset.card_filter_add_card_filter_not]
  have hU_le : U.card ≤ (globallyUniqueMultisets F r).card +
      ((F.sym r).card - (M1FactorialWords.cleanWords F xCoord r).card) := by
    rw [hsplit]
    calc good.card + bad.card
        ≤ (globallyUniqueMultisets F r).card + Y.card :=
          Nat.add_le_add hgood_card hbad_card
      _ = (globallyUniqueMultisets F r).card +
          ((F.sym r).card - (M1FactorialWords.cleanWords F xCoord r).card) := by
            rw [hY_card]
  change U.card - ((F.sym r).card -
      (M1FactorialWords.cleanWords F xCoord r).card) ≤
    (globallyUniqueMultisets F r).card
  omega

/-! ## The word- and target-level lower bounds -/

/-- The explicit `M1CleanTransfer` lower bound. -/
noncomputable def explicitCleanCount (F : Finset G) (xCoord : G → α) (r : ℕ) : ℕ :=
  (F.card ^ r - r * r * F.card ^ (r - 1)) / Nat.factorial r -
    (r * 2 ^ r * (M1FactorialWords.twoTorsion G).card * F.card ^ (r - 1) +
      (M1CleanTransfer.oddMultZeroSumTuples F xCoord r).card /
        (Nat.factorial r * Nat.factorial r))

/-- The number of non-clean multisets, i.e. the complement of the clean
multisets inside `F.sym r`. -/
noncomputable def nonCleanMultisetCount (F : Finset G) (xCoord : G → α) (r : ℕ) : ℕ :=
  (F.sym r).card - (M1FactorialWords.cleanWords F xCoord r).card

/-- **Target 1.**  The explicit clean-word count, minus the number of
non-clean multisets, lower-bounds both the word-level uniqueness fraction and
the multiset-target-level uniqueness fraction. -/
theorem unique_word_and_target_counts_ge
    (F : Finset G) (xCoord : G → α) (r : ℕ)
    (hF_sym : ∀ P ∈ F, -P ∈ F)
    (hx_neg : ∀ P : G, xCoord (-P) = xCoord P)
    (hx_fiber : ∀ a : α, (F.filter (fun X => xCoord X = a)).card ≤ 2)
    (hr : 1 ≤ r) :
    let N := nonCleanMultisetCount F xCoord r
    let L := explicitCleanCount F xCoord r
    ((L - N : ℕ) : ℝ) / ((F.sym r).card : ℝ) ≤
        M4Core.uniqueWordFraction F r ∧
    ((L - N : ℕ) : ℝ) / ((M1FactorialWords.mSumset F r).card : ℝ) ≤
        uniqueMultisetTargetFraction F r := by
  classical
  obtain ⟨hU, hM⟩ :=
    M1CleanTransfer.uniqueCleanWords_mSumset_card_lower_bound_explicit
      (F := F) (xCoord := xCoord) (r := r) hF_sym hx_neg hx_fiber hr
  have hglob := uniqueCleanWords_sub_nonclean_le_globallyUnique F xCoord r
  have hN_eq : nonCleanMultisetCount F xCoord r =
      (F.sym r).card - (M1FactorialWords.cleanWords F xCoord r).card := rfl
  have hchain : (explicitCleanCount F xCoord r -
      nonCleanMultisetCount F xCoord r) ≤
      (globallyUniqueMultisets F r).card := by
    have hsub := Nat.sub_le_sub_right hU (nonCleanMultisetCount F xCoord r)
    rw [hN_eq] at hsub
    exact le_trans hsub hglob
  have hglob_le_sym : (globallyUniqueMultisets F r).card ≤ (F.sym r).card := by
    unfold globallyUniqueMultisets
    exact Finset.card_filter_le _ _
  have hfracWord : ((explicitCleanCount F xCoord r -
        nonCleanMultisetCount F xCoord r : ℕ) : ℝ) /
        ((F.sym r).card : ℝ) ≤
      M4Core.uniqueWordFraction F r := by
    rw [uniqueWordFraction_eq]
    by_cases hden : (F.sym r).card = 0
    · simp [hden]
    · have hdenpos : (0 : ℝ) < (F.sym r).card := by
        exact_mod_cast Nat.pos_of_ne_zero hden
      have hcast : ((explicitCleanCount F xCoord r -
            nonCleanMultisetCount F xCoord r : ℕ) : ℝ) ≤
          (globallyUniqueMultisets F r).card := by exact_mod_cast hchain
      have hcast2 : ((globallyUniqueMultisets F r).card : ℝ) ≤
          (F.sym r).card := by exact_mod_cast hglob_le_sym
      exact div_le_div_of_nonneg_right hcast (le_of_lt hdenpos)
  have hglob_le_ms : (globallyUniqueMultisets F r).card ≤
      (M1FactorialWords.mSumset F r).card := by
    have hinj : Set.InjOn (fun s : Sym G r => (s : Multiset G).sum)
        (↑(globallyUniqueMultisets F r) : Set (Sym G r)) := by
      intro s hs t ht hst
      by_contra hne
      have hs' := (Finset.mem_filter.1 hs).2
      have : s ∈ (F.sym r).filter (fun u : Sym G r =>
          (u : Multiset G).sum = (s : Multiset G).sum) := by
        simp only [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.1 hs).1, by simp⟩
      have ht' : t ∈ (F.sym r).filter (fun u : Sym G r =>
          (u : Multiset G).sum = (s : Multiset G).sum) := by
        simp only [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.1 ht).1, hst.symm⟩
      have hcard1 : ((F.sym r).filter (fun u : Sym G r =>
          (u : Multiset G).sum = (s : Multiset G).sum)).card = 1 := hs'
      have h2 : 1 < ((F.sym r).filter (fun u : Sym G r =>
          (u : Multiset G).sum = (s : Multiset G).sum)).card :=
        Finset.one_lt_card.2 ⟨s, this, t, ht', hne⟩
      omega
    have hmap : Set.MapsTo (fun s : Sym G r => (s : Multiset G).sum)
        (↑(globallyUniqueMultisets F r) : Set (Sym G r))
        (↑(M1FactorialWords.mSumset F r) : Set G) := by
      intro s hs
      have hsym := (Finset.mem_filter.1 hs).1
      exact M1FactorialWords.mem_mSumset.2 ⟨s, ⟨hsym, rfl⟩⟩
    exact Finset.card_le_card_of_injOn _ hmap hinj
  have hfracTgt : ((explicitCleanCount F xCoord r -
        nonCleanMultisetCount F xCoord r : ℕ) : ℝ) /
        ((M1FactorialWords.mSumset F r).card : ℝ) ≤
      uniqueMultisetTargetFraction F r := by
    unfold uniqueMultisetTargetFraction
    by_cases hden : (M1FactorialWords.mSumset F r).card = 0
    · simp [hden]
    · have hdenpos : (0 : ℝ) < (M1FactorialWords.mSumset F r).card := by
        exact_mod_cast Nat.pos_of_ne_zero hden
      have hcast : ((explicitCleanCount F xCoord r -
            nonCleanMultisetCount F xCoord r : ℕ) : ℝ) ≤
          (globallyUniqueMultisets F r).card := by exact_mod_cast hchain
      exact div_le_div_of_nonneg_right hcast (le_of_lt hdenpos)
  exact ⟨hfracWord, hfracTgt⟩

/-! ## Markov transfer for the factorial tail -/

/-- **Pointwise Markov step.**  If the average of `N` over a finite index set `s`
is at most `δ`, then at most a `√δ`-fraction of the indices have `N` exceeding
`√δ`. -/
theorem badFraction_le_sqrt_delta
    {ι : Type*} (s : Finset ι) (N : ι → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (havg : (1 / (s.card : ℝ)) * ∑ i ∈ s.attach, (N i : ℝ) ≤ δ) :
    ((s.filter (fun i => Real.sqrt δ < (N i : ℝ))).card : ℝ) /
        (s.card : ℝ) ≤ Real.sqrt δ := by
  classical
  set bad : Finset ι := s.filter (fun i => Real.sqrt δ < (N i : ℝ)) with hbad
  have hsqrtpos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hδnonneg : 0 ≤ δ := le_of_lt hδ
  by_cases hcard : s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.1 hcard
    simp [hs, hbad]
  · have hcardpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hcancel : (1 / (s.card : ℝ)) * (s.card : ℝ) = 1 := by
      field_simp [ne_of_gt hcardpos]
    have hprod : ((1 / (s.card : ℝ)) * ∑ i ∈ s.attach, (N i : ℝ)) *
        (s.card : ℝ) = ∑ i ∈ s.attach, (N i : ℝ) := by
      rw [mul_assoc,
        mul_comm (∑ i ∈ s.attach, (N i : ℝ)) (s.card : ℝ),
        ← mul_assoc, hcancel, one_mul]
    have hsum_le : ∑ i ∈ s.attach, (N i : ℝ) ≤ δ * (s.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right havg (le_of_lt hcardpos)
      rwa [hprod] at h
    have hbad_sum : (bad.card : ℝ) ≤
        (1 / Real.sqrt δ) * ∑ i ∈ s.attach, (N i : ℝ) := by
      have hpt : ∀ i ∈ bad, (1 : ℝ) ≤ (N i : ℝ) / Real.sqrt δ := by
        intro i hi
        have hi' : Real.sqrt δ < (N i : ℝ) := (Finset.mem_filter.1 hi).2
        rw [le_div_iff₀ hsqrtpos]
        simpa using hi'.le
      calc (bad.card : ℝ) = ∑ i ∈ bad, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ bad, (N i : ℝ) / Real.sqrt δ := Finset.sum_le_sum hpt
        _ = (1 / Real.sqrt δ) * ∑ i ∈ bad, (N i : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ (1 / Real.sqrt δ) * ∑ i ∈ s, (N i : ℝ) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun i _ _ => by positivity)) (by positivity)
        _ = (1 / Real.sqrt δ) * ∑ i ∈ s.attach, (N i : ℝ) := by
            congr 1
            exact (Finset.sum_attach s (fun i => (N i : ℝ))).symm
    have hbad_bound : (bad.card : ℝ) ≤ Real.sqrt δ * (s.card : ℝ) := by
      calc (bad.card : ℝ) ≤
          (1 / Real.sqrt δ) * ∑ i ∈ s.attach, (N i : ℝ) := hbad_sum
        _ ≤ (1 / Real.sqrt δ) * (δ * (s.card : ℝ)) := by gcongr
        _ = Real.sqrt δ * (s.card : ℝ) := by
            rw [show (1 / Real.sqrt δ) * (δ * (s.card : ℝ)) =
                (δ / Real.sqrt δ) * (s.card : ℝ) by ring,
              Real.div_sqrt]
    rw [div_le_iff₀ hcardpos]
    exact hbad_bound

/-- **Sequence form of the Markov transfer.**  A uniform average bound `δ k`
on the collision count over the good primes of the `k`-th block, together with
`√(δ k) → 0`, forces the bad-prime fraction to tend to zero. -/
theorem tendsto_bad_fraction_of_markov
    (GoodP : ℕ → Finset ℕ) (N : ℕ → ℕ → ℕ) (δ : ℕ → ℝ)
    (hδpos : ∀ k, 0 < δ k)
    (havg : ∀ k, (1 / ((GoodP k).card : ℝ)) *
        ∑ p ∈ (GoodP k).attach, (N k p : ℝ) ≤ δ k)
    (hδ0 : Tendsto (fun k => Real.sqrt (δ k)) atTop (𝓝 0)) :
    Tendsto (fun k => (((GoodP k).filter
          (fun p => Real.sqrt (δ k) < (N k p : ℝ))).card : ℝ) /
        ((GoodP k).card : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hδ0
  · positivity
  · exact badFraction_le_sqrt_delta (GoodP k) (N k) (δ k) (hδpos k) (havg k)

/-- The good primes in the dyadic block at scale `k` (`P = 2^k`). -/
noncomputable def dyadicGoodPrimes (A B : ℤ) (k : ℕ) : Finset ℕ := by
  classical
  exact (M3Final.dyadicBlock (2 ^ k)).filter
    (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))

/-- **Target 2 (factorial tail).**  For orders `m k` in the factorial-tail
regime `2 ≤ m k ≤ K log log(2 · 2^k)` with `m! ≥ v · 16^m · log(2^k)`, the
fraction of good primes in the dyadic block at scale `k` whose collision count
`N k p` exceeds the Markov threshold `√(δ k)` tends to zero, provided the
averaged collision bound `hAvg` (the conclusion of
`prop_dyadic_oddMult_of_nonpaired`, instantiated at the concrete point abscissa
map) and `√(δ k) → 0` (the geometric-tail input). -/
theorem dyadic_factorial_tail_bad_fraction
    (A B : ℤ) (C_E : ℝ) (K : ℝ) (m : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (δ : ℕ → ℝ)
    (_hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (_hC_E : 1 ≤ C_E)
    (_hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (_hregime : ∀ k, 2 ≤ m k ∧
      (m k : ℝ) ≤ K * Real.log (Real.log (2 * (2 : ℝ) ^ k)))
    (_hfact : ∀ k, (8 : ℝ) * (16 : ℝ) ^ (m k) * Real.log ((2 : ℝ) ^ k) ≤
      (Nat.factorial (m k) : ℝ))
    (hδpos : ∀ k, 0 < δ k)
    (hAvg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach, (N k p : ℝ) ≤ δ k)
    (hδ0 : Tendsto (fun k => Real.sqrt (δ k)) atTop (𝓝 0)) :
    Tendsto (fun k => ((((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (δ k) < (N k p : ℝ))).card : ℝ) /
        ((dyadicGoodPrimes A B k).card : ℝ))) atTop (𝓝 0) :=
  tendsto_bad_fraction_of_markov _ _ δ hδpos hAvg hδ0

/-- **Target 3 (previous order `m - 1`).**  The same Markov transfer for the
order `m k - 1`, with `2 ≤ m k ≤ K log log(2 · 2^k)`; the averaged collision
bound `hAvg` is the output of `prop_dyadic_oddMult_of_nonpaired` at `r = m k - 1`. -/
theorem dyadic_factorial_prev_bad_fraction
    (A B : ℤ) (C_E : ℝ) (K : ℝ) (m : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (δ : ℕ → ℝ)
    (_hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (_hC_E : 1 ≤ C_E)
    (_hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (_hregime : ∀ k, 2 ≤ m k ∧
      (m k : ℝ) ≤ K * Real.log (Real.log (2 * (2 : ℝ) ^ k)))
    (hδpos : ∀ k, 0 < δ k)
    (hAvg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach, (N k p : ℝ) ≤ δ k)
    (hδ0 : Tendsto (fun k => Real.sqrt (δ k)) atTop (𝓝 0)) :
    Tendsto (fun k => ((((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (δ k) < (N k p : ℝ))).card : ℝ) /
        ((dyadicGoodPrimes A B k).card : ℝ))) atTop (𝓝 0) :=
  tendsto_bad_fraction_of_markov _ _ δ hδpos hAvg hδ0

end EllipticCoverage.M4Collisions
