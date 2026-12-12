-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

# Dyadic block sums and decreasing diagonalization

This file supplies two density-assembly tools:

* `dyadic_block_fractions_to_density_one`: a per-dyadic-block control on the
  exceptional primes `E` (the *bad* set, i.e. the complement of the good set
  `Eᶜ`) transfers to natural prime density one of `Eᶜ`.  The bridge is the
  weighted Cesàro (prefix-ratio) lemma `tendsto_prefix_ratio_of_ratio`,
  together with the already-proved `dyadic_exception_to_density_one`.

* `diagonalize_decreasing_density_one`: diagonalization for a decreasing family
  of prime-density-one sets, producing a single prime-density-one set eventually
  contained in every member.
-/
module

public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity
public import EllipticCoverage.M3DensityAssembly.DyadicDensityTransfer

@[expose] public section

namespace EllipticCoverage.M3DensityAssembly

open Finset Filter
open scoped Topology

/-! ## Weighted Cesàro / prefix-ratio lemma -/

/-- If `a k / b k → 0` with `0 ≤ a k ≤ b k` and the prefix sums of `b` diverge,
then the prefix ratios `(∑_{j<k} a j) / (∑_{j<k} b j)` tend to zero. -/
theorem tendsto_prefix_ratio_of_ratio (a b : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hle : ∀ k, a k ≤ b k)
    (hratio : Tendsto (fun k => a k / b k) atTop (nhds 0))
    (hB : Tendsto (fun k => ∑ j ∈ Finset.range k, b j) atTop atTop) :
    Tendsto (fun k => (∑ j ∈ Finset.range k, a j) /
      (∑ j ∈ Finset.range k, b j)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have he : 0 < η / 2 := by linarith
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hratio) (η / 2) he
  have hbound : ∀ j ≥ J, a j / b j < η / 2 := by
    intro j hj
    have h := hJ j hj
    rw [Real.dist_eq, sub_zero] at h
    rwa [abs_of_nonneg (div_nonneg (ha j) (hb j))] at h
  have hsmall : ∀ j ≥ J, a j ≤ (η / 2) * b j := by
    intro j hj
    have hrj := hbound j hj
    rcases eq_or_lt_of_le (hb j) with hb0 | hbpos
    · have hazard : a j = 0 := le_antisymm (by simpa [← hb0] using hle j) (ha j)
      rw [hazard, ← hb0, mul_zero]
    · exact le_of_lt ((div_lt_iff₀ hbpos).1 hrj)
  let SJ : ℝ := ∑ j ∈ Finset.range J, a j
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hB.eventually (eventually_ge_atTop (max ((2 * SJ) / (η / 2) + 1) 1)))
  refine ⟨max K J, ?_⟩
  intro k hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hkJ : J ≤ k := le_trans (le_max_right _ _) hk
  have hT_ge : max ((2 * SJ) / (η / 2) + 1) 1 ≤ ∑ j ∈ Finset.range k, b j := hK k hkK
  have hTpos : 0 < ∑ j ∈ Finset.range k, b j := lt_of_lt_of_le (by norm_num) hT_ge
  have hT_nonneg : 0 ≤ ∑ j ∈ Finset.range k, b j := le_of_lt hTpos
  have hS_nonneg : 0 ≤ ∑ j ∈ Finset.range k, a j := Finset.sum_nonneg (fun j _ => ha j)
  have hrange : Finset.range k = Finset.range (J + (k - J)) := by
    rw [Nat.add_sub_of_le hkJ]
  have hsplit_a : ∑ j ∈ Finset.range k, a j
      = SJ + ∑ j ∈ Finset.range (k - J), a (J + j) := by
    rw [hrange, Finset.sum_range_add]
  have hsplit_b : ∑ j ∈ Finset.range k, b j
      = ∑ j ∈ Finset.range J, b j + ∑ j ∈ Finset.range (k - J), b (J + j) := by
    rw [hrange, Finset.sum_range_add]
  have htail_a : ∑ j ∈ Finset.range (k - J), a (J + j)
      ≤ (η / 2) * ∑ j ∈ Finset.range (k - J), b (J + j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hsmall (J + j) (Nat.le_add_right J j))
  have htail_b_le : ∑ j ∈ Finset.range (k - J), b (J + j)
      ≤ ∑ j ∈ Finset.range k, b j := by
    rw [hsplit_b]
    have : 0 ≤ ∑ j ∈ Finset.range J, b j := Finset.sum_nonneg (fun j _ => hb j)
    linarith
  have hmain : ∑ j ∈ Finset.range k, a j
      ≤ SJ + (η / 2) * ∑ j ∈ Finset.range k, b j := by
    rw [hsplit_a]
    calc SJ + ∑ j ∈ Finset.range (k - J), a (J + j)
        ≤ SJ + (η / 2) * ∑ j ∈ Finset.range (k - J), b (J + j) := by
          linarith [htail_a]
      _ ≤ SJ + (η / 2) * ∑ j ∈ Finset.range k, b j := by
          have hhalf : 0 ≤ η / 2 := le_of_lt he
          nlinarith [htail_b_le, hhalf]
  have hSJdiv : SJ / (∑ j ∈ Finset.range k, b j) < η / 2 := by
    rw [div_lt_iff₀ hTpos]
    have hbig : (2 * SJ) / (η / 2) + 1 ≤ ∑ j ∈ Finset.range k, b j :=
      le_trans (le_max_left _ _) hT_ge
    have : 2 * SJ / (η / 2) < ∑ j ∈ Finset.range k, b j := by linarith
    rw [div_lt_iff₀ he] at this
    linarith
  have hUbound : (∑ j ∈ Finset.range k, a j) / (∑ j ∈ Finset.range k, b j)
      ≤ SJ / (∑ j ∈ Finset.range k, b j) + η / 2 := by
    rw [div_le_iff₀ hTpos]
    have hmain' := hmain
    have hrewrite : SJ + (η / 2) * ∑ j ∈ Finset.range k, b j
        = (SJ / (∑ j ∈ Finset.range k, b j) + η / 2)
            * (∑ j ∈ Finset.range k, b j) := by
      field_simp
    linarith [hrewrite]
  have hfinal : (∑ j ∈ Finset.range k, a j) / (∑ j ∈ Finset.range k, b j) < η := by
    have h1 : SJ / (∑ j ∈ Finset.range k, b j) + η / 2 < η := by linarith
    linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg hS_nonneg hT_nonneg)]
  exact hfinal

/-! ## Per-block counts -/

/-- Bad primes in the dyadic block `(2^k, 2^(k+1)]`, expressed as the increment
of the cumulative bad count.  For `k ≥ 1` this equals the count of exceptional
primes in `[2^k, 2^(k+1))` up to the two composite endpoints. -/
noncomputable def blockBadCount (E : Set ℕ) (k : ℕ) : ℕ :=
  badUpTo Eᶜ (2 ^ (k + 1)) - badUpTo Eᶜ (2 ^ k)

/-- All primes in the dyadic block `(2^k, 2^(k+1)]`, as an increment of `π`. -/
noncomputable def blockPrimeCount (k : ℕ) : ℕ :=
  (primeUpTo (2 ^ (k + 1))).card - (primeUpTo (2 ^ k)).card

/-- The bad set of primes up to `N`, as an explicit finset. -/
private noncomputable def badSet (E : Set ℕ) (N : ℕ) : Finset ℕ :=
  primeUpTo N \ primesInUpTo Eᶜ N

private lemma card_badSet (E : Set ℕ) (N : ℕ) :
    (badSet E N).card = badUpTo Eᶜ N := by
  rw [badSet, badUpTo_eq_card_sdiff]

/-- `badSet` is monotone in the endpoint. -/
private lemma badSet_mono (E : Set ℕ) {N M : ℕ} (h : N ≤ M) :
    badSet E N ⊆ badSet E M := by
  intro p hp
  rw [badSet, Finset.mem_sdiff] at hp ⊢
  refine ⟨primeUpTo_mono h hp.1, ?_⟩
  intro hpin
  rw [mem_primesInUpTo] at hpin
  have hpI : p ∈ Finset.Icc 1 N := (mem_primeUpTo.1 hp.1).1
  exact hp.2 (by rw [mem_primesInUpTo]; exact ⟨hpI, hpin.2.1, hpin.2.2⟩)

/-- The block bad count is bounded by the block prime count. -/
private lemma blockBadCount_le_blockPrimeCount (E : Set ℕ) (k : ℕ) :
    blockBadCount E k ≤ blockPrimeCount k := by
  have hmono : badSet E (2 ^ k) ⊆ badSet E (2 ^ (k + 1)) :=
    badSet_mono E (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  have hsub : badSet E (2 ^ (k + 1)) \ badSet E (2 ^ k) ⊆
      primeUpTo (2 ^ (k + 1)) \ primeUpTo (2 ^ k) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpBad, hpNotOld⟩ := hp
    rw [badSet, Finset.mem_sdiff] at hpBad
    rw [Finset.mem_sdiff]
    refine ⟨hpBad.1, ?_⟩
    intro hpOld
    exact hpNotOld (by
      rw [badSet, Finset.mem_sdiff]
      exact ⟨hpOld, fun hpinOld =>
        hpBad.2 (primesInUpTo_mono Eᶜ
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) hpinOld)⟩)
  have hpmono : primeUpTo (2 ^ k) ⊆ primeUpTo (2 ^ (k + 1)) :=
    primeUpTo_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  calc blockBadCount E k
      = (badSet E (2 ^ (k + 1))).card - (badSet E (2 ^ k)).card := by
        rw [blockBadCount, ← card_badSet, ← card_badSet]
    _ = (badSet E (2 ^ (k + 1)) \ badSet E (2 ^ k)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hmono]
    _ ≤ (primeUpTo (2 ^ (k + 1)) \ primeUpTo (2 ^ k)).card := Finset.card_le_card hsub
    _ = blockPrimeCount k := by
        rw [blockPrimeCount, Finset.card_sdiff, Finset.inter_eq_left.2 hpmono]

/-- The prefix sums of `blockPrimeCount` are exactly `π (2^k)`. -/
private lemma sum_blockPrimeCount (k : ℕ) :
    (∑ j ∈ Finset.range k, (blockPrimeCount j : ℝ))
      = (primeUpTo (2 ^ k)).card := by
  have hterm : ∀ j ∈ Finset.range k, (blockPrimeCount j : ℝ)
      = ((primeUpTo (2 ^ (j + 1))).card : ℝ) - ((primeUpTo (2 ^ j)).card : ℝ) := by
    intro j _
    rw [blockPrimeCount, Nat.cast_sub (card_primeUpTo_mono
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))]
  rw [Finset.sum_congr rfl hterm]
  have hsub := Finset.sum_range_sub (fun i : ℕ => ((primeUpTo (2 ^ i)).card : ℝ)) k
  rw [hsub]
  have h0 : (primeUpTo (2 ^ 0)).card = 0 := by
    rw [pow_zero, primeUpTo]
    norm_num
  rw [h0]
  ring

/-- The prefix sums of `blockBadCount` are exactly `badUpTo Eᶜ (2^k)`. -/
private lemma sum_blockBadCount (E : Set ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (blockBadCount E j : ℝ))
      = (badUpTo Eᶜ (2 ^ k) : ℝ) := by
  have hterm : ∀ j ∈ Finset.range k, (blockBadCount E j : ℝ)
      = (badUpTo Eᶜ (2 ^ (j + 1)) : ℝ) - (badUpTo Eᶜ (2 ^ j) : ℝ) := by
    intro j _
    rw [blockBadCount, Nat.cast_sub (badUpTo_mono Eᶜ
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))]
  rw [Finset.sum_congr rfl hterm]
  have hsub := Finset.sum_range_sub (fun i : ℕ => (badUpTo Eᶜ (2 ^ i) : ℝ)) k
  rw [hsub]
  have h0 : badUpTo Eᶜ (2 ^ 0) = 0 := by
    rw [pow_zero, badUpTo_eq_card_sdiff]
    have hp1 : primeUpTo 1 = ∅ := by rw [primeUpTo]; decide
    rw [hp1, Finset.empty_sdiff, Finset.card_empty]
  rw [h0]
  ring

/-- The prefix sums of `blockPrimeCount` diverge. -/
private lemma tendsto_sum_blockPrimeCount :
    Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, (blockPrimeCount j : ℝ))
      atTop atTop := by
  have hpi : Tendsto (fun k : ℕ => ((primeUpTo (2 ^ k)).card : ℝ)) atTop atTop := by
    have hπ : Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    have hpow : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine (hπ.comp hpow).congr' ?_
    filter_upwards with k
    rw [primeUpTo_card_eq_primeCounting]
    rfl
  refine hpi.congr' ?_
  filter_upwards with k
  exact (sum_blockPrimeCount k).symm

/-- Cumulative bad fraction tends to zero once each dyadic block has vanishing
exceptional fraction. -/
theorem cumulative_bad_fraction_tendsto_zero (E : Set ℕ)
    (hfreq : Tendsto (fun k : ℕ => (blockBadCount E k : ℝ) /
      (blockPrimeCount k : ℝ)) atTop (nhds 0)) :
    Tendsto (fun k : ℕ => (badUpTo Eᶜ (2 ^ k) : ℝ) /
      ((primeUpTo (2 ^ k)).card : ℝ)) atTop (nhds 0) := by
  have h := tendsto_prefix_ratio_of_ratio
    (fun k => (blockBadCount E k : ℝ)) (fun k => (blockPrimeCount k : ℝ))
    (fun k => by positivity) (fun k => by positivity)
    (fun k => by exact_mod_cast blockBadCount_le_blockPrimeCount E k)
    hfreq tendsto_sum_blockPrimeCount
  refine h.congr' ?_
  filter_upwards with k
  rw [sum_blockBadCount, sum_blockPrimeCount]

/-- **Dyadic block transfer.**  Suppose that the fraction of exceptional primes
in each dyadic block tends to zero, and that `π (2^(k+1)) ≤ C · π (2^k)`
eventually.  Then the good set `Eᶜ` has natural prime density one. -/
theorem dyadic_block_fractions_to_density_one (E : Set ℕ) (C : ℝ) (hC : 0 < C)
    (hCheb : ∀ᶠ k : ℕ in atTop,
      ((primeUpTo (2 ^ (k + 1))).card : ℝ) ≤ C * ((primeUpTo (2 ^ k)).card : ℝ))
    (hfreq : Tendsto (fun k : ℕ => (blockBadCount E k : ℝ) /
      (blockPrimeCount k : ℝ)) atTop (nhds 0)) :
    HasPrimeDensityOne Eᶜ :=
  dyadic_exception_to_density_one E C hC hCheb
    (cumulative_bad_fraction_tendsto_zero E hfreq)


/-! ## Decreasing diagonalization -/

set_option maxHeartbeats 2000000 in
/-- **Diagonalization for a decreasing density-one family.**  If `S (n+1) ⊆ S n`
and each `S n` has prime density one, then there is a single set `S_diag` of prime
density one which is eventually contained in every `S n`.

The construction uses cutoffs `Nt n → ∞` at which the cumulative exceptional
fraction of `S n` is at most `1/(n+1)`; the diagonal set selects `S n` on the
block `[Nt n, Nt (n+1))`.  -/
theorem diagonalize_decreasing_density_one (S : ℕ → Set ℕ)
    (hmono : ∀ n, S (n + 1) ⊆ S n) (hdens : ∀ n, HasPrimeDensityOne (S n)) :
    ∃ S_diag : Set ℕ, HasPrimeDensityOne S_diag ∧
      ∀ n, ∃ N_n : ℕ, ∀ p : ℕ, N_n ≤ p → p ∈ S_diag → p ∈ S n := by
  classical
  have hanti : Antitone S := antitone_nat_of_succ_le hmono
  have hbad : ∀ n, Tendsto (fun N : ℕ =>
      (badUpTo (S n) N : ℝ) / ((primeUpTo N).card : ℝ)) atTop (nhds 0) :=
    fun n => (hasPrimeDensityOne_iff_badUpTo_tendsto_zero (S n)).1 (hdens n)
  have hex : ∀ n, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      (badUpTo (S n) N : ℝ) / ((primeUpTo N).card : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 (hbad n)) _ hε
    refine ⟨M, fun N hN => ?_⟩
    have h := hM N hN
    rw [Real.dist_eq, sub_zero] at h
    have hnn : 0 ≤ (badUpTo (S n) N : ℝ) / ((primeUpTo N).card : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hnn] at h
    exact le_of_lt h
  let M : ℕ → ℕ := fun n => Classical.choose (hex n)
  have hM : ∀ n N, M n ≤ N →
      (badUpTo (S n) N : ℝ) / ((primeUpTo N).card : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
    fun n => Classical.choose_spec (hex n)
  let Nt : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => max (ih + 1) (M (k + 1) + 1)) n
  have hNt_zero : Nt 0 = 0 := rfl
  have hNt_succ : ∀ n, Nt (n + 1) = max (Nt n + 1) (M (n + 1) + 1) := fun n => rfl
  have hNt_strict : StrictMono Nt := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hNt_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hNt_ge : ∀ n, n ≤ Nt n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        rw [hNt_succ]
        exact le_trans (Nat.succ_le_succ ih) (le_max_left _ _)
  have hNt_ge_M : ∀ n, 1 ≤ n → M n ≤ Nt n := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
        rw [hNt_succ]
        exact le_trans (Nat.le_succ _) (le_max_right _ _)
  let f : ℕ → ℕ := fun p =>
    @Nat.findGreatest (fun m => Nt m ≤ p) (fun m => Nat.decLe (Nt m) p) p
  let S_diag : Set ℕ := {p | p ∈ S (f p)}
  have hfP : ∀ p, Nt (f p) ≤ p := by
    intro p
    have h0 : Nt 0 ≤ p := by
      rw [hNt_zero]; exact Nat.zero_le p
    exact @Nat.findGreatest_spec 0 (fun m => Nt m ≤ p)
      (fun m => Nat.decLe (Nt m) p) p (Nat.zero_le p) h0
  have hf_ge : ∀ p n, Nt n ≤ p → n ≤ f p := by
    intro p n hn
    exact @Nat.le_findGreatest n (fun m => Nt m ≤ p)
      (fun m => Nat.decLe (Nt m) p) p (le_trans (hNt_ge n) hn) hn
  have hf_le : ∀ p n, p < Nt (n + 1) → f p ≤ n := by
    intro p n hp
    by_contra h
    have hge : n + 1 ≤ f p := by omega
    have hle : Nt (n + 1) ≤ Nt (f p) := hNt_strict.monotone hge
    have := hfP p
    omega
  have hf_lt : ∀ N, N < Nt (f N + 1) := by
    intro N
    by_contra h
    have hle : Nt (f N + 1) ≤ N := by omega
    have hfNlt : f N + 1 ≤ N := by
      by_contra hc
      have hNN : N ≤ f N := by omega
      have hge : f N + 1 ≤ Nt (f N + 1) := hNt_ge (f N + 1)
      omega
    have hle' : f N + 1 ≤ f N := by
      have h := @Nat.le_findGreatest (f N + 1) (fun m => Nt m ≤ N)
        (fun m => Nat.decLe (Nt m) N) N hfNlt hle
      simpa only [f] using h
    omega
  refine ⟨S_diag, ?_, ?_⟩
  · rw [hasPrimeDensityOne_iff_badUpTo_tendsto_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hε
    refine ⟨max (Nt k) (Nt 1), fun N hN => ?_⟩
    have hk_le : Nt k ≤ N := le_trans (le_max_left _ _) hN
    have h1_le : Nt 1 ≤ N := le_trans (le_max_right _ _) hN
    have hf_k : k ≤ f N := hf_ge N k hk_le
    have hf_1 : 1 ≤ f N := hf_ge N 1 h1_le
    have hN_lt : N < Nt (f N + 1) := hf_lt N
    have hble : badUpTo S_diag N ≤ badUpTo (S (f N)) N := by
      rw [badUpTo_eq_card_sdiff, badUpTo_eq_card_sdiff]
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_sdiff] at hp ⊢
      refine ⟨hp.1, ?_⟩
      intro hpin
      apply hp.2
      rw [mem_primesInUpTo] at hpin ⊢
      have hpN : p ≤ N := (Finset.mem_Icc.1 (mem_primeUpTo.1 hp.1).1).2
      have hplt : p < Nt (f N + 1) := lt_of_le_of_lt hpN hN_lt
      have hfle : f p ≤ f N := hf_le p (f N) hplt
      exact ⟨hpin.1, hpin.2.1, hanti hfle hpin.2.2⟩
    have hratio_le : (badUpTo S_diag N : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ 1 / ((f N : ℝ) + 1) := by
      have h1 : (badUpTo S_diag N : ℝ) ≤ (badUpTo (S (f N)) N : ℝ) := by
        exact_mod_cast hble
      have hMle : M (f N) ≤ N := le_trans (hNt_ge_M (f N) hf_1) (hfP N)
      have h2 := hM (f N) N hMle
      have hπ : (0 : ℝ) ≤ ((primeUpTo N).card : ℝ) := Nat.cast_nonneg _
      calc (badUpTo S_diag N : ℝ) / ((primeUpTo N).card : ℝ)
          ≤ (badUpTo (S (f N)) N : ℝ) / ((primeUpTo N).card : ℝ) :=
            div_le_div_of_nonneg_right h1 hπ
        _ ≤ 1 / ((f N : ℝ) + 1) := h2
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hf1 : (0 : ℝ) < (f N : ℝ) + 1 := by positivity
    have hstep : 1 / ((f N : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hf1 hk1]
      have : (k : ℝ) ≤ f N := by exact_mod_cast hf_k
      nlinarith
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))]
    exact lt_of_le_of_lt (le_trans hratio_le hstep) hk
  · intro n
    refine ⟨Nt n, fun p hp hpdiag => ?_⟩
    exact hanti (hf_ge p n hp) (show p ∈ S (f p) from hpdiag)

end EllipticCoverage.M3DensityAssembly
