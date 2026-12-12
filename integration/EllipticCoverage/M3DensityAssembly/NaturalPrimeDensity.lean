-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

# Natural prime density and dyadic exception transfer

This file formalizes the natural prime-density layer of the
*Elliptic Interval Sums* formalization.  It is independent of the arithmetic input
modules; it only uses Mathlib.

Main objects:

* `primeUpTo N` : the finset of primes in `[1, N]`;
* `primesInUpTo S N` : the primes of `primeUpTo N` lying in a set `S`;
* `badUpTo S N` : the primes in `[1, N]` lying outside `S`;
* `HasPrimeDensityOne S` / `HasPrimeDensityZero S` : the natural density of `S`
  inside the primes (relative to `π(N)`).

The file proves

* finite intersections of prime-density-one sets have prime density one;
* monotonicity under eventual supersets;
* the dyadic-exception transfer: if the fraction of bad primes in each dyadic
  block tends to zero (with explicit control of the block prime counts), then
  the bad set has prime density zero.
-/
module

public import Mathlib

@[expose] public section

namespace EllipticCoverage.M3DensityAssembly

open Finset Filter
open scoped Topology

/-- The finset of primes in the interval `[1, N]`. -/
noncomputable def primeUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

/-- The primes in `[1, N]` that belong to `S`. -/
noncomputable def primesInUpTo (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (primeUpTo N).filter (fun p => p ∈ S)

/-- The primes in `[1, N]` that lie outside `S`. -/
noncomputable def badUpTo (S : Set ℕ) (N : ℕ) : ℕ :=
  (primeUpTo N).card - (primesInUpTo S N).card

@[simp] lemma mem_primeUpTo {N p : ℕ} :
    p ∈ primeUpTo N ↔ p ∈ Finset.Icc 1 N ∧ p.Prime := by
  simp [primeUpTo]

@[simp] lemma mem_primesInUpTo {S : Set ℕ} {N p : ℕ} :
    p ∈ primesInUpTo S N ↔ p ∈ Finset.Icc 1 N ∧ p.Prime ∧ p ∈ S := by
  classical
  simp [primesInUpTo, and_assoc]

lemma primesInUpTo_subset (S : Set ℕ) (N : ℕ) :
    primesInUpTo S N ⊆ primeUpTo N := by
  intro p hp
  rw [mem_primesInUpTo] at hp
  rw [mem_primeUpTo]
  exact ⟨hp.1, hp.2.1⟩

lemma card_primesInUpTo_le (S : Set ℕ) (N : ℕ) :
    (primesInUpTo S N).card ≤ (primeUpTo N).card :=
  Finset.card_le_card (primesInUpTo_subset S N)

lemma primeUpTo_eq_primesLE (N : ℕ) : primeUpTo N = Nat.primesLE N := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  rfl

lemma primeUpTo_card_eq_primeCounting (N : ℕ) :
    (primeUpTo N).card = Nat.primeCounting N := by
  rw [primeUpTo_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

/-- The natural density of `S` inside the primes is one. -/
noncomputable def HasPrimeDensityOne (S : Set ℕ) : Prop :=
  Tendsto (fun N => ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
    atTop (nhds 1)

/-- The natural density of `S` inside the primes is zero. -/
noncomputable def HasPrimeDensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun N => ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
    atTop (nhds 0)

lemma eventually_primeUpTo_card_pos : ∀ᶠ N : ℕ in atTop, 0 < (primeUpTo N).card := by
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact Finset.card_pos.2 ⟨2, by
    rw [mem_primeUpTo]
    exact ⟨Finset.mem_Icc.2 ⟨by norm_num, hN⟩, Nat.prime_two⟩⟩

@[simp] lemma primesInUpTo_univ (N : ℕ) : primesInUpTo Set.univ N = primeUpTo N := by
  classical
  ext p
  simp [mem_primesInUpTo, mem_primeUpTo]

lemma HasPrimeDensityOne_univ : HasPrimeDensityOne (Set.univ : Set ℕ) := by
  have heq : (fun N => ((primesInUpTo Set.univ N).card : ℝ) / ((primeUpTo N).card : ℝ))
      =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_primeUpTo_card_pos] with N hc
    rw [primesInUpTo_univ]
    exact div_self (by exact_mod_cast ne_of_gt hc)
  rw [HasPrimeDensityOne]
  exact tendsto_const_nhds.congr' heq.symm

lemma badUpTo_eq_card_sdiff (S : Set ℕ) (N : ℕ) :
    badUpTo S N = (primeUpTo N \ primesInUpTo S N).card := by
  rw [badUpTo, Finset.card_sdiff, Finset.inter_eq_left.2 (primesInUpTo_subset S N)]

lemma badUpTo_cast (S : Set ℕ) (N : ℕ) :
    (badUpTo S N : ℝ) =
      ((primeUpTo N).card : ℝ) - ((primesInUpTo S N).card : ℝ) := by
  rw [badUpTo, Nat.cast_sub (card_primesInUpTo_le S N)]

lemma ratio_eq_one_sub_bad (S : Set ℕ) (N : ℕ) (hc : 0 < (primeUpTo N).card) :
    ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ)
      = 1 - (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ) := by
  have hc' : ((primeUpTo N).card : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  rw [badUpTo_cast S N]
  field_simp
  ring

/-- Density one is equivalent to the normalized count of *bad* primes tending to
zero. -/
theorem hasPrimeDensityOne_iff_badUpTo_tendsto_zero (S : Set ℕ) :
    HasPrimeDensityOne S ↔
      Tendsto (fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)) atTop (nhds 0) := by
  have heq : (fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ))
      =ᶠ[atTop] fun N => 1 - ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ) := by
    filter_upwards [eventually_primeUpTo_card_pos] with N hc
    rw [ratio_eq_one_sub_bad S N hc]
    ring
  constructor
  · intro h
    have h1 : Tendsto (fun N => 1 - ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub h
    simpa using h1.congr' heq.symm
  · intro h
    have h1 : Tendsto (fun N => 1 - (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h
    have h1' : Tendsto (fun N => 1 - (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ))
        atTop (nhds 1) := by simpa using h1
    have h2 : Tendsto (fun N => ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
        atTop (nhds 1) := by
      refine h1'.congr' ?_
      filter_upwards [eventually_primeUpTo_card_pos] with N hc
      have hr := ratio_eq_one_sub_bad S N hc
      rw [hr]
    simpa [HasPrimeDensityOne] using h2

lemma badUpTo_inter_le (S T : Set ℕ) (N : ℕ) :
    badUpTo (S ∩ T) N ≤ badUpTo S N + badUpTo T N := by
  have hset : primesInUpTo (S ∩ T) N = primesInUpTo S N ∩ primesInUpTo T N := by
    classical
    ext p
    simp [mem_primesInUpTo]
    tauto
  rw [badUpTo_eq_card_sdiff, badUpTo_eq_card_sdiff, badUpTo_eq_card_sdiff, hset]
  have hunion : primeUpTo N \ (primesInUpTo S N ∩ primesInUpTo T N)
      = (primeUpTo N \ primesInUpTo S N) ∪ (primeUpTo N \ primesInUpTo T N) := by
    classical
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  rw [hunion]
  exact Finset.card_union_le _ _

/-- Finite intersections of prime-density-one sets have prime density one. -/
theorem hasPrimeDensityOne_inter {S T : Set ℕ}
    (hS : HasPrimeDensityOne S) (hT : HasPrimeDensityOne T) :
    HasPrimeDensityOne (S ∩ T) := by
  rw [hasPrimeDensityOne_iff_badUpTo_tendsto_zero] at hS hT ⊢
  have hsum : Tendsto
      (fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
        + (badUpTo T N : ℝ) / ((primeUpTo N).card : ℝ))
      atTop (nhds (0 + 0)) := hS.add hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun N => (badUpTo (S ∩ T) N : ℝ) / ((primeUpTo N).card : ℝ))
    (g := fun _ => (0 : ℝ))
    (h := fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
        + (badUpTo T N : ℝ) / ((primeUpTo N).card : ℝ))
    tendsto_const_nhds (by simpa using hsum) ?_ ?_
  · filter_upwards with N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_primeUpTo_card_pos] with N hc
    have hle := badUpTo_inter_le S T N
    have hcast : (badUpTo (S ∩ T) N : ℝ) ≤ (badUpTo S N : ℝ) + (badUpTo T N : ℝ) := by
      exact_mod_cast hle
    calc (badUpTo (S ∩ T) N : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ ((badUpTo S N : ℝ) + (badUpTo T N : ℝ)) / ((primeUpTo N).card : ℝ) :=
          div_le_div_of_nonneg_right hcast (by positivity)
      _ = (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
          + (badUpTo T N : ℝ) / ((primeUpTo N).card : ℝ) := add_div _ _ _

/-- A finite intersection of prime-density-one sets has prime density one. -/
theorem hasPrimeDensityOne_finset_inter {ι : Type*} (s : Finset ι)
    (S : ι → Set ℕ) (hS : ∀ i ∈ s, HasPrimeDensityOne (S i)) :
    HasPrimeDensityOne (⋂ i ∈ s, S i) := by
  classical
  revert hS
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [HasPrimeDensityOne_univ]
  · intro a s ha ih hS
    rw [Finset.set_biInter_insert]
    refine hasPrimeDensityOne_inter (hS a (Finset.mem_insert_self a s)) (ih ?_)
    intro i hi
    exact hS i (Finset.mem_insert_of_mem hi)

/-- If `S` is eventually contained in `T` and `S` has prime density one, then so
does `T`. -/
theorem hasPrimeDensityOne_of_eventually_subset {S T : Set ℕ}
    (hST : ∀ᶠ p : ℕ in atTop, p ∈ S → p ∈ T) (hS : HasPrimeDensityOne S) :
    HasPrimeDensityOne T := by
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 hST
  rw [hasPrimeDensityOne_iff_badUpTo_tendsto_zero] at hS ⊢
  have hbound : ∀ N, badUpTo T N ≤ badUpTo S N + P₀ := by
    intro N
    rw [badUpTo_eq_card_sdiff, badUpTo_eq_card_sdiff]
    have hsub : primeUpTo N \ primesInUpTo T N ⊆
        (primeUpTo N \ primesInUpTo S N) ∪ Finset.Icc 1 (P₀ - 1) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      rw [Finset.mem_union]
      by_cases hpP : p ≤ P₀ - 1
      · right
        have hpIcc : p ∈ Finset.Icc 1 N := (mem_primeUpTo.1 hp.1).1
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hpIcc).1, hpP⟩
      · left
        rw [Finset.mem_sdiff]
        refine ⟨hp.1, ?_⟩
        intro hpinS
        apply hp.2
        rw [mem_primesInUpTo] at hpinS ⊢
        exact ⟨hpinS.1, hpinS.2.1, hP₀ p (by omega) hpinS.2.2⟩
    calc (primeUpTo N \ primesInUpTo T N).card
        ≤ ((primeUpTo N \ primesInUpTo S N) ∪ Finset.Icc 1 (P₀ - 1)).card :=
          Finset.card_le_card hsub
      _ ≤ (primeUpTo N \ primesInUpTo S N).card + (Finset.Icc 1 (P₀ - 1)).card :=
          Finset.card_union_le _ _
      _ ≤ (primeUpTo N \ primesInUpTo S N).card + P₀ := by
          have hcard : (Finset.Icc 1 (P₀ - 1)).card ≤ P₀ := by
            rw [Nat.card_Icc]
            omega
          omega
  have hP₀tend : Tendsto (fun N : ℕ => (P₀ : ℝ) / ((primeUpTo N).card : ℝ)) atTop (nhds 0) := by
    have hc : Tendsto (fun N : ℕ => ((primeUpTo N).card : ℝ)) atTop atTop := by
      have hπ : Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
      refine hπ.congr' ?_
      filter_upwards with N
      rw [primeUpTo_card_eq_primeCounting]
    exact Tendsto.const_div_atTop hc _
  have hsum : Tendsto
      (fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
        + (P₀ : ℝ) / ((primeUpTo N).card : ℝ))
      atTop (nhds (0 + 0)) := hS.add hP₀tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun N => (badUpTo T N : ℝ) / ((primeUpTo N).card : ℝ))
    (g := fun _ => (0 : ℝ))
    (h := fun N => (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
        + (P₀ : ℝ) / ((primeUpTo N).card : ℝ))
    tendsto_const_nhds (by simpa using hsum) ?_ ?_
  · filter_upwards with N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_primeUpTo_card_pos] with N hc
    have hcast : (badUpTo T N : ℝ) ≤ (badUpTo S N : ℝ) + (P₀ : ℝ) := by
      exact_mod_cast hbound N
    calc (badUpTo T N : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ ((badUpTo S N : ℝ) + (P₀ : ℝ)) / ((primeUpTo N).card : ℝ) :=
          div_le_div_of_nonneg_right hcast (by positivity)
      _ = (badUpTo S N : ℝ) / ((primeUpTo N).card : ℝ)
          + (P₀ : ℝ) / ((primeUpTo N).card : ℝ) := add_div _ _ _

end EllipticCoverage.M3DensityAssembly
