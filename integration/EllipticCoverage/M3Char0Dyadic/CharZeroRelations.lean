-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.

# Characteristic-zero relation counts

This file formalises the *counting skeleton* of Lemma `lem:zero` and Lemma
`l:nonpaired` of `elliptic_interval_sums.tex`.  The geometric input (the
character-block decomposition and the squareclass bucket bound) is isolated in
explicit hypotheses, exactly as it is used in the paper; the file then proves
the numerical aggregation that produces the displayed bounds.

The two central aggregation steps are

* `char0_block_count_le`: a block of size `ℓ ≥ 2` whose points lie in buckets of
  size at most `C₁ * X^{1/2}`, with `∑ N_d ≤ 2 X`, contributes at most
  `B * 2 * X * (C₁ * X^{1/2})^{ℓ-2}` choices;

* `sum_pow_le_refined`: for a block of size `s ≥ 3`, splitting the occupied
  squareclasses at `|d| = X^{1/4}` saves the factor `X^{1/48}`, giving
  `(2 C₁^{s-1} + 2 C₂^{s-2}) * X^{s/2 - 1/48}`.

-/
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Combinatorics.Enumerative.Bell

@[expose] public section

open Finset
open scoped BigOperators

namespace EllipticCoverage.M3Char0Dyadic

/-! ## Elementary summation bounds -/

/-- A sum of `k`-th powers is bounded by the sum times the maximum power. -/
lemma sum_pow_succ_le_total_mul_max {ι : Type*} (s : Finset ι) (N : ι → ℝ) (M : ℝ)
    (k : ℕ) (hN : ∀ d ∈ s, 0 ≤ N d) (hM : ∀ d ∈ s, N d ≤ M) :
    ∑ d ∈ s, N d ^ (k + 1) ≤ (∑ d ∈ s, N d) * M ^ k := by
  calc
    ∑ d ∈ s, N d ^ (k + 1) = ∑ d ∈ s, N d * N d ^ k := by
      apply Finset.sum_congr rfl
      intro d _
      rw [pow_succ]
      ring
    _ ≤ ∑ d ∈ s, N d * M ^ k := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN d hd) (hM d hd) k) (hN d hd)
    _ = (∑ d ∈ s, N d) * M ^ k := by rw [Finset.sum_mul]

/-- A sum of `k`-th powers is bounded by the cardinality times the maximum power. -/
lemma sum_pow_le_card_mul_max {ι : Type*} (s : Finset ι) (N : ι → ℝ) (M : ℝ)
    (k : ℕ) (hN : ∀ d ∈ s, 0 ≤ N d) (hM : ∀ d ∈ s, N d ≤ M) :
    ∑ d ∈ s, N d ^ k ≤ (s.card : ℝ) * M ^ k := by
  calc
    ∑ d ∈ s, N d ^ k ≤ ∑ _d ∈ s, M ^ k := by
      apply Finset.sum_le_sum
      intro d hd
      exact pow_le_pow_left₀ (hN d hd) (hM d hd) k
    _ = (s.card : ℝ) * M ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Rewrite a natural power of a real power `X ^ e` as `X ^ (e * k)`. -/
lemma rpow_pow (X : ℝ) (hX : 0 ≤ X) (e : ℝ) (k : ℕ) :
    (X ^ e) ^ k = X ^ (e * (k : ℝ)) := by
  rw [← Real.rpow_natCast (X ^ e) k, ← Real.rpow_mul hX]

/-- `(X ^ (1/2)) ^ k = X ^ (k / 2)`. -/
lemma rpow_half_pow (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    (X ^ (1 / 2 : ℝ)) ^ k = X ^ ((k : ℝ) / 2) := by
  rw [rpow_pow X hX]
  congr 1
  ring

/-! ## Block counts -/

/-- **Block count, unrefined.**  If every occupied bucket has size at most
`C₁ √X`, the total bucket mass is at most `2 X`, and `B` is a nonnegative
weight (the torsion bound `B_tor`), then a block of size `ℓ ≥ 2` contributes at
most `2 B X (C₁ √X)^{ℓ-2}`.

This is the line `64 ∑_d N_d^{ℓ-1} ≤ 128 X (C_{H_0}√X)^{ℓ-2}` in the proof of
Lemma `lem:zero`, with `64` replaced by the uniform torsion bound `B`. -/
theorem char0_block_count_le {ι : Type*} (s : Finset ι) (N : ι → ℝ) (ℓ : ℕ)
    (B C₁ X : ℝ) (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hℓ : 2 ≤ ℓ)
    (hN0 : ∀ d ∈ s, 0 ≤ N d)
    (hN : ∀ d ∈ s, N d ≤ C₁ * X ^ (1 / 2 : ℝ))
    (hTotal : ∑ d ∈ s, N d ≤ 2 * X) :
    B * (∑ d ∈ s, N d ^ (ℓ - 1)) ≤
      2 * B * X * (C₁ * X ^ (1 / 2 : ℝ)) ^ (ℓ - 2) := by
  have hk : ℓ - 1 = (ℓ - 2) + 1 := by omega
  have hM0 : 0 ≤ C₁ * X ^ (1 / 2 : ℝ) :=
    mul_nonneg hC₁ (Real.rpow_nonneg hX _)
  have hsum : ∑ d ∈ s, N d ^ (ℓ - 1) ≤
      (∑ d ∈ s, N d) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (ℓ - 2) := by
    have := sum_pow_succ_le_total_mul_max s N (C₁ * X ^ (1 / 2 : ℝ)) (ℓ - 2) hN0 hN
    rwa [← hk] at this
  calc
    B * (∑ d ∈ s, N d ^ (ℓ - 1))
        ≤ B * ((∑ d ∈ s, N d) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (ℓ - 2)) :=
          mul_le_mul_of_nonneg_left hsum hB
    _ ≤ B * ((2 * X) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (ℓ - 2)) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact mul_le_mul_of_nonneg_right hTotal (pow_nonneg hM0 _)
    _ = 2 * B * X * (C₁ * X ^ (1 / 2 : ℝ)) ^ (ℓ - 2) := by ring

/-- **Block count, refined.**  For a block of size `s ≥ 3`, split the occupied
squareclasses into "small" (`|d| ≤ X^{1/4}`, at most `2 X^{1/4}` of them, each
bucket of size `≤ C₁ √X`) and "large" (each bucket of size `≤ C₂ X^{23/48}`).
The total mass is at most `2 X`.  Then the block contributes at most
`(2 C₁^{s-1} + 2 C₂^{s-2}) X^{s/2 - 1/48}`.

This is the `δ = 1/48` saving used in the refinement of Lemma `lem:zero`. -/
theorem sum_pow_le_refined {ι : Type*} [DecidableEq ι] (s small : Finset ι) (N : ι → ℝ) (S : ℕ)
    (C₁ C₂ X : ℝ) (hX : 1 ≤ X) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hS : 3 ≤ S)
    (hsub : small ⊆ s)
    (hN0 : ∀ d ∈ s, 0 ≤ N d)
    (hsmallN : ∀ d ∈ small, N d ≤ C₁ * X ^ (1 / 2 : ℝ))
    (hlargeN : ∀ d ∈ s, d ∉ small → N d ≤ C₂ * X ^ (23 / 48 : ℝ))
    (hsmallcard : (small.card : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ))
    (hTotal : ∑ d ∈ s, N d ≤ 2 * X) :
    ∑ d ∈ s, N d ^ (S - 1) ≤
      (2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) * X ^ ((S : ℝ) / 2 - 1 / 48) := by
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  -- Split the sum into the large and small parts.
  have hsplit : ∑ d ∈ s, N d ^ (S - 1) =
      (∑ d ∈ s \ small, N d ^ (S - 1)) + ∑ d ∈ small, N d ^ (S - 1) := by
    exact (Finset.sum_sdiff hsub).symm
  have hSge2 : 2 ≤ S := by omega
  -- Bound the large part.
  have hlarge_sum : ∑ d ∈ s \ small, N d ^ (S - 1) ≤
      (2 * X) * (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) := by
    have hsub' : s \ small ⊆ s := Finset.sdiff_subset
    have hN0' : ∀ d ∈ s \ small, 0 ≤ N d := fun d hd => hN0 d (hsub' hd)
    have hM' : ∀ d ∈ s \ small, N d ≤ C₂ * X ^ (23 / 48 : ℝ) := by
      intro d hd
      exact hlargeN d (hsub' hd) (Finset.mem_sdiff.mp hd).2
    have hpow := sum_pow_succ_le_total_mul_max (s \ small) N
      (C₂ * X ^ (23 / 48 : ℝ)) (S - 2) hN0' hM'
    have hk : S - 1 = (S - 2) + 1 := by omega
    rw [← hk] at hpow
    have hle : ∑ d ∈ s \ small, N d ≤ 2 * X := by
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun i hi _ => hN0 i hi)
      linarith
    calc
      ∑ d ∈ s \ small, N d ^ (S - 1)
          ≤ (∑ d ∈ s \ small, N d) * (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) := hpow
      _ ≤ (2 * X) * (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) := by
            apply mul_le_mul_of_nonneg_right hle
            exact pow_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg hX0 _)) _
  -- Bound the small part.
  have hsmall_sum : ∑ d ∈ small, N d ^ (S - 1) ≤
      (2 * X ^ (1 / 4 : ℝ)) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) := by
    have hM0 : 0 ≤ C₁ * X ^ (1 / 2 : ℝ) :=
      mul_nonneg hC₁ (Real.rpow_nonneg hX0 _)
    have hpow := sum_pow_le_card_mul_max small N (C₁ * X ^ (1 / 2 : ℝ))
      (S - 1) (fun d hd => hN0 d (hsub hd)) hsmallN
    calc
      ∑ d ∈ small, N d ^ (S - 1)
          ≤ (small.card : ℝ) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) := hpow
      _ ≤ (2 * X ^ (1 / 4 : ℝ)) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) := by
            apply mul_le_mul_of_nonneg_right hsmallcard
            exact pow_nonneg hM0 _
  -- Normalise both bounds to a common exponent `S/2 - 1/48`.
  set target : ℝ := (S : ℝ) / 2 - 1 / 48 with htarget
  have hlarge_le : (2 * X) * (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) ≤
      2 * C₂ ^ (S - 2) * X ^ target := by
    have hmul : (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) =
        C₂ ^ (S - 2) * X ^ ((23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ)) := by
      rw [mul_pow, rpow_pow X hX0]
    rw [hmul]
    have hcast : ((S - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ S)]; norm_num
    have hS3 : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hexp_le : 1 + (23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ) ≤ target := by
      rw [htarget, hcast]; nlinarith
    have hXe : X ^ (1 + (23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ)) ≤ X ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX hexp_le
    have hcoef : 0 ≤ 2 * C₂ ^ (S - 2) := by positivity
    have hthis : 2 * C₂ ^ (S - 2) *
        X ^ (1 + (23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ)) ≤
        2 * C₂ ^ (S - 2) * X ^ target :=
      mul_le_mul_of_nonneg_left hXe hcoef
    calc
      2 * X * (C₂ ^ (S - 2) * X ^ ((23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ)))
          = 2 * C₂ ^ (S - 2) *
              (X * X ^ ((23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ))) := by ring
      _ = 2 * C₂ ^ (S - 2) *
              X ^ (1 + (23 / 48 : ℝ) * ((S - 2 : ℕ) : ℝ)) := by
            rw [Real.rpow_add (lt_of_lt_of_le (by norm_num) hX), Real.rpow_one]
      _ ≤ 2 * C₂ ^ (S - 2) * X ^ target := hthis
  have hsmall_le : (2 * X ^ (1 / 4 : ℝ)) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) ≤
      2 * C₁ ^ (S - 1) * X ^ target := by
    have hmul : (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) =
        C₁ ^ (S - 1) * X ^ ((1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ)) := by
      rw [mul_pow, rpow_pow X hX0]
    rw [hmul]
    have hcast : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S)]; norm_num
    have hS3 : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hexp_le : (1 / 4 : ℝ) + (1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ) ≤ target := by
      rw [htarget, hcast]; nlinarith
    have hXe : X ^ ((1 / 4 : ℝ) + (1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ)) ≤ X ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX hexp_le
    have hcoef : 0 ≤ 2 * C₁ ^ (S - 1) := by positivity
    have hthis : 2 * C₁ ^ (S - 1) *
        X ^ ((1 / 4 : ℝ) + (1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ)) ≤
        2 * C₁ ^ (S - 1) * X ^ target :=
      mul_le_mul_of_nonneg_left hXe hcoef
    calc
      2 * X ^ (1 / 4 : ℝ) * (C₁ ^ (S - 1) * X ^ ((1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ)))
          = 2 * C₁ ^ (S - 1) *
              (X ^ (1 / 4 : ℝ) * X ^ ((1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ))) := by ring
      _ = 2 * C₁ ^ (S - 1) *
              X ^ ((1 / 4 : ℝ) + (1 / 2 : ℝ) * ((S - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (lt_of_lt_of_le (by norm_num) hX)]
      _ ≤ 2 * C₁ ^ (S - 1) * X ^ target := hthis
  rw [hsplit]
  calc
    (∑ d ∈ s \ small, N d ^ (S - 1)) + ∑ d ∈ small, N d ^ (S - 1)
        ≤ (2 * X) * (C₂ * X ^ (23 / 48 : ℝ)) ^ (S - 2) +
            (2 * X ^ (1 / 4 : ℝ)) * (C₁ * X ^ (1 / 2 : ℝ)) ^ (S - 1) :=
          add_le_add hlarge_sum hsmall_sum
    _ ≤ 2 * C₂ ^ (S - 2) * X ^ target + 2 * C₁ ^ (S - 1) * X ^ target :=
          add_le_add hlarge_le hsmall_le
    _ = (2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) * X ^ ((S : ℝ) / 2 - 1 / 48) := by
          rw [htarget]; ring

/-- **Block count, refined, weighted.**  The weighted form of
`sum_pow_le_refined` with an arbitrary nonnegative torsion bound `B`. -/
theorem char0_block_count_le_refined {ι : Type*} [DecidableEq ι] (s small : Finset ι) (N : ι → ℝ)
    (S : ℕ) (B C₁ C₂ X : ℝ) (hX : 1 ≤ X) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : 0 ≤ B) (hS : 3 ≤ S) (hsub : small ⊆ s)
    (hN0 : ∀ d ∈ s, 0 ≤ N d)
    (hsmallN : ∀ d ∈ small, N d ≤ C₁ * X ^ (1 / 2 : ℝ))
    (hlargeN : ∀ d ∈ s, d ∉ small → N d ≤ C₂ * X ^ (23 / 48 : ℝ))
    (hsmallcard : (small.card : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ))
    (hTotal : ∑ d ∈ s, N d ≤ 2 * X) :
    B * (∑ d ∈ s, N d ^ (S - 1)) ≤
      B * (2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) * X ^ ((S : ℝ) / 2 - 1 / 48) := by
  have h := sum_pow_le_refined s small N S C₁ C₂ X hX hC₁ hC₂ hS hsub hN0
    hsmallN hlargeN hsmallcard hTotal
  calc
    B * (∑ d ∈ s, N d ^ (S - 1))
        ≤ B * ((2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) *
            X ^ ((S : ℝ) / 2 - 1 / 48)) := mul_le_mul_of_nonneg_left h hB
    _ = B * (2 * C₁ ^ (S - 1) + 2 * C₂ ^ (S - 2)) *
          X ^ ((S : ℝ) / 2 - 1 / 48) := by ring

/-- **`lem:zero`, general case (aggregation step).**  If the total number of
ordered zero-sum `n`-tuples is at most the number `Nat.bell n` of set partitions
times the per-partition bound `C^n X^{n/2}`, and `Nat.bell n ≤ n^n`, then it is
at most `C^n n^n X^{n/2}`.

The geometric per-partition bound (Lemma `lem:zero`'s block analysis) is the
hypothesis `hper`; this theorem records the exact numeric aggregation displayed
in the paper for `n ≥ 4`. -/
theorem lem_zero_general (n : ℕ) (_hn : 4 ≤ n) (C X A perPartition : ℝ)
    (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hcount : A ≤ (Nat.bell n : ℝ) * perPartition)
    (hper : perPartition ≤ C ^ n * X ^ ((n : ℝ) / 2))
    (hbell : (Nat.bell n : ℝ) ≤ (n : ℝ) ^ n) :
    A ≤ C ^ n * (n : ℝ) ^ n * X ^ ((n : ℝ) / 2) := by
  have hCX : 0 ≤ C ^ n * X ^ ((n : ℝ) / 2) :=
    mul_nonneg (pow_nonneg hC n) (Real.rpow_nonneg hX _)
  have hbell0 : 0 ≤ (Nat.bell n : ℝ) := by positivity
  calc
    A ≤ (Nat.bell n : ℝ) * perPartition := hcount
    _ ≤ (Nat.bell n : ℝ) * (C ^ n * X ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hper hbell0
    _ ≤ (n : ℝ) ^ n * (C ^ n * X ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hbell hCX
    _ = C ^ n * (n : ℝ) ^ n * X ^ ((n : ℝ) / 2) := by ring

/-- **`lem:zero`, refined case (aggregation step).**  For `n = 2m`, split the
ordered zero-sum `2m`-tuples into the `(2m-1)!!` perfect pairings and all
remaining partitions.  If the two parts satisfy the paper's bounds, the total is
at most
`D^{2m} X^m ((2m-1)!! + (2m)^{2m} X^{-1/48})`.

The two geometric inputs are `hpairs` (perfect pairings) and `hother`
(partitions with a singleton or a block of size `≥ 3`). -/
theorem lem_zero_refined (m : ℕ) (_hm : 2 ≤ m) (D X total pairs other : ℝ)
    (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hcount : total ≤ pairs + other)
    (hpairs : pairs ≤ D ^ (2 * m) * X ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ))
    (hother : other ≤ D ^ (2 * m) * X ^ m * (2 * m : ℝ) ^ (2 * m) *
      X ^ (-(1 / 48) : ℝ)) :
    total ≤ D ^ (2 * m) * X ^ m *
      ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
        (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) := by
  have hbase : 0 ≤ D ^ (2 * m) * X ^ m :=
    mul_nonneg (pow_nonneg hD _) (pow_nonneg (le_trans (by norm_num) hX) _)
  have hfac : 0 ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) := by positivity
  have hXr : 0 ≤ X ^ (-(1 / 48) : ℝ) := Real.rpow_nonneg (le_trans (by norm_num) hX) _
  calc
    total ≤ pairs + other := hcount
    _ ≤ D ^ (2 * m) * X ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) +
          D ^ (2 * m) * X ^ m * (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ) :=
          add_le_add hpairs hother
    _ = D ^ (2 * m) * X ^ m *
          ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) := by ring

/-- **`l:nonpaired` (aggregation step).**  The bound of `lem_nonpaired` for
odd-multiplicity `2r`-tuples, with the `X^{r-1/48}` saving, follows from the
refined block bound with `S = 2r - 1` (the nonpaired pair contributes the
exceptional block).  This records the numeric combination used in the paper.

The hypotheses `hblock` is the per-partition refined block bound of
`char0_block_count_le_refined`; `hT` is the `O_E(1)` bound on the number of
pairs `(x₁,x₂)` with `(x₁-t)(x₂-t) = g'(t)` and the `r-1` free pairs. -/
theorem lem_nonpaired (r : ℕ) (hr : 2 ≤ r) (C_E X total : ℝ)
    (hX : 1 ≤ X) (hC_E : 0 ≤ C_E) (hCE1 : 1 ≤ C_E)
    (hblock : ∀ S : ℕ, 3 ≤ S →
      total ≤ C_E ^ S * X ^ ((S : ℝ) / 2 - 1 / 48)) :
    total ≤ C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * X ^ ((r : ℝ) - 1 / 48) := by
  have hS : 3 ≤ 2 * r - 1 := by omega
  have h := hblock (2 * r - 1) hS
  have hcast2 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  have hexp : ((2 * r - 1 : ℕ) : ℝ) / 2 - 1 / 48 = (r : ℝ) - 1 / 48 - 1 / 2 := by
    rw [hcast2]; ring
  rw [hexp] at h
  -- `C_E^(2r-1) X^(r - 1/48 - 1/2) ≤ C_E^(2r) X^(r - 1/48)` since `X ≥ 1`.
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hSle : 2 * r - 1 ≤ 2 * r := by omega
  have hCoeff : C_E ^ (2 * r - 1) ≤ C_E ^ (2 * r) :=
    pow_le_pow_right₀ hCE1 (by omega)
  have hE : X ^ ((r : ℝ) - 1 / 48 - 1 / 2) ≤ X ^ ((r : ℝ) - 1 / 48) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXe : 0 ≤ X ^ ((r : ℝ) - 1 / 48 - 1 / 2) := Real.rpow_nonneg hX0 _
  calc
    total ≤ C_E ^ (2 * r - 1) * X ^ ((r : ℝ) - 1 / 48 - 1 / 2) := h
    _ ≤ C_E ^ (2 * r) * X ^ ((r : ℝ) - 1 / 48 - 1 / 2) :=
          mul_le_mul_of_nonneg_right hCoeff hXe
    _ ≤ C_E ^ (2 * r) * X ^ ((r : ℝ) - 1 / 48) := by
          apply mul_le_mul_of_nonneg_left hE (pow_nonneg hC_E _)
    _ = C_E ^ (2 * r) * 1 * X ^ ((r : ℝ) - 1 / 48) := by ring
    _ ≤ C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * X ^ ((r : ℝ) - 1 / 48) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0 _)
          exact mul_le_mul_of_nonneg_left
            (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r)))
            (pow_nonneg hC_E _)

end EllipticCoverage.M3Char0Dyadic
