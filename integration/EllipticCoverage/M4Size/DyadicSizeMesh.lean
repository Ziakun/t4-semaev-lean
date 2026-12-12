-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: overnight-brain, job ec-cov-m4-size-mesh-ds

Milestone 4, Wave 4C-1: the dyadic size/mesh / bad-fraction theorem.
-/
module

public import Mathlib
public import EllipticCoverage.M4Size.BurgessSizeVariance
public import EllipticCoverage.M4Bucket.ScaledBucket
public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.M4Core.Asymptotics
public import EllipticCoverage.M3Final.SizeChebyshevClose
public import EllipticCoverage.M3DensityAssembly.DyadicBlockSum
public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity

@[expose] public section

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace EllipticCoverage.M4Size

open Filter Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Core

/-! ## The bad-prime set of the size theorem -/

/-- The exceptional set `Bad` of the Milestone-4 size theorem: primes that are not
good, or good primes for which some admissible dilation `u` and exponent `m`
produce an interval-point count at `Xp = floor (p^(1/m))` deviating from the
trivial main term by more than `C_size * Xp / (log p)^2`. -/
noncomputable def sizeBadSet (A B : ℤ) (K L C_size : ℝ) : Set ℕ :=
  {p | ¬ IsGoodPrime A B p ∨
    ∃ (hp : Fact p.Prime) (m u : ℕ),
      2 ≤ m ∧ (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
      C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
        |((dilatedIntervalPoints A B p u (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)|}

lemma mem_sizeBadSet {A B : ℤ} {K L C_size : ℝ} {p : ℕ} :
    p ∈ sizeBadSet A B K L C_size ↔
      (¬ IsGoodPrime A B p ∨
        ∃ (hp : Fact p.Prime) (m u : ℕ),
          2 ≤ m ∧ (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
          1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
          C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
            |((dilatedIntervalPoints A B p u (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
              (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)|) := Iff.rfl

/-- The bad set is antitone in the size constant `C_size`: a larger constant
makes the deviation threshold larger, so fewer primes are bad. -/
lemma sizeBadSet_antitone {A B : ℤ} {K L : ℝ} {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    sizeBadSet A B K L c₂ ⊆ sizeBadSet A B K L c₁ := by
  intro p hp
  rw [mem_sizeBadSet] at hp ⊢
  rcases hp with hgood | hbad
  · exact Or.inl hgood
  · right
    obtain ⟨hpp, m, u, hm, hK, hu, hL, hdev⟩ := hbad
    refine ⟨hpp, m, u, hm, hK, hu, hL, ?_⟩
    have hX : (0 : ℝ) ≤ (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) := by positivity
    have hlog : (0 : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 := sq_nonneg _
    have : c₁ * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2
        ≤ c₂ * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      gcongr
    linarith


/-! ## Relating the cumulative block counts to the dyadic blocks -/

open EllipticCoverage.M3DensityAssembly EllipticCoverage.M3Final

/-- The count of bad primes up to `N` equals the count of primes up to `N` that
lie in the exceptional set `E`. -/
lemma badUpTo_compl_eq_card_primesInUpTo (E : Set ℕ) (N : ℕ) :
    EllipticCoverage.M3DensityAssembly.badUpTo Eᶜ N =
      (EllipticCoverage.M3DensityAssembly.primesInUpTo E N).card := by
  classical
  rw [EllipticCoverage.M3DensityAssembly.badUpTo_eq_card_sdiff]
  congr 1
  ext p
  simp only [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primeUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primesInUpTo, Set.mem_compl_iff]
  tauto

/-- Primes in `E` up to `2^k` are a subset of those up to `2^(k+1)`. -/
lemma primesInUpTo_pow_le (E : Set ℕ) (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ k) ⊆
      EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ (k + 1)) := by
  intro p hp
  rw [EllipticCoverage.M3DensityAssembly.mem_primesInUpTo] at hp ⊢
  obtain ⟨hpIcc, hpp, hpE⟩ := hp
  refine ⟨?_, hpp, hpE⟩
  rw [Finset.mem_Icc] at hpIcc ⊢
  exact ⟨hpIcc.1, le_trans hpIcc.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩

/-- The bad block count is the cardinality of the increment of the primes of `E`. -/
lemma blockBadCount_eq_card_sdiff (E : Set ℕ) (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.blockBadCount E k =
      ((EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ (k + 1))) \
        (EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ k))).card := by
  rw [EllipticCoverage.M3DensityAssembly.blockBadCount,
    badUpTo_compl_eq_card_primesInUpTo, badUpTo_compl_eq_card_primesInUpTo,
    ← Finset.card_sdiff_of_subset (primesInUpTo_pow_le E k)]

/-- For `k ≥ 1` the primes in `(2^k, 2^(k+1)]` are exactly the dyadic block at `2^k`. -/
lemma Ioc_filter_prime_eq_dyadicBlock (k : ℕ) (hk : 1 ≤ k) :
    (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime =
      EllipticCoverage.M3Final.dyadicBlock (2 ^ k) := by
  ext p
  rw [Finset.mem_filter, Finset.mem_Ioc, EllipticCoverage.M3Final.mem_dyadicBlock]
  have hk2 : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  constructor
  · rintro ⟨⟨h1, h2⟩, hpp⟩
    refine ⟨le_of_lt h1, ?_, hpp, ?_⟩
    · have h2' : p ≤ 2 ^ k * 2 := by rwa [pow_succ] at h2
      rw [Nat.mul_comm]
      rcases lt_or_eq_of_le h2' with h | h
      · exact h
      · exfalso
        have hp2' : Nat.Prime (2 ^ (k + 1)) := by
          rw [pow_succ]; rw [← h]; exact hpp
        exact Nat.Prime.not_prime_pow (by omega) hp2'
    · intro hp2; subst hp2; omega
  · rintro ⟨h1, h2, hpp, hp2⟩
    have hlt : 2 ^ k < p := by
      rcases lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso
        have hpk : Nat.Prime (2 ^ k) := by rw [h]; exact hpp
        have hk1 : k = 1 := Nat.Prime.eq_one_of_pow hpk
        subst hk1
        exact hp2 (by simpa using h.symm)
    refine ⟨⟨hlt, ?_⟩, hpp⟩
    rw [pow_succ, Nat.mul_comm]
    exact le_of_lt h2

/-- Primes in `[1, 2^k]` form a subset of those in `[1, 2^(k+1)]`. -/
lemma primeUpTo_pow_le (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ k) ⊆
      EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ (k + 1)) := by
  intro p hp
  rw [EllipticCoverage.M3DensityAssembly.mem_primeUpTo] at hp ⊢
  obtain ⟨hpIcc, hpp⟩ := hp
  refine ⟨?_, hpp⟩
  rw [Finset.mem_Icc] at hpIcc ⊢
  exact ⟨hpIcc.1, le_trans hpIcc.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩

/-- For `k ≥ 1`, `blockPrimeCount k` is the cardinality of the dyadic block. -/
lemma blockPrimeCount_eq_dyadicBlock_card (k : ℕ) (hk : 1 ≤ k) :
    EllipticCoverage.M3DensityAssembly.blockPrimeCount k =
      (EllipticCoverage.M3Final.dyadicBlock (2 ^ k)).card := by
  rw [EllipticCoverage.M3DensityAssembly.blockPrimeCount,
    ← Finset.card_sdiff_of_subset (primeUpTo_pow_le k)]
  congr 1
  rw [← Ioc_filter_prime_eq_dyadicBlock k hk]
  ext p
  rw [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primeUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primeUpTo, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h1, hN⟩, hpp⟩, hnot⟩
    refine ⟨⟨?_, ?_⟩, hpp⟩
    · by_contra hle
      push Not at hle
      exact hnot ⟨⟨h1, hle⟩, hpp⟩
    · omega
  · rintro ⟨⟨h1, hN⟩, hpp⟩
    refine ⟨⟨⟨by omega, ?_⟩, hpp⟩, ?_⟩
    · omega
    · rintro ⟨⟨h1', hN'⟩, _⟩
      omega

/-- The set of bad primes of the dyadic block, as a finset. -/
noncomputable def dyadicBadFinset (E : Set ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (EllipticCoverage.M3Final.dyadicBlock (2 ^ k)).filter (fun p => p ∈ E)

/-- The bad block count is bounded by the count of bad primes in the corresponding
dyadic block. -/
lemma blockBadCount_le_dyadicBadFinset (E : Set ℕ) (k : ℕ) (hk : 1 ≤ k) :
    EllipticCoverage.M3DensityAssembly.blockBadCount E k ≤ (dyadicBadFinset E k).card := by
  classical
  rw [blockBadCount_eq_card_sdiff]
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primesInUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primesInUpTo, Finset.mem_Icc,
    Finset.mem_Icc] at hp
  obtain ⟨⟨hpIcc, hpp, hpE⟩, hpnot⟩ := hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hpN : p ≤ 2 ^ (k + 1) := hpIcc.2
  have hgt : 2 ^ k < p := by
    by_contra hle
    push Not at hle
    exact hpnot ⟨⟨hp1, hle⟩, hpp, hpE⟩
  rw [dyadicBadFinset, Finset.mem_filter, EllipticCoverage.M3Final.mem_dyadicBlock]
  refine ⟨⟨le_of_lt hgt, ?_, hpp, ?_⟩, hpE⟩
  · rw [pow_succ] at hpN
    rw [Nat.mul_comm]
    rcases lt_or_eq_of_le hpN with h | h
    · exact h
    · exfalso
      have hp2' : Nat.Prime (2 ^ (k + 1)) := by
        rw [pow_succ]; rw [← h]; exact hpp
      exact Nat.Prime.not_prime_pow (by omega) hp2'
  · intro h2
    subst h2
    have hk2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    omega

/-! ## Lipschitz regularity of the interval error -/

/-- For a prime `p` and fixed `x`, the equation `y^2 = curvePoly a b x` has at most
two solutions `y : ZMod p`; hence every fiber contributes at most `2` points. -/
lemma curvePointCount_le_two (p : ℕ) [Fact p.Prime] (a b : ℤ) (x : ℤ) :
    EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b x ≤ 2 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [EllipticCoverage.M2SizeVarianceModel.curvePointCount, Set.toFinset_ofPred]
  by_cases hne :
      (Finset.univ.filter
        (fun y : ZMod p =>
          y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p))) = ∅
  · rw [hne]; simp
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hy0' : y0 ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p) :=
      (Finset.mem_filter.mp hy0).2
    have hsub :
        (Finset.univ.filter
          (fun y : ZMod p =>
            y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p)))
          ⊆ ({y0, -y0} : Finset (ZMod p)) := by
      intro y hy
      have hy' : y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p) :=
        (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h : (y - y0) * (y + y0) = 0 := by
        have e : (y - y0) * (y + y0) = y ^ 2 - y0 ^ 2 := by ring
        rw [e, hy', hy0']; ring
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    calc
      (Finset.univ.filter
        (fun y : ZMod p =>
          y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p))).card
          ≤ ({y0, -y0} : Finset (ZMod p)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- One-step recursion for the interval point count. -/
lemma intervalPointCount_succ (p : ℕ) [Fact p.Prime] (a b : ℤ) (X : ℕ) :
    EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (X + 1)
      = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X +
        EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b ((X : ℤ) + 1) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold EllipticCoverage.M2SizeVarianceModel.intervalPointCount
  rw [show ((X + 1 : ℕ) : ℤ) = (X : ℤ) + 1 by push_cast; ring]
  have hmem : ((X : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (X : ℤ) := by
    rw [Finset.mem_Icc]; omega
  rw [← insert_Icc_right_eq_Icc_add_one (a := (1 : ℤ)) (b := (X : ℤ)) (by omega),
    Finset.sum_insert hmem, add_comm]

/-- The interval error `card - X` changes by at most `1` per unit step, hence is
`1`-Lipschitz. -/
lemma intervalPointCount_error_lipschitz (p : ℕ) [Fact p.Prime] (a b : ℤ)
    {Y Y' : ℕ} (h : Y ≤ Y') :
    |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y' : ℤ) - (Y' : ℤ)) -
      ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))| ≤
      (Y' : ℤ) - (Y : ℤ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ d Y : ℕ,
      |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
          ((Y + d : ℕ) : ℤ)) -
        ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))| ≤
        (d : ℤ) := by
    intro d
    induction d with
    | zero => intro Y; simp
    | succ d ih =>
      intro Y
      have hstep :
          |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
              ((Y + d : ℕ) : ℤ))| ≤ 1 := by
        have hsucc :
            EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1)
              = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) +
                EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b
                  (((Y + d : ℕ) : ℤ) + 1) := by
          rw [show Y + d + 1 = (Y + d) + 1 by omega, intervalPointCount_succ]
        rw [hsucc]
        set c : ℕ := EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b
          (((Y + d : ℕ) : ℤ) + 1) with hc
        have hc1 : (c : ℤ) ≤ 2 := by
          rw [hc]; exact_mod_cast curvePointCount_le_two p a b _
        have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
        have hArith :
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) + c : ℕ) : ℤ) -
                ((Y + d + 1 : ℕ) : ℤ) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ)) = (c : ℤ) - 1 := by
          push_cast; ring
        rw [hArith, abs_le]
        constructor <;> linarith
      have hprev := ih Y
      rw [show Y + (d + 1) = Y + d + 1 by omega]
      have harg :
          ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))
          = (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                ((Y + d + 1 : ℕ) : ℤ)) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ))) +
            (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ)) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))) :=
        by ring
      calc
        |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))|
            = |(((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                  ((Y + d + 1 : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ))) +
              (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ)))|
              := by rw [harg]
        _ ≤ |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                  ((Y + d + 1 : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ))| +
              |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))|
              := abs_add_le _ _
        _ ≤ 1 + d := add_le_add hstep hprev
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  have hYd : ((Y + d : ℕ) : ℤ) - (Y : ℤ) = (d : ℤ) := by push_cast; ring
  rw [hYd]
  exact key d Y

/-! ## Dilation bridge: the dilated interval point set is a plain interval count -/

/-- Goodness is preserved by the dilation `(A, B) ↦ (A u⁴, B u⁶)` as long as `p ∤ u`. -/
lemma isGoodPrime_dilate {A B : ℤ} {p : ℕ} (h : IsGoodPrime A B p)
    {u : ℕ} (hu : ¬ (p : ℤ) ∣ (u : ℤ)) :
    IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p := by
  haveI : Fact p.Prime := ⟨h.1⟩
  refine ⟨h.1, h.2.1, ?_⟩
  intro hdvd
  have hdisc : (4 * (A * (u : ℤ) ^ 4) ^ 3 + 27 * (B * (u : ℤ) ^ 6) ^ 2)
      = (u : ℤ) ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
  have hcast : (((4 * (A * (u : ℤ) ^ 4) ^ 3 + 27 * (B * (u : ℤ) ^ 6) ^ 2 : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [hdisc] at hcast
  push_cast at hcast
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h0
    apply hu
    have hz : ((u : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) p).mp hz
  have hd0 : (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) ≠ 0 :=
    goodPrime_disc_ne_zero A B p h
  exact (mul_ne_zero (pow_ne_zero 12 hu0) hd0) hcast

/-- For a good prime, the dilated interval point set is exactly the interval point count
attached to the dilated coefficients. -/
lemma card_dilatedIntervalPoints_eq (A B : ℤ) (p : ℕ) [Fact p.Prime] (u Y : ℕ)
    (h : IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p) (hY : Y < p) :
    (dilatedIntervalPoints A B p u Y).card
      = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p
          (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y := by
  unfold dilatedIntervalPoints
  exact card_intervalPoints_eq_intervalPointCount (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p h hY

/-! ## The monotone sandwich mesh -/

/-- Mesh step for spanning `[X_minus, X_plus]`: about `X_minus / (4 (log 2P)^2)`. -/
noncomputable def meshStep (T : ℝ) (Xm : ℕ) : ℕ :=
  max 1 (Nat.floor ((Xm : ℝ) / (4 * T ^ 2)))

/-- Number of mesh points in `[X_minus, X_plus]`. -/
noncomputable def meshCount (T : ℝ) (Xm Xp : ℕ) : ℕ :=
  (Xp - Xm) / meshStep T Xm + 1

/-- The `j`-th mesh point. -/
noncomputable def meshPoint (T : ℝ) (Xm j : ℕ) : ℕ :=
  Xm + j * meshStep T Xm

lemma meshStep_pos (T : ℝ) (Xm : ℕ) : 0 < meshStep T Xm :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma meshStep_le (T : ℝ) (Xm : ℕ) (hT : 0 < T) (h4 : 4 * T ^ 2 ≤ (Xm : ℝ)) :
    (meshStep T Xm : ℝ) ≤ (Xm : ℝ) / (4 * T ^ 2) := by
  unfold meshStep
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · rw [le_div_iff₀ (by positivity)]; simpa using h4
  · exact Nat.floor_le (by positivity)

lemma meshPoint_index_le (T : ℝ) (Xm Y : ℕ) (hXY : Xm ≤ Y) :
    meshPoint T Xm ((Y - Xm) / meshStep T Xm) ≤ Y := by
  unfold meshPoint
  have hdiv : ((Y - Xm) / meshStep T Xm) * meshStep T Xm ≤ Y - Xm :=
    Nat.div_mul_le_self _ _
  omega

lemma lt_meshPoint_index_succ (T : ℝ) (Xm Y : ℕ) :
    Y < meshPoint T Xm ((Y - Xm) / meshStep T Xm + 1) := by
  unfold meshPoint
  have hstep : 0 < meshStep T Xm := meshStep_pos T Xm
  have hkey : Y - Xm < ((Y - Xm) / meshStep T Xm + 1) * meshStep T Xm := by
    have hdm := Nat.div_add_mod (Y - Xm) (meshStep T Xm)
    have hmod := Nat.mod_lt (Y - Xm) hstep
    have hlt : (Y - Xm) % meshStep T Xm < meshStep T Xm := hmod
    have hEq : (Y - Xm) / meshStep T Xm * meshStep T Xm + (Y - Xm) % meshStep T Xm
        = Y - Xm := by rw [mul_comm]; exact hdm
    have hExpand : ((Y - Xm) / meshStep T Xm + 1) * meshStep T Xm
        = (Y - Xm) / meshStep T Xm * meshStep T Xm + meshStep T Xm := by ring
    rw [hExpand]
    omega
  have hbase : Y ≤ Xm + (Y - Xm) := by omega
  nlinarith [hkey, hstep]

lemma meshIndex_lt_count (T : ℝ) (Xm Xp Y : ℕ) (hYX : Y ≤ Xp) :
    (Y - Xm) / meshStep T Xm < meshCount T Xm Xp := by
  unfold meshCount
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hYX Xm))

/-! ## Monotonicity of the dyadic endpoints -/

lemma X_minus_mono {P p m : ℕ} (h : P ≤ p) : X_minus P m ≤ X_minus p m := by
  unfold X_minus
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

lemma Xp_le_X_plus {P p m : ℕ} (h : p ≤ 2 * P) :
    Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) ≤ X_plus P m := by
  unfold X_plus
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

lemma X_minus_pos {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m) : 0 < X_minus P m := by
  unfold X_minus
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have h2 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hrpow : (1 : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    have := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) h1 h2
    simpa [Real.one_rpow] using this
  have hfl : (1 : ℕ) ≤ Nat.floor ((P : ℝ) ^ (1 / (m : ℝ))) :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) by simpa using hrpow)
  omega

lemma X_plus_le_four_X_minus {P m : ℕ} (hm : 1 ≤ m) (hXm : 1 ≤ X_minus P m) :
    X_plus P m ≤ 4 * X_minus P m := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfloor_le : (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
    unfold X_plus
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hsplit : ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))
      = (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ)) := by
    rw [show (((2 * P : ℕ) : ℝ)) = (2 : ℝ) * (P : ℝ) by push_cast; ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  have htwo : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ 2 := by
    have hle1 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast hm
    exact Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hle1
  have hPle : (P : ℝ) ^ (1 / (m : ℝ)) ≤ (X_minus P m : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / (m : ℝ)))
    unfold X_minus
    linarith
  have hXm1 : (1 : ℝ) ≤ (X_minus P m : ℝ) := by exact_mod_cast hXm
  have hstep : (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ))
      ≤ 2 * ((X_minus P m : ℝ) + 1) := by
    have := mul_le_mul htwo hPle (by positivity) (by norm_num)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hbound : (X_plus P m : ℝ) ≤ 4 * (X_minus P m : ℝ) := by
    calc (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := hfloor_le
      _ = (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ)) := hsplit
      _ ≤ 2 * ((X_minus P m : ℝ) + 1) := hstep
      _ ≤ 4 * (X_minus P m : ℝ) := by nlinarith [hXm1]
  exact_mod_cast hbound

end EllipticCoverage.M4Size

namespace EllipticCoverage.M4Size

open Filter Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Core

/-! ## Arithmetic helpers for the mesh transfer -/

/-- For `p ≥ 2` and `m ≥ 2`, `⌊p^(1/m)⌋ < p`. -/
lemma floor_rpow_inv_lt_self (p m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) :
    Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) < p := by
  rw [Nat.floor_lt (by positivity)]
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ hm0]
    nlinarith
  have hmono : (p : ℝ) ^ (1 / (m : ℝ)) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hp1) hle
  have hsqrt : (p : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (p : ℝ) :=
    (Real.sqrt_eq_rpow (p : ℝ)).symm
  rw [hsqrt] at hmono
  have hs : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp0)
  have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  nlinarith

lemma meshPoint_succ (T : ℝ) (Xm j : ℕ) :
    meshPoint T Xm (j + 1) = meshPoint T Xm j + meshStep T Xm := by
  unfold meshPoint
  ring

/-- `meshStep` is at least `Xm/(8 T^2)` provided `8 T^2 ≤ Xm`. -/
lemma meshStep_ge (T : ℝ) (Xm : ℕ) (hT0 : 0 < T)
    (hXm : 8 * T ^ 2 ≤ (Xm : ℝ)) :
    (Xm : ℝ) / (8 * T ^ 2) ≤ (meshStep T Xm : ℝ) := by
  have h4T : (0 : ℝ) < 4 * T ^ 2 := by positivity
  have hx2 : (2 : ℝ) ≤ (Xm : ℝ) / (4 * T ^ 2) := by
    rw [le_div_iff₀ h4T]
    have e : (2 : ℝ) * (4 * T ^ 2) = 8 * T ^ 2 := by ring
    rw [e]; exact hXm
  have hfl : (Xm : ℝ) / (4 * T ^ 2) - 1 <
      ((Nat.floor ((Xm : ℝ) / (4 * T ^ 2)) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((Xm : ℝ) / (4 * T ^ 2))
    linarith
  have hhalf : (Xm : ℝ) / (8 * T ^ 2) ≤ (Xm : ℝ) / (4 * T ^ 2) - 1 := by
    have hden : (0 : ℝ) < 8 * T ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have e : ((Xm : ℝ) / (4 * T ^ 2) - 1) * (8 * T ^ 2) = 2 * (Xm : ℝ) - 8 * T ^ 2 := by
      field_simp
      ring
    rw [e]
    linarith
  have hle : (Xm : ℝ) / (8 * T ^ 2) ≤
      ((Nat.floor ((Xm : ℝ) / (4 * T ^ 2)) : ℕ) : ℝ) := le_trans hhalf (le_of_lt hfl)
  unfold meshStep
  rw [Nat.cast_max]
  exact le_trans hle (le_max_right _ _)

/-- `meshCount` is at most `33 T^2` once `8 T^2 ≤ Xm` and `Xp ≤ 4 Xm`. -/
lemma meshCount_le (T : ℝ) (Xm Xp : ℕ) (hT0 : 0 < T) (hT1 : 1 ≤ T)
    (hXm8 : 8 * T ^ 2 ≤ (Xm : ℝ)) (hXp4 : (Xp : ℝ) ≤ 4 * (Xm : ℝ))
    (hXmpos : 0 < (Xm : ℝ)) :
    (meshCount T Xm Xp : ℝ) ≤ 33 * T ^ 2 := by
  have hstep := meshStep_ge T Xm hT0 hXm8
  have hsteppos : (0 : ℝ) < (meshStep T Xm : ℝ) := by exact_mod_cast meshStep_pos T Xm
  have hdenpos : (0 : ℝ) < (Xm : ℝ) / (8 * T ^ 2) := div_pos hXmpos (by positivity)
  have hcast : (((Xp - Xm) / meshStep T Xm : ℕ) : ℝ) ≤
      ((Xp - Xm : ℕ) : ℝ) / (meshStep T Xm : ℝ) := Nat.cast_div_le
  have hnm : ((Xp - Xm : ℕ) : ℝ) ≤ (Xp : ℝ) := by
    have : (Xp - Xm : ℕ) ≤ Xp := Nat.sub_le _ _
    exact_mod_cast this
  have hnumle : ((Xp - Xm : ℕ) : ℝ) ≤ 4 * (Xm : ℝ) := le_trans hnm hXp4
  have hq1 : ((Xp - Xm : ℕ) : ℝ) / (meshStep T Xm : ℝ) ≤
      ((Xp - Xm : ℕ) : ℝ) / ((Xm : ℝ) / (8 * T ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) hdenpos hstep
  have hq2 : ((Xp - Xm : ℕ) : ℝ) / ((Xm : ℝ) / (8 * T ^ 2)) ≤ 32 * T ^ 2 := by
    rw [div_le_iff₀ hdenpos]
    have e : (32 * T ^ 2) * ((Xm : ℝ) / (8 * T ^ 2)) = 4 * (Xm : ℝ) := by
      field_simp
      ring
    rw [e]
    exact hnumle
  have hcnt : (meshCount T Xm Xp : ℝ) =
      (((Xp - Xm) / meshStep T Xm : ℕ) : ℝ) + 1 := by
    unfold meshCount
    push_cast
    ring
  rw [hcnt]
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  linarith

/-! ## Eventual numerical setup -/

/-- Uniform eventual hypotheses for all admissible `m` and `u`. -/
lemma eventually_mesh_core (K L : ℝ) (hK : 0 < K) (hL : 0 ≤ L) :
    ∀ᶠ P : ℕ in atTop,
      400000 ≤ P ∧
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
        ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L →
          8 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ (X_minus P m : ℝ) ∧
          (Real.log (2 * (P : ℝ))) ^ (2 * L) ≤ (X_minus P m : ℝ) ∧
          (u : ℝ) ^ 2 ≤ (X_minus P m : ℝ) ∧
          X_plus P m < P ∧
          2 ≤ Real.log (2 * (P : ℝ)) ∧
          1 ≤ X_minus P m := by
  have h8 : ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      8 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ (X_minus P m : ℝ) := by
    have h := eventually_const_mul_log_rpow_le_X_minus K 8 2 hK (by norm_num)
    simpa [Real.rpow_natCast] using h
  have h2L : ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (Real.log (2 * (P : ℝ))) ^ (2 * L) ≤ (X_minus P m : ℝ) := by
    have h := eventually_const_mul_log_rpow_le_X_minus K 1 (2 * L) hK (by norm_num)
    simpa using h
  have hdil : ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L →
      (u : ℝ) ^ 2 ≤ (X_minus P m : ℝ) ∧ X_plus P m < P :=
    eventually_dilation_admissible K L hK hL
  have hP : ∀ᶠ P : ℕ in atTop, 400000 ≤ P := eventually_ge_atTop 400000
  have hT2 : ∀ᶠ P : ℕ in atTop, 2 ≤ Real.log (2 * (P : ℝ)) := by
    have htend : Tendsto (fun P : ℕ => Real.log (2 * (P : ℝ))) atTop atTop := by
      apply Real.tendsto_log_atTop.comp
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    exact htend.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [h8, h2L, hdil, hP, hT2] with P h8P h2LP hdilP hPP hT2P
  refine ⟨hPP, ?_⟩
  intro m hm hrange u hu huL
  refine ⟨h8P m hm hrange, h2LP m hm hrange, (hdilP m hm hrange u hu huL).1,
    (hdilP m hm hrange u hu huL).2, hT2P, ?_⟩
  have hpos : 0 < X_minus P m := X_minus_pos (P := P) (m := m) (by omega) (by omega)
  omega

/-! ## Sandwich transfer: from `Xp` down to the mesh point -/

/-- If the interval error at `Xp = ⌊p^(1/m)⌋` exceeds `8 Xp / (log p)^2`, then at the
mesh point just below `Xp` the interval error is at least `Y / (log (2P))^2`. -/
lemma mesh_deviation_witness (a b : ℤ) (p m P : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) (hp2P : p ≤ 2 * P)
    (hXm : X_minus P m ≤ Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))
    (hT0 : 0 < Real.log (2 * (P : ℝ)))
    (hXm4 : 4 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ (X_minus P m : ℝ))
    (hdev : 8 * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
      abs ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))) : ℝ) -
        (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ))) :
    ∃ j : ℕ,
      j < meshCount (Real.log (2 * (P : ℝ))) (X_minus P m) (X_plus P m) ∧
      meshPoint (Real.log (2 * (P : ℝ))) (X_minus P m) j < p ∧
      (meshPoint (Real.log (2 * (P : ℝ))) (X_minus P m) j : ℝ) /
          (Real.log (2 * (P : ℝ))) ^ 2 ≤
        abs ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b
              (meshPoint (Real.log (2 * (P : ℝ))) (X_minus P m) j) : ℝ) -
          (meshPoint (Real.log (2 * (P : ℝ))) (X_minus P m) j : ℝ)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set T : ℝ := Real.log (2 * (P : ℝ)) with hT
  set Xm : ℕ := X_minus P m with hXmdef
  set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
  set st : ℕ := meshStep T Xm with hst
  set j0 : ℕ := (Xp - Xm) / st with hj0
  set Y : ℕ := meshPoint T Xm j0 with hYdef
  have hXmXp : Xm ≤ Xp := by rw [hXmdef, hXpdef]; exact hXm
  have hXp_le_Xpl : Xp ≤ X_plus P m := by
    rw [hXpdef]; exact Xp_le_X_plus hp2P
  have hjlt : j0 < meshCount T Xm (X_plus P m) := by
    have h1 : j0 < meshCount T Xm Xp := by
      rw [hj0]; exact meshIndex_lt_count T Xm Xp Xp (le_refl Xp)
    have h2 : meshCount T Xm Xp ≤ meshCount T Xm (X_plus P m) := by
      unfold meshCount
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hXp_le_Xpl Xm)) 1
    exact lt_of_lt_of_le h1 h2
  have hYXp : Y ≤ Xp := by
    rw [hYdef, hj0]
    exact meshPoint_index_le T Xm Xp hXmXp
  have hYp : Y < p := by
    have hXpp : Xp < p := by rw [hXpdef]; exact floor_rpow_inv_lt_self p m hp2 hm
    exact lt_of_le_of_lt hYXp hXpp
  have hTpos : 0 < T := hT0
  have hT'pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
  have hT'2le : (Real.log (p : ℝ)) ^ 2 ≤ T ^ 2 := by
    have hlog : Real.log (p : ℝ) ≤ T := by
      rw [hT]; exact Real.log_le_log (by positivity) (by exact_mod_cast hp2P)
    nlinarith [hT'pos, hTpos, hlog]
  have hT2pos : (0 : ℝ) < T ^ 2 := by positivity
  have hYle : (Y : ℝ) ≤ (Xp : ℝ) := by exact_mod_cast hYXp
  have hXmle : (Xm : ℝ) ≤ (Xp : ℝ) := by exact_mod_cast hXmXp
  have hstep_le : (st : ℝ) ≤ (Xm : ℝ) / (4 * T ^ 2) := by
    rw [hst]; exact meshStep_le T Xm hTpos (by rw [hXmdef]; exact hXm4)
  have hstep_le_Xp : (st : ℝ) ≤ (Xp : ℝ) / (4 * T ^ 2) :=
    le_trans hstep_le (div_le_div_of_nonneg_right hXmle (by positivity))
  have hY_succ : meshPoint T Xm (j0 + 1) = Y + st := by
    rw [hYdef, hst]; exact meshPoint_succ T Xm j0
  have hlt := lt_meshPoint_index_succ T Xm Xp
  rw [← hj0] at hlt
  have hlt' : Xp < Y + st := by rw [hY_succ] at hlt; exact hlt
  have hXpYlt : (Xp : ℝ) - (Y : ℝ) < (st : ℝ) := by
    have : (Xp : ℝ) < (Y : ℝ) + (st : ℝ) := by exact_mod_cast hlt'
    linarith
  set D1 : ℝ := ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Xp : ℕ) : ℝ) - (Xp : ℝ) with hD1
  set D2 : ℝ := ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℕ) : ℝ) - (Y : ℝ) with hD2
  have hdev' : 8 * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 < |D1| := by
    simpa [hD1, hXpdef] using hdev
  have hlip := intervalPointCount_error_lipschitz p a b hYXp
  have hR : |D1 - D2| ≤ (Xp : ℝ) - (Y : ℝ) := by
    rw [hD1, hD2]
    exact_mod_cast hlip
  have htri : |D1| ≤ |D2| + ((Xp : ℝ) - (Y : ℝ)) := by
    have h := abs_add_le (D1 - D2) D2
    have he : D1 = (D1 - D2) + D2 := by ring
    rw [he]
    linarith [h, hR]
  have hbound : (Y : ℝ) / T ^ 2 ≤ |D2| := by
    have hYle' : (Y : ℝ) / T ^ 2 ≤ (Xp : ℝ) / T ^ 2 :=
      div_le_div_of_nonneg_right hYle (by positivity)
    have h31 : (Xp : ℝ) / T ^ 2 ≤ (31 / 4) * ((Xp : ℝ) / T ^ 2) := by
      have hnn : 0 ≤ (Xp : ℝ) / T ^ 2 := by positivity
      nlinarith
    have heq : (31 / 4) * ((Xp : ℝ) / T ^ 2) =
        8 * ((Xp : ℝ) / T ^ 2) - (1 / 4) * ((Xp : ℝ) / T ^ 2) := by ring
    have hXp_div : 8 * ((Xp : ℝ) / T ^ 2) = 8 * (Xp : ℝ) / T ^ 2 := by ring
    have hXp_div4 : (1 / 4) * ((Xp : ℝ) / T ^ 2) = (Xp : ℝ) / (4 * T ^ 2) := by
      field_simp
    have hA : 8 * (Xp : ℝ) / T ^ 2 ≤ 8 * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hT'2le
    have h3 : 8 * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 - (st : ℝ) < |D2| := by
      linarith [hdev', htri, hXpYlt]
    calc (Y : ℝ) / T ^ 2 ≤ (Xp : ℝ) / T ^ 2 := hYle'
      _ ≤ (31 / 4) * ((Xp : ℝ) / T ^ 2) := h31
      _ = 8 * (Xp : ℝ) / T ^ 2 - (Xp : ℝ) / (4 * T ^ 2) := by rw [heq, hXp_div, hXp_div4]
      _ ≤ 8 * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 - (st : ℝ) := by linarith [hA, hstep_le_Xp]
      _ ≤ |D2| := le_of_lt h3
  refine ⟨j0, hjlt, hYp, ?_⟩
  simpa [hD2, hYdef, hXmdef, hT] using hbound

/-! ## Per-point quadratic lower bound -/

lemma intervalErrorSq_ge_of_dev (a b : ℤ) (p Y : ℕ) [Fact p.Prime] {T : ℝ}
    (hT : 0 < T)
    (hdev : (Y : ℝ) / T ^ 2 ≤
      abs ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℝ) - (Y : ℝ)))
    (hbw : ((EllipticCoverage.M2SizeVarianceModel.bucketWeight a b Y 1 : ℕ) : ℝ) ≤
      (Y : ℝ) / (2 * T ^ 2)) :
    ((Y : ℝ) / (2 * T ^ 2)) ^ 2 ≤ intervalErrorSq a b Y p := by
  have hp : p.Prime := Fact.out
  set d : ℝ := ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℕ) : ℝ) - (Y : ℝ) with hd
  set bw : ℝ := ((EllipticCoverage.M2SizeVarianceModel.bucketWeight a b Y 1 : ℕ) : ℝ) with hbwdef
  have hbwnn : 0 ≤ bw := by rw [hbwdef]; positivity
  set t : ℝ := (Y : ℝ) / T ^ 2 with ht
  have ht_eq : (Y : ℝ) / (2 * T ^ 2) = t / 2 := by rw [ht]; field_simp
  have ht_nonneg : 0 ≤ t := by rw [ht]; positivity
  have hthalf : 0 ≤ t / 2 := by linarith
  have hdev' : t / 2 ≤ |d| := by
    have h1 : t ≤ |d| := by rw [ht, hd]; exact hdev
    linarith
  have hbw' : bw ≤ t / 2 := by
    have h : bw ≤ (Y : ℝ) / (2 * T ^ 2) := hbw
    rwa [ht_eq] at h
  have htri : t / 2 ≤ |d - bw| := by
    have hr := abs_sub_abs_le_abs_sub d bw
    rw [abs_of_nonneg hbwnn] at hr
    linarith [hr, hdev']
  have hsq : (t / 2) ^ 2 ≤ (d - bw) ^ 2 := by
    have hmul := mul_self_le_mul_self hthalf htri
    simpa [pow_two, sq_abs] using hmul
  simp only [intervalErrorSq, dite_eq_left hp]
  have hgoal : ((Y : ℝ) / (2 * T ^ 2)) ^ 2 = (t / 2) ^ 2 := by rw [ht_eq]
  rw [hgoal]
  have he : d - bw = ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℕ) : ℝ) - (Y : ℝ) -
      ((EllipticCoverage.M2SizeVarianceModel.bucketWeight a b Y 1 : ℕ) : ℝ) := by rw [hd, hbwdef]
  rwa [← he]

end EllipticCoverage.M4Size

namespace EllipticCoverage.M4Size

open Filter Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Core

/-! ## Bucket-weight bound and the per-triple Markov estimate -/

/-- If `2 C₁ ≤ log (2P)` and `(log (2P))^D ≤ Y` with `6 ≤ D`, then
`C₁ √Y ≤ Y / (2 (log (2P))^2)`. -/
lemma sqrt_mul_le_half {C₁ D T Y : ℝ}
    (hC₁ : 0 ≤ C₁) (hT1 : 1 ≤ T) (hTbig : 2 * C₁ ≤ T)
    (hY0 : 0 ≤ Y) (hY : T ^ D ≤ Y) (hD : 6 ≤ D) :
    C₁ * Real.sqrt Y ≤ Y / (2 * T ^ 2) := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTDpos : 0 < T ^ D := Real.rpow_pos_of_pos hT0 D
  have hYpos : 0 < Y := lt_of_lt_of_le hTDpos hY
  have hsqrtY : T ^ (D / 2) ≤ Real.sqrt Y := by
    have h1 : Real.sqrt (T ^ D) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY
    have h2 : Real.sqrt (T ^ D) = T ^ (D / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
      congr 1
      ring
    rwa [h2] at h1
  have hexp : T ≤ T ^ (D / 2 - 2) := by
    have hmono : T ^ (1 : ℝ) ≤ T ^ (D / 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    simpa using hmono
  have h2C : 2 * C₁ * T ^ 2 ≤ Real.sqrt Y := by
    have step1 : 2 * C₁ * T ^ 2 ≤ T ^ (D / 2 - 2) * T ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans hTbig hexp) (sq_nonneg T)
    have step2 : T ^ (D / 2 - 2) * T ^ 2 = T ^ (D / 2) := by
      have hnat : T ^ 2 = T ^ (((2 : ℕ) : ℝ)) := (Real.rpow_natCast T 2).symm
      rw [hnat, ← Real.rpow_add hT0]
      congr 1
      ring
    rw [step2] at step1
    exact le_trans step1 hsqrtY
  have hsqrt_nonneg : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hT2pos : 0 < 2 * T ^ 2 := by positivity
  have hfinal : C₁ * Real.sqrt Y * (2 * T ^ 2) ≤ Y := by
    have hm := mul_le_mul_of_nonneg_right h2C hsqrt_nonneg
    have hsq := Real.sq_sqrt hY0
    calc C₁ * Real.sqrt Y * (2 * T ^ 2)
        = (2 * C₁ * T ^ 2) * Real.sqrt Y := by ring
      _ ≤ Real.sqrt Y * Real.sqrt Y := hm
      _ = Y := by rw [← pow_two, hsq]
  rw [le_div_iff₀ hT2pos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hfinal

/-- A mesh point of the covering mesh stays below the right endpoint. -/
lemma meshPoint_le_Xp (T : ℝ) (Xm Xp j : ℕ) (hXmXp : Xm ≤ Xp)
    (hj : j < meshCount T Xm Xp) :
    meshPoint T Xm j ≤ Xp := by
  unfold meshCount at hj
  have hjle : j ≤ (Xp - Xm) / meshStep T Xm := Nat.lt_succ_iff.mp hj
  unfold meshPoint
  have hmul : j * meshStep T Xm ≤ Xp - Xm :=
    le_trans (Nat.mul_le_mul_right _ hjle) (Nat.div_mul_le_self _ _)
  have hsum : Xm + (Xp - Xm) = Xp := Nat.add_sub_of_le hXmXp
  omega

/-- Point-count deviation from the target size, with the prime hypothesis
guarded so that the expression makes sense for every `p`. -/
noncomputable def pointDev (a b : ℤ) (Y p : ℕ) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℕ) : ℝ) - (Y : ℝ)|
  else 0

/-- The fraction of block primes failing at a fixed mesh point `Y` is small. -/
lemma triple_dev_fraction_le
    (A B : ℤ) {H₀ C C₁ P₀ D : ℝ}
    (hH₀ : 0 ≤ H₀) (hC : 0 < C) (hC₁ : 0 < C₁)
    (hw : ∀ (X : ℕ) (a b d : ℤ), 1 ≤ X → |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 →
      |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 → d ≠ 0 →
      (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℝ)
        ≤ C₁ * (X : ℝ) ^ ((1 : ℝ) / 2))
    (hBurg : ∀ (P X : ℕ) (a b : ℤ), P₀ ≤ P → 1 ≤ X →
      (X : ℝ) ≤ 2 * Real.sqrt (P : ℝ) →
      |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 →
      (1 / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
        ∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
          intervalErrorSq a b X p ≤
        C * Real.log (P : ℝ) *
          ((X : ℝ) ^ ((3 : ℝ) / 2) + (X : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ))))
    {P Y u : ℕ} {T : ℝ}
    (hA : |(A : ℝ)| ≤ H₀) (hB : |(B : ℝ)| ≤ H₀)
    (hP400 : 400000 ≤ P) (hPP₀ : P₀ ≤ P)
    (hY1 : 1 ≤ (Y : ℝ)) (hYle : (Y : ℝ) ≤ 2 * Real.sqrt (P : ℝ))
    (hu2 : (u : ℝ) ^ 2 ≤ (Y : ℝ))
    (hT1 : 1 ≤ T) (hTbig : 2 * C₁ ≤ T)
    (hYlarge : T ^ D ≤ (Y : ℝ)) (hD : 6 ≤ D) :
    ((( EllipticCoverage.M3Final.dyadicBlock P).filter (fun p =>
        (Y : ℝ) / T ^ 2 ≤
          pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y p)).card : ℝ)
      / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)
    ≤ 4 * C * T ^ 4 * Real.log (P : ℝ) *
        ((Y : ℝ) ^ (-(1 / 2 : ℝ)) + (P : ℝ) ^ (-(1 / 128 : ℝ))) := by
  classical
  let a : ℤ := A * (u : ℤ) ^ 4
  let b : ℤ := B * (u : ℤ) ^ 6
  have hYposR : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one hY1
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hcoefA : |(a : ℝ)| ≤ H₀ * (Y : ℝ) ^ 2 := by
    have hcast : (a : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 := by
      dsimp [a]; push_cast; ring
    rw [hcast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)]
    rw [show (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 by ring]
    exact mul_le_mul hA (pow_le_pow_left₀ (by positivity) hu2 2) (by positivity) hH₀
  have hcoefB : |(b : ℝ)| ≤ H₀ * (Y : ℝ) ^ 3 := by
    have hcast : (b : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 := by
      dsimp [b]; push_cast; ring
    rw [hcast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)]
    rw [show (u : ℝ) ^ 6 = ((u : ℝ) ^ 2) ^ 3 by ring]
    exact mul_le_mul hB (pow_le_pow_left₀ (by positivity) hu2 3) (by positivity) hH₀
  have hbw_sqrt : (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b Y 1 : ℝ)
      ≤ C₁ * Real.sqrt (Y : ℝ) := by
    have h := hw Y a b 1 (by exact_mod_cast hY1) hcoefA hcoefB
      (by norm_num : (1 : ℤ) ≠ 0)
    simpa [Real.sqrt_eq_rpow] using h
  have hbw_half : (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b Y 1 : ℝ)
      ≤ (Y : ℝ) / (2 * T ^ 2) :=
    le_trans hbw_sqrt (sqrt_mul_le_half hC₁.le hT1 hTbig hYposR.le hYlarge hD)
  have hf_nonneg : ∀ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
      0 ≤ intervalErrorSq a b Y p := by
    intro p hp
    by_cases hpp : p.Prime
    · simp only [intervalErrorSq, dite_eq_left hpp]; positivity
    · simp only [intervalErrorSq, dite_eq_right hpp]; norm_num
  set devset : Finset ℕ := (EllipticCoverage.M3Final.dyadicBlock P).filter (fun p =>
      (Y : ℝ) / T ^ 2 ≤ pointDev a b Y p) with hdevset
  set errset : Finset ℕ := (EllipticCoverage.M3Final.dyadicBlock P).filter (fun p =>
      ((Y : ℝ) / (2 * T ^ 2)) ^ 2 ≤ intervalErrorSq a b Y p) with herrset
  have hsub : devset ⊆ errset := by
    intro p hp
    rw [hdevset, Finset.mem_filter] at hp
    obtain ⟨hpmem, hdevp⟩ := hp
    rw [herrset, Finset.mem_filter]
    refine ⟨hpmem, ?_⟩
    have hpp : p.Prime := (EllipticCoverage.M3Final.mem_dyadicBlock.mp hpmem).2.2.1
    letI : Fact p.Prime := ⟨hpp⟩
    have hdev' : (Y : ℝ) / T ^ 2 ≤
        |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℕ) : ℝ) -
          (Y : ℝ)| := by
      rw [pointDev, dite_eq_left hpp] at hdevp
      exact hdevp
    exact intervalErrorSq_ge_of_dev a b p Y hT0 hdev' hbw_half
  have hmarkov := EllipticCoverage.M3Final.card_filter_mul_le_sum
    (s := EllipticCoverage.M3Final.dyadicBlock P)
    (f := fun p => intervalErrorSq a b Y p) hf_nonneg
    (t := ((Y : ℝ) / (2 * T ^ 2)) ^ 2)
  have hmarkov' : (errset.card : ℝ) * ((Y : ℝ) / (2 * T ^ 2)) ^ 2 ≤
      ∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
        intervalErrorSq a b Y p := by
    simpa [herrset] using hmarkov
  have hcardle : (devset.card : ℝ) ≤ (errset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmulmono : (devset.card : ℝ) * ((Y : ℝ) / (2 * T ^ 2)) ^ 2 ≤
      (errset.card : ℝ) * ((Y : ℝ) / (2 * T ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_right hcardle (sq_nonneg _)
  have hblockpos : (0 : ℝ) < ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by
    exact_mod_cast EllipticCoverage.M3Final.dyadicBlock_card_pos P hP400
  have hburgP := hBurg P Y a b hPP₀ (by exact_mod_cast hY1) hYle hcoefA hcoefB
  have hsumbound :
      (∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
        intervalErrorSq a b Y p)
      ≤ (C * Real.log (P : ℝ) *
          ((Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by
    have hb : (1 / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) = 1 := by
      field_simp
    calc (∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
          intervalErrorSq a b Y p)
        = ((1 / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
            ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
            (∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
              intervalErrorSq a b Y p) := by rw [hb, one_mul]
      _ = (1 / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
            (∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P,
              intervalErrorSq a b Y p) *
            ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by ring
      _ ≤ (C * Real.log (P : ℝ) *
            ((Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
            ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) :=
          mul_le_mul_of_nonneg_right hburgP hblockpos.le
  have hkey : (devset.card : ℝ) * ((Y : ℝ) / (2 * T ^ 2)) ^ 2 ≤
      (C * Real.log (P : ℝ) *
        ((Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) :=
    le_trans (le_trans hmulmono hmarkov') hsumbound
  have ht2pos : (0 : ℝ) < ((Y : ℝ) / (2 * T ^ 2)) ^ 2 := by positivity
  have hdiv : (devset.card : ℝ) ≤
      ((C * Real.log (P : ℝ) *
        ((Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) /
        (((Y : ℝ) / (2 * T ^ 2)) ^ 2) := by
    rw [le_div_iff₀ ht2pos]
    exact hkey
  have hpow : (Y : ℝ) ^ ((3 : ℝ) / 2) =
      (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h : (3 : ℝ) / 2 = 2 + (-(1 / 2 : ℝ)) := by norm_num
    rw [h, Real.rpow_add hYposR]
    norm_num [Real.rpow_natCast]
  have hnum : (Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)) =
      (Y : ℝ) ^ 2 * ((Y : ℝ) ^ (-(1 / 2 : ℝ)) + (P : ℝ) ^ (-(1 / 128 : ℝ))) := by
    rw [hpow]; ring
  have hR : ((C * Real.log (P : ℝ) *
        ((Y : ℝ) ^ ((3 : ℝ) / 2) + (Y : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) /
        (((Y : ℝ) / (2 * T ^ 2)) ^ 2)
      = (4 * C * T ^ 4 * Real.log (P : ℝ) *
        ((Y : ℝ) ^ (-(1 / 2 : ℝ)) + (P : ℝ) ^ (-(1 / 128 : ℝ)))) *
        ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by
    rw [hnum]
    have hYne : (Y : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [div_le_iff₀ hblockpos]
  rw [← hR]
  exact hdiv

/-! ## The final union bound and limit -/

/-- Primes in a large dyadic block are good: their lower endpoint exceeds the
discriminant, so they cannot divide it. -/
lemma isGoodPrime_of_mem_dyadicBlock_of_large {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {P p : ℕ}
    (hdisc : (4 * A ^ 3 + 27 * B ^ 2).natAbs < P) (hP3 : 3 < P)
    (hp : p ∈ EllipticCoverage.M3Final.dyadicBlock P) :
    IsGoodPrime A B p := by
  obtain ⟨hPp, _, hpp, _⟩ := EllipticCoverage.M3Final.mem_dyadicBlock.mp hp
  refine ⟨hpp, by omega, ?_⟩
  intro hdvd
  have hle : p ≤ (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
    have hd := Int.natAbs_dvd_natAbs.mpr hdvd
    have hpos : 0 < (4 * A ^ 3 + 27 * B ^ 2).natAbs := Int.natAbs_pos.mpr hΔ
    have : (p : ℤ).natAbs ≤ (4 * A ^ 3 + 27 * B ^ 2).natAbs := Nat.le_of_dvd hpos hd
    simpa using this
  omega

/-- The right endpoint of a mesh with `m ≥ 2` is at most `2√P`. -/
lemma X_plus_le_two_sqrt {P m : ℕ} (hP1 : 1 ≤ P) (hm : 2 ≤ m) :
    (X_plus P m : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hP1R : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    nlinarith
  have hbase1 : (1 : ℝ) ≤ 2 * (P : ℝ) := by nlinarith
  have hXp : (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    show (Nat.floor (((2 * P : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ))) : ℝ) ≤ _
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hbase_eq : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
  rw [hbase_eq] at hXp
  have hmono : (2 * (P : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (2 * (P : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hbase1 hexp
  have hsqrt2 : (2 * (P : ℝ)) ^ ((1 : ℝ) / 2) = Real.sqrt (2 * (P : ℝ)) :=
    (Real.sqrt_eq_rpow _).symm
  rw [hsqrt2] at hmono
  have hsplit : Real.sqrt (2 * (P : ℝ)) = Real.sqrt 2 * Real.sqrt (P : ℝ) := by
    rw [show (2 * (P : ℝ)) = 2 * (P : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  rw [hsplit] at hmono
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsP : 0 ≤ Real.sqrt (P : ℝ) := Real.sqrt_nonneg _
  nlinarith [hXp, hmono, hs2, hsP]

/-- Negative half powers reverse the inequality. -/
lemma rpow_neg_half_le_of_ge {T D Y : ℝ} (hT1 : 1 ≤ T) (hD : 0 ≤ D)
    (hY : T ^ D ≤ Y) :
    Y ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(D / 2) : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTsqrt : T ^ (D / 2) ≤ Real.sqrt Y := by
    have h1 : Real.sqrt (T ^ D) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY
    have h2 : Real.sqrt (T ^ D) = T ^ (D / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
      congr 1
      ring
    rwa [h2] at h1
  have hTpos : 0 < T ^ (D / 2) := Real.rpow_pos_of_pos hT0 _
  have hYpos : 0 < Real.sqrt Y := lt_of_lt_of_le hTpos hTsqrt
  have hY0 : 0 < Y := Real.sqrt_pos.mp hYpos
  rw [Real.rpow_neg hY0.le, Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow Y]
  exact (inv_le_inv₀ hYpos hTpos).mpr hTsqrt

/-- If `0 < u < p` then `p` does not divide `u`. -/
lemma nat_not_dvd_of_lt {p u : ℕ} (hu : 0 < u) (h : u < p) : ¬ p ∣ u := by
  intro hd
  exact absurd (Nat.le_of_dvd hu hd) (by omega)

/-- Union card bound: if every fibre has cardinality at most `K`, the union has
cardinality at most `#s * K`. -/
lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) {K : ℝ} (hK : 0 ≤ K) (h : ∀ a ∈ s, ((f a).card : ℝ) ≤ K) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * K := by
  classical
  have h1 : ((s.biUnion f).card : ℝ) ≤ ∑ a ∈ s, ((f a).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s := s) (t := f)
  have h2 : ∑ a ∈ s, ((f a).card : ℝ) ≤ ∑ _a ∈ s, K := Finset.sum_le_sum h
  have h3 : ∑ _a ∈ s, K = (s.card : ℝ) * K := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Crude upper bound on the bad-block fraction produced by the mesh union bound. -/
noncomputable def meshBound (K L C D : ℝ) (P : ℕ) : ℝ :=
  let T := Real.log (2 * (P : ℝ))
  let M := Nat.floor (K * Real.log T)
  let U := Nat.floor (T ^ L)
  (M : ℝ) * (U : ℝ) * (33 * T ^ 2) *
    (4 * C * T ^ 4 * Real.log (P : ℝ) *
      (T ^ (-(D / 2)) + (P : ℝ) ^ (-(1 / 128 : ℝ))))

/-- Cardinality bound for the bad set of one dyadic block, obtained by the mesh
union bound.  All hypotheses are eventual facts supplied by the caller. -/
lemma bad_card_le
    {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K L C C₁ P₀ H₀ D : ℝ}
    (hK : 0 < K) (hL : 0 ≤ L) (hH₀ : 0 ≤ H₀)
    (hC : 0 < C) (hC₁ : 0 < C₁)
    (hw : ∀ (X : ℕ) (a b d : ℤ), 1 ≤ X → |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 →
        |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 → d ≠ 0 →
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℝ)
          ≤ C₁ * (X : ℝ) ^ ((1 : ℝ) / 2))
    (hBurg : ∀ (P' X : ℕ) (a b : ℤ), P₀ ≤ P' → 1 ≤ X →
        (X : ℝ) ≤ 2 * Real.sqrt (P' : ℝ) →
        |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 →
        (1 / ((EllipticCoverage.M3Final.dyadicBlock P').card : ℝ)) *
            ∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P', intervalErrorSq a b X p ≤
          C * Real.log (P' : ℝ) *
            ((X : ℝ) ^ ((3 : ℝ) / 2) + (X : ℝ) ^ 2 * (P' : ℝ) ^ (-(1 / 128 : ℝ))))
    (hA : |(A : ℝ)| ≤ H₀) (hB : |(B : ℝ)| ≤ H₀)
    {P k : ℕ} (hkP : P = 2 ^ k) (hP : 400000 ≤ P)
    (hdisc : (4 * A ^ 3 + 27 * B ^ 2).natAbs < P)
    (hT2 : 2 ≤ Real.log (2 * (P : ℝ)))
    (hTbig : 2 * C₁ ≤ Real.log (2 * (P : ℝ)))
    (hD : 6 ≤ D)
    (hcore : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
        ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L →
          8 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ (X_minus P m : ℝ) ∧
          (Real.log (2 * (P : ℝ))) ^ (2 * L) ≤ (X_minus P m : ℝ) ∧
          (u : ℝ) ^ 2 ≤ (X_minus P m : ℝ) ∧
          X_plus P m < P ∧
          2 ≤ Real.log (2 * (P : ℝ)) ∧
          1 ≤ X_minus P m)
    (hsuper : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
        (Real.log (2 * (P : ℝ))) ^ D ≤ (X_minus P m : ℝ))
    (hPP₀ : P₀ ≤ P) :
    ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ) ≤
      meshBound K L C D P * ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by
  classical
  set T : ℝ := Real.log (2 * (P : ℝ)) with hT
  set blk : Finset ℕ := EllipticCoverage.M3Final.dyadicBlock P with hblk
  set Bk : ℕ := blk.card with hBk
  set M : ℕ := Nat.floor (K * Real.log T) with hM
  set U : ℕ := Nat.floor (T ^ L) with hU
  set Rmax : ℝ := 4 * C * T ^ 4 * Real.log (P : ℝ) *
      (T ^ (-(D / 2)) + (P : ℝ) ^ (-(1 / 128 : ℝ))) with hR
  have hT2' : 2 ≤ T := by rw [hT]; exact hT2
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT2'
  have hT1 : 1 ≤ T := by linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hKT : 0 ≤ K * Real.log T := mul_nonneg hK.le hlogT0
  have hpR0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hlogP0 : 0 ≤ Real.log (P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))
  have hRmax0 : 0 ≤ Rmax := by
    rw [hR]
    have h4C : (0 : ℝ) ≤ 4 * C := by positivity
    have hT4 : (0 : ℝ) ≤ T ^ 4 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h4C hT4) hlogP0)
      (add_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hpR0 _))
  have hBk0 : (0 : ℝ) ≤ (Bk : ℝ) := by positivity
  have hBkpos : 0 < Bk := by
    rw [hBk, hblk]
    exact EllipticCoverage.M3Final.dyadicBlock_card_pos P hP
  have hKJ : (0 : ℝ) ≤ Rmax * (Bk : ℝ) := mul_nonneg hRmax0 hBk0
  have hKU0 : (0 : ℝ) ≤ 33 * T ^ 2 * (Rmax * (Bk : ℝ)) := by positivity
  have hKM0 : (0 : ℝ) ≤ (U : ℝ) * (33 * T ^ 2 * (Rmax * (Bk : ℝ))) := by positivity
  have hIcc1 : ((Finset.Icc 1 U).card : ℝ) ≤ (U : ℝ) := by
    rw [Nat.card_Icc]; simp
  have hIcc2 : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - 2 ≤ M)
  -- per-triple fibre bound
  have hper : ∀ m ∈ Finset.Icc 2 M, ∀ u ∈ Finset.Icc 1 U,
      ∀ j ∈ Finset.range (meshCount T (X_minus P m) (X_plus P m)),
        (((blk.filter (fun p =>
            (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
              pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (meshPoint T (X_minus P m) j) p)).card : ℝ) ≤ Rmax * (Bk : ℝ)) := by
    intro m hmMem u huMem j hjMem
    rw [Finset.mem_Icc] at hmMem huMem
    rw [Finset.mem_range] at hjMem
    obtain ⟨hm2, hmM⟩ := hmMem
    obtain ⟨hu1, huU⟩ := huMem
    have hmK' : (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) := by
      have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have h2 : (M : ℝ) ≤ K * Real.log T := by rw [hM]; exact Nat.floor_le hKT
      rw [hT] at h2
      exact le_trans h1 h2
    have hmKT : (m : ℝ) ≤ K * Real.log T := by rw [hT]; exact hmK'
    have huLe : (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L := by
      have h1 : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast huU
      have h2 : (U : ℝ) ≤ T ^ L := by rw [hU]; exact Nat.floor_le (by positivity)
      rw [hT] at h2
      exact le_trans h1 h2
    obtain ⟨hXm8, _hXm2L, hu2m, _hXpP, _hTc, hXm1⟩ := hcore m hm2 hmKT u hu1 huLe
    have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by
      exact_mod_cast (by omega : 0 < X_minus P m)
    have hXmXp : X_minus P m ≤ X_plus P m := by
      unfold X_minus X_plus
      apply Nat.floor_mono
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      push_cast
      nlinarith [hpR0]
    have hXm8' : 8 * T ^ 2 ≤ (X_minus P m : ℝ) := by rw [hT]; exact hXm8
    have hXp4 : (X_plus P m : ℝ) ≤ 4 * (X_minus P m : ℝ) := by
      exact_mod_cast X_plus_le_four_X_minus (by omega : 1 ≤ m) hXm1
    have hYm : X_minus P m ≤ meshPoint T (X_minus P m) j := by
      unfold meshPoint; omega
    have hY1 : (1 : ℝ) ≤ (meshPoint T (X_minus P m) j : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X_minus P m : ℝ) := by exact_mod_cast hXm1
      have h2 : (X_minus P m : ℝ) ≤ (meshPoint T (X_minus P m) j : ℝ) := by
        exact_mod_cast hYm
      linarith
    have hYle : (meshPoint T (X_minus P m) j : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
      have h1 : meshPoint T (X_minus P m) j ≤ X_plus P m :=
        meshPoint_le_Xp T (X_minus P m) (X_plus P m) j hXmXp hjMem
      exact le_trans (by exact_mod_cast h1)
        (X_plus_le_two_sqrt (by omega : 1 ≤ P) hm2)
    have hu2Y : (u : ℝ) ^ 2 ≤ (meshPoint T (X_minus P m) j : ℝ) :=
      le_trans hu2m (by exact_mod_cast hYm)
    have hYlarge : T ^ D ≤ (meshPoint T (X_minus P m) j : ℝ) := by
      have hs := hsuper m hm2 hmKT
      exact le_trans hs (by exact_mod_cast hYm)
    have hTbigT : 2 * C₁ ≤ T := by rw [hT]; exact hTbig
    have hfrac := triple_dev_fraction_le (Y := meshPoint T (X_minus P m) j) A B
      hH₀ hC hC₁ hw hBurg hA hB hP hPP₀ hY1 hYle hu2Y hT1 hTbigT hYlarge hD
    rw [← hblk, ← hBk] at hfrac
    have hYneg : (meshPoint T (X_minus P m) j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(D / 2)) :=
      rpow_neg_half_le_of_ge hT1 (by linarith : (0 : ℝ) ≤ D) hYlarge
    have hsumle : (meshPoint T (X_minus P m) j : ℝ) ^ (-(1 / 2 : ℝ)) +
        (P : ℝ) ^ (-(1 / 128 : ℝ)) ≤ T ^ (-(D / 2)) + (P : ℝ) ^ (-(1 / 128 : ℝ)) :=
      add_le_add hYneg le_rfl
    have h4C : (0 : ℝ) ≤ 4 * C := by positivity
    have hT4 : (0 : ℝ) ≤ T ^ 4 := by positivity
    have hcoef : (0 : ℝ) ≤ 4 * C * T ^ 4 * Real.log (P : ℝ) :=
      mul_nonneg (mul_nonneg h4C hT4) hlogP0
    have hRle : 4 * C * T ^ 4 * Real.log (P : ℝ) *
        ((meshPoint T (X_minus P m) j : ℝ) ^ (-(1 / 2 : ℝ)) +
          (P : ℝ) ^ (-(1 / 128 : ℝ))) ≤ Rmax := by
      rw [hR]
      exact mul_le_mul_of_nonneg_left hsumle hcoef
    have hfracR : (((blk.filter (fun p => (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
          pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
            (meshPoint T (X_minus P m) j) p)).card : ℝ) / (Bk : ℝ)) ≤ Rmax :=
      le_trans hfrac hRle
    have hBkposR : (0 : ℝ) < (Bk : ℝ) := by exact_mod_cast hBkpos
    exact (div_le_iff₀ hBkposR).mp hfracR
  -- the full union and its cardinality bound
  set Uall : Finset ℕ :=
    (Finset.Icc 2 M).biUnion (fun m =>
      (Finset.Icc 1 U).biUnion (fun u =>
        (Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
          blk.filter (fun p =>
            (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
              pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (meshPoint T (X_minus P m) j) p)))) with hUall
  have hUallcard : ((Uall.card : ℝ) ≤
      (M : ℝ) * (U : ℝ) * (33 * T ^ 2) * (Rmax * (Bk : ℝ))) := by
    rw [hUall]
    have hinner : ∀ m ∈ Finset.Icc 2 M,
        ((((Finset.Icc 1 U).biUnion (fun u =>
          (Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
            blk.filter (fun p =>
              (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
                pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                  (meshPoint T (X_minus P m) j) p)))).card : ℝ) ≤
          (U : ℝ) * (33 * T ^ 2 * (Rmax * (Bk : ℝ)))) := by
      intro m hmMem
      rw [Finset.mem_Icc] at hmMem
      obtain ⟨hm2, hmM⟩ := hmMem
      have hmK' : (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) := by
        have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
        have h2 : (M : ℝ) ≤ K * Real.log T := by rw [hM]; exact Nat.floor_le hKT
        rw [hT] at h2
        exact le_trans h1 h2
      have hmKT : (m : ℝ) ≤ K * Real.log T := by rw [hT]; exact hmK'
      have hTL1 : (1 : ℝ) ≤ T ^ L := Real.one_le_rpow hT1 hL
      obtain ⟨hXm8, _hXm2L, _hu2m, _hXpP, _hTc, hXm1⟩ :=
        hcore m hm2 hmK' 1 le_rfl (by simpa using hTL1)
      have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by
        exact_mod_cast (by omega : 0 < X_minus P m)
      have hXmXp : X_minus P m ≤ X_plus P m := by
        unfold X_minus X_plus
        apply Nat.floor_mono
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        push_cast
        nlinarith [hpR0]
      have hXm8' : 8 * T ^ 2 ≤ (X_minus P m : ℝ) := by rw [hT]; exact hXm8
      have hXp4 : (X_plus P m : ℝ) ≤ 4 * (X_minus P m : ℝ) := by
        exact_mod_cast X_plus_le_four_X_minus (by omega : 1 ≤ m) hXm1
      have hupper : ∀ u ∈ Finset.Icc 1 U,
          (((Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
            blk.filter (fun p =>
              (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
                pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                  (meshPoint T (X_minus P m) j) p))).card : ℝ) ≤
            33 * T ^ 2 * (Rmax * (Bk : ℝ)) := by
        intro u huMem
        have hfib : ∀ j ∈ Finset.range (meshCount T (X_minus P m) (X_plus P m)),
            (((blk.filter (fun p =>
              (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
                pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                  (meshPoint T (X_minus P m) j) p)).card : ℝ) ≤ Rmax * (Bk : ℝ)) := by
          intro j hj
          exact hper m (by rw [Finset.mem_Icc]; exact ⟨hm2, hmM⟩) u huMem j hj
        have h1 := card_biUnion_le_mul
          (Finset.range (meshCount T (X_minus P m) (X_plus P m)))
          (fun j => blk.filter (fun p =>
            (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
              pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (meshPoint T (X_minus P m) j) p)) hKJ hfib
        rw [Finset.card_range] at h1
        have hcount : (meshCount T (X_minus P m) (X_plus P m) : ℝ) ≤ 33 * T ^ 2 :=
          meshCount_le T _ _ hT0 hT1 hXm8' hXp4 hXmpos
        exact le_trans h1 (mul_le_mul_of_nonneg_right hcount hKJ)
      have h2 := card_biUnion_le_mul (Finset.Icc 1 U)
        (fun u => (Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
          blk.filter (fun p =>
            (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
              pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (meshPoint T (X_minus P m) j) p))) hKU0 hupper
      exact le_trans h2 (mul_le_mul_of_nonneg_right hIcc1 hKU0)
    have h3 := card_biUnion_le_mul (Finset.Icc 2 M)
      (fun m => (Finset.Icc 1 U).biUnion (fun u =>
        (Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
          blk.filter (fun p =>
            (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
              pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (meshPoint T (X_minus P m) j) p)))) hKM0 hinner
    calc (((Finset.Icc 2 M).biUnion (fun m => (Finset.Icc 1 U).biUnion (fun u =>
            (Finset.range (meshCount T (X_minus P m) (X_plus P m))).biUnion (fun j =>
              blk.filter (fun p =>
                (meshPoint T (X_minus P m) j : ℝ) / T ^ 2 ≤
                  pointDev (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                    (meshPoint T (X_minus P m) j) p))))).card : ℝ)
        ≤ ((Finset.Icc 2 M).card : ℝ) *
            ((U : ℝ) * (33 * T ^ 2 * (Rmax * (Bk : ℝ)))) := h3
      _ ≤ (M : ℝ) * ((U : ℝ) * (33 * T ^ 2 * (Rmax * (Bk : ℝ)))) :=
          mul_le_mul_of_nonneg_right hIcc2 hKM0
      _ = (M : ℝ) * (U : ℝ) * (33 * T ^ 2) * (Rmax * (Bk : ℝ)) := by ring
  -- the bad set is contained in the union
  have hdefn : dyadicBadFinset (sizeBadSet A B K L 8) k
      = blk.filter (fun p => p ∈ sizeBadSet A B K L 8) := by
    simp only [dyadicBadFinset]
    rw [← hkP, ← hblk]
  have hsub : dyadicBadFinset (sizeBadSet A B K L 8) k ⊆ Uall := by
    intro p hp
    rw [hdefn, Finset.mem_filter] at hp
    obtain ⟨hpblk, hpBad⟩ := hp
    rw [mem_sizeBadSet] at hpBad
    have hpblk' : p ∈ EllipticCoverage.M3Final.dyadicBlock P := by
      rw [← hblk]; exact hpblk
    obtain ⟨hPp, hp2P, hpprime, _hpne2⟩ :=
      EllipticCoverage.M3Final.mem_dyadicBlock.mp hpblk'
    have hgood : IsGoodPrime A B p :=
      isGoodPrime_of_mem_dyadicBlock_of_large hΔ hdisc (by omega : 3 < P) hpblk'
    rcases hpBad with hnotgood | ⟨hpfact, m, u, hm2, hmKbad, hu1, huLbad, hdevbad⟩
    · exact absurd hgood hnotgood
    · rw [hUall]
      have hlogp : Real.log (p : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
        apply Real.log_le_log
        · exact_mod_cast (by omega : 0 < p)
        · exact_mod_cast (le_of_lt hp2P)
      have hbase : (0 : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have huLbad' : (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L :=
        le_trans huLbad (Real.rpow_le_rpow hbase hlogp hL)
      have hloglog : Real.log (Real.log (p : ℝ)) ≤
          Real.log (Real.log (2 * (P : ℝ))) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast hpprime.one_lt)) hlogp
      have hmKbad' : (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) :=
        le_trans hmKbad (mul_le_mul_of_nonneg_left hloglog hK.le)
      have hmM : m ≤ M := by
        rw [hM]; apply Nat.le_floor; rw [hT]; exact hmKbad'
      have huU : u ≤ U := by
        rw [hU]; apply Nat.le_floor; rw [hT]; exact huLbad'
      obtain ⟨hXm8, _hXm2L, hu2m, _hXpP, _hTc, hXm1⟩ :=
        hcore m hm2 hmKbad' u hu1 huLbad'
      have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by
        exact_mod_cast (by omega : 0 < X_minus P m)
      have hXmXp : X_minus P m ≤ X_plus P m := by
        unfold X_minus X_plus
        apply Nat.floor_mono
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        push_cast
        nlinarith [hpR0]
      have hu2lt : u ^ 2 < p := by
        have h2 : X_minus P m < p := by omega
        have : (u : ℝ) ^ 2 < (p : ℝ) :=
          lt_of_le_of_lt hu2m (by exact_mod_cast h2)
        exact_mod_cast this
      have hultp : u < p := by
        by_contra hge
        push Not at hge
        have hp2u2 : p ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (Nat.zero_le p) hge 2
        have hp2 : p ≤ p ^ 2 := by nlinarith [hpprime.two_le]
        omega
      have hnotdvd_nat : ¬ p ∣ u := nat_not_dvd_of_lt (by omega : 0 < u) hultp
      have hnotdvd : ¬ (p : ℤ) ∣ (u : ℤ) := by
        intro hd
        exact hnotdvd_nat ((Int.natCast_dvd_natCast).mp hd)
      haveI : Fact p.Prime := hpfact
      have hdil : IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p :=
        isGoodPrime_dilate hgood hnotdvd
      have hXp_lt_p : Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) < p :=
        floor_rpow_inv_lt_self p m hpprime.two_le hm2
      have hcardEq := card_dilatedIntervalPoints_eq A B p u
        (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))) hdil hXp_lt_p
      have hdev' : 8 * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
          |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p
                (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
                (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))) : ℝ) -
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ))| := by
        have := hdevbad
        rw [hcardEq] at this
        exact this
      obtain ⟨j0, hjlt0, _hYp, hbound⟩ :=
        mesh_deviation_witness (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p m P hm2
          (le_of_lt hp2P) (X_minus_mono hPp) (by linarith : 0 < Real.log (2 * (P : ℝ)))
          (by nlinarith [hXm8] : 4 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ (X_minus P m : ℝ))
          hdev'
      rw [← hT] at hjlt0 hbound
      have hj0lt : j0 < meshCount T (X_minus P m) (X_plus P m) := hjlt0
      rw [Finset.mem_biUnion]
      refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_Icc]; exact ⟨hm2, hmM⟩
      · rw [Finset.mem_biUnion]
        refine ⟨u, ?_, ?_⟩
        · rw [Finset.mem_Icc]; exact ⟨hu1, huU⟩
        · rw [Finset.mem_biUnion]
          refine ⟨j0, ?_, ?_⟩
          · rw [Finset.mem_range]; exact hj0lt
          · rw [Finset.mem_filter]
            refine ⟨hpblk, ?_⟩
            rw [pointDev]
            split_ifs
            exact hbound
  have hcardmono : ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ) ≤
      (Uall.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmesh : meshBound K L C D P = (M : ℝ) * (U : ℝ) * (33 * T ^ 2) * Rmax := by
    simp only [meshBound, hT, hM, hU, hR]
  calc ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ)
      ≤ (Uall.card : ℝ) := hcardmono
    _ ≤ (M : ℝ) * (U : ℝ) * (33 * T ^ 2) * (Rmax * (Bk : ℝ)) := hUallcard
    _ = meshBound K L C D P * ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ) := by
        rw [hmesh]
        rw [← hblk, ← hBk]
        ring

/-! ## The dyadic limit of the mesh bound -/

/-- The logarithmic scale `log (2 * 2^k)` at the dyadic prime cutoffs. -/
private noncomputable def dyadicT (k : ℕ) : ℝ := Real.log (2 * ((2 ^ k : ℕ) : ℝ))

/-- The geometric decay base `2^(-1/128)` for the Burgess error term. -/
private noncomputable def dyadicQ : ℝ := (2 : ℝ) ^ (-(1 / 128 : ℝ))

private lemma dyadicT_eq_log (k : ℕ) : dyadicT k = Real.log (2 * (2 : ℝ) ^ k) := by
  simp only [dyadicT, Nat.cast_pow, Nat.cast_ofNat]

private lemma tendsto_dyadicT_atTop : Filter.Tendsto dyadicT Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Filter.Tendsto (fun k : ℕ => 2 * ((2 : ℝ) ^ k)) Filter.atTop Filter.atTop :=
    hpow.const_mul_atTop (by norm_num)
  have hfun : dyadicT = (fun k : ℕ => Real.log (2 * (2 : ℝ) ^ k)) := by
    funext k; exact dyadicT_eq_log k
  rw [hfun]
  have hcomp := Real.tendsto_log_atTop.comp h2
  have hcomp' : (Real.log ∘ (fun k : ℕ => 2 * (2 : ℝ) ^ k)) =
      (fun k : ℕ => Real.log (2 * (2 : ℝ) ^ k)) := rfl
  rw [hcomp'] at hcomp
  exact hcomp

private lemma dyadicT_eq (k : ℕ) : dyadicT k = ((k : ℝ) + 1) * Real.log 2 := by
  rw [dyadicT_eq_log]
  have h : (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [h, Real.log_pow]
  push_cast
  ring

private lemma dyadicT_pos (k : ℕ) : 0 < dyadicT k := by
  rw [dyadicT_eq]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  positivity

private lemma dyadicT_le (k : ℕ) : dyadicT k ≤ (k : ℝ) + 1 := by
  rw [dyadicT_eq]
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  nlinarith

private lemma dyadicQ_nonneg : 0 ≤ dyadicQ := by
  rw [dyadicQ]; exact Real.rpow_nonneg (by norm_num) _

private lemma dyadicQ_lt_one : dyadicQ < 1 := by
  rw [dyadicQ]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private lemma tendsto_log_dyadicT_div :
    Filter.Tendsto (fun k : ℕ => Real.log (dyadicT k) / dyadicT k) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 (by norm_num)).comp
    tendsto_dyadicT_atTop
  simp only [pow_one, one_mul, add_zero] at h
  have hfun : ((fun x : ℝ => Real.log x / x) ∘ dyadicT) =
      (fun k : ℕ => Real.log (dyadicT k) / dyadicT k) := rfl
  rw [hfun] at h
  exact h

private lemma tendsto_dyadicT_rpow_neg :
    Filter.Tendsto (fun k : ℕ => (dyadicT k) ^ (-(2 : ℝ))) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_dyadicT_atTop

private lemma tendsto_poly_dyadicQ (L : ℝ) :
    Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)
      Filter.atTop (nhds 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil (L + 6) + 2) dyadicQ_nonneg dyadicQ_lt_one

private lemma tendsto_G_zero (K L C : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        132 * C * K * (Real.log (dyadicT k) / dyadicT k) *
          ((dyadicT k) ^ (-(2 : ℝ)) +
            (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
              ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)))
      Filter.atTop (nhds 0) := by
  have h1 := tendsto_log_dyadicT_div
  have h2 := tendsto_dyadicT_rpow_neg
  have h3 : Filter.Tendsto
      (fun k : ℕ => (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
        ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k))
      Filter.atTop (nhds 0) := by
    have := (tendsto_poly_dyadicQ L).const_mul ((2 : ℝ) ^ (Nat.ceil (L + 6) + 2))
    simpa using this
  have hsum : Filter.Tendsto
      (fun k : ℕ => (dyadicT k) ^ (-(2 : ℝ)) +
        (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
          ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k))
      Filter.atTop (nhds 0) := by
    simpa using h2.add h3
  have hmul := h1.mul hsum
  have := hmul.const_mul (132 * C * K)
  simpa [mul_assoc] using this

private lemma meshBound_dyadic_le (K L C : ℝ) (hK : 0 < K) (hC : 0 < C) :
    ∀ᶠ k : ℕ in Filter.atTop,
      meshBound K L C (2 * L + 20) (2 ^ k) ≤
        132 * C * K * (Real.log (dyadicT k) / dyadicT k) *
          ((dyadicT k) ^ (-(2 : ℝ)) +
            (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
              ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  set T : ℝ := Real.log (2 * ((2 ^ k : ℕ) : ℝ)) with hT
  have hPpow : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by rw [Nat.cast_pow]; norm_num
  have hTgt1 : 1 < T := by
    rw [hT]
    have h4 : (4 : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
      have h2k : ((2 : ℕ) ^ 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have h2kc : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k
      nlinarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hlog2 := Real.log_two_gt_d9
      rw [h4eq]; nlinarith
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) h4)
  have hTpos : 0 < T := lt_trans zero_lt_one hTgt1
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (le_of_lt hTgt1)
  have hMle : (Nat.floor (K * Real.log T) : ℝ) ≤ K * Real.log T :=
    Nat.floor_le (mul_nonneg hK.le hlogT0)
  have hUle : (Nat.floor (T ^ L) : ℝ) ≤ T ^ L :=
    Nat.floor_le (Real.rpow_nonneg hTpos.le _)
  have hlogP0 : 0 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_nonneg
    rw [hPpow]
    exact one_le_pow₀ (by norm_num)
  have hlogP_le : Real.log ((2 ^ k : ℕ) : ℝ) ≤ T := by
    rw [hT, hPpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact Real.log_le_log hpos (by nlinarith)
  have hTle : T ≤ (k : ℝ) + 1 := by
    have hdT : (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) = T := hT.symm
    rw [← hdT]
    exact dyadicT_le k
  have hQpow : ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) = dyadicQ ^ k := by
    rw [hPpow, dyadicQ]
    rw [← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 128 : ℝ))) k]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (k : ℝ) (-(1 / 128 : ℝ))]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 128 : ℝ)) (k : ℝ)]
    congr 1
    ring
  have hT2r : (T : ℝ) ^ 2 = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
  have hT4r : (T : ℝ) ^ 4 = T ^ (4 : ℝ) := (Real.rpow_natCast T 4).symm
  have hexpD : -((2 * L + 20) / 2) = -(L + 10) := by ring
  have hcomb1 : T ^ L * T ^ (2 : ℝ) * T ^ (4 : ℝ) * T ^ (-(L + 10)) = T ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
    congr 1
    ring
  have hcomb2 : T ^ L * T ^ (2 : ℝ) * T ^ (4 : ℝ) = T ^ (L + 6 : ℝ) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
    congr 1
    ring
  have hstep1 : meshBound K L C (2 * L + 20) (2 ^ k) ≤
      (K * Real.log T) * (T ^ L) * (33 * T ^ 2) *
        (4 * C * T ^ 4 * Real.log ((2 ^ k : ℕ) : ℝ) *
          (T ^ (-((2 * L + 20) / 2)) + ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)))) := by
    simp only [meshBound]
    rw [hT.symm]
    have hM0 : 0 ≤ (Nat.floor (K * Real.log T) : ℝ) := Nat.cast_nonneg _
    have hU0 : 0 ≤ (Nat.floor (T ^ L) : ℝ) := Nat.cast_nonneg _
    have hMU : (Nat.floor (K * Real.log T) : ℝ) * (Nat.floor (T ^ L) : ℝ) ≤
        (K * Real.log T) * (T ^ L) :=
      mul_le_mul hMle hUle hU0 (mul_nonneg hK.le hlogT0)
    have hA : (Nat.floor (K * Real.log T) : ℝ) * (Nat.floor (T ^ L) : ℝ) * (33 * T ^ 2) ≤
        (K * Real.log T) * (T ^ L) * (33 * T ^ 2) :=
      mul_le_mul hMU (le_refl _) (by positivity) (by positivity)
    have hf4 : 0 ≤ 4 * C * T ^ 4 * Real.log ((2 ^ k : ℕ) : ℝ) *
        (T ^ (-((2 * L + 20) / 2)) + ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
      have h4C : 0 ≤ 4 * C * T ^ 4 :=
        mul_nonneg (mul_nonneg (by norm_num) hC.le) (pow_nonneg hTpos.le 4)
      exact mul_nonneg (mul_nonneg h4C hlogP0) (by positivity)
    have hB0 : 0 ≤ (K * Real.log T) * (T ^ L) * (33 * T ^ 2) := by
      have h1 : 0 ≤ (K * Real.log T) * (T ^ L) :=
        mul_nonneg (mul_nonneg hK.le hlogT0) (Real.rpow_nonneg hTpos.le L)
      exact mul_nonneg h1 (by positivity)
    exact mul_le_mul hA (le_refl _) hf4 hB0
  refine hstep1.trans ?_
  set N : ℕ := Nat.ceil (L + 6) with hN
  have hNge : L + 6 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hRAW0 : 0 ≤ ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hA0 : 0 ≤ 132 * C * K * Real.log T := mul_nonneg (by positivity) hlogT0
  have hbr0 : 0 ≤ T ^ (-(4 : ℝ)) + T ^ (L + 6 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) :=
    add_nonneg (Real.rpow_nonneg hTpos.le _)
      (mul_nonneg (Real.rpow_nonneg hTpos.le _) hRAW0)
  have hqk0 : 0 ≤ dyadicQ ^ k := pow_nonneg dyadicQ_nonneg k
  have hNpow_le : ((k : ℝ) + 1) ^ (N + 2) ≤ (2 : ℝ) ^ (N + 2) * (k : ℝ) ^ (N + 2) := by
    have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hmono : ((k : ℝ) + 1) ^ (N + 2) ≤ (2 * (k : ℝ)) ^ (N + 2) :=
      pow_le_pow_left₀ hnn hk1 (N + 2)
    rw [mul_pow] at hmono
    exact hmono
  have key1 : T * (T ^ (-(4 : ℝ)) + T ^ (L + 6 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) =
      T ^ (-(3 : ℝ)) + T ^ (L + 7 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) := by
    rw [mul_add]
    congr 1
    · conv_lhs => arg 1; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hTpos]; congr 1; ring
    · rw [← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hTpos]; congr 1; congr 1; ring
  have key2 : T ^ (-(3 : ℝ)) + T ^ ((N : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) =
      (1 / T) * (T ^ (-(2 : ℝ)) + T ^ ((N : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
    rw [mul_add]
    congr 1
    · rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hTpos]; congr 1; ring
    · rw [show (1 : ℝ) / T = T ^ (-1 : ℝ) by rw [one_div, ← Real.rpow_neg_one]]
      rw [← mul_assoc, ← Real.rpow_add hTpos]; congr 1; congr 1; ring
  calc
    (K * Real.log T) * (T ^ L) * (33 * T ^ 2) *
        (4 * C * T ^ 4 * Real.log ((2 ^ k : ℕ) : ℝ) *
          (T ^ (-((2 * L + 20) / 2)) + ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))))
        = 132 * C * K * Real.log T * Real.log ((2 ^ k : ℕ) : ℝ) *
            (T ^ L * T ^ (2 : ℝ) * T ^ (4 : ℝ) * T ^ (-(L + 10)) +
             T ^ L * T ^ (2 : ℝ) * T ^ (4 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          rw [hexpD, ← hT2r, ← hT4r]
          ring
    _ = 132 * C * K * Real.log T * Real.log ((2 ^ k : ℕ) : ℝ) *
            (T ^ (-(4 : ℝ)) + T ^ (L + 6 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          rw [hcomb1, hcomb2]
    _ ≤ (132 * C * K * Real.log T) * T *
            (T ^ (-(4 : ℝ)) + T ^ (L + 6 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          have h := mul_le_mul_of_nonneg_left hlogP_le hA0
          exact mul_le_mul_of_nonneg_right h hbr0
    _ = (132 * C * K * Real.log T) *
            (T ^ (-(3 : ℝ)) + T ^ (L + 7 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          rw [mul_assoc, key1]
    _ ≤ (132 * C * K * Real.log T) *
            (T ^ (-(3 : ℝ)) + T ^ ((N : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hA0
          refine add_le_add (le_refl _) ?_
          apply mul_le_mul_of_nonneg_right _ hRAW0
          have hexp : L + 7 ≤ (N : ℝ) + 1 := by linarith
          exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hTgt1) hexp
    _ = (132 * C * K * (Real.log T / T)) *
            (T ^ (-(2 : ℝ)) + T ^ ((N : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          rw [key2, ← mul_assoc]; congr 1; rw [div_eq_mul_inv]; ring
    _ ≤ (132 * C * K * (Real.log T / T)) *
            (T ^ (-(2 : ℝ)) + ((k : ℝ) + 1) ^ (N + 2) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (by positivity) (div_nonneg hlogT0 hTpos.le))
          refine add_le_add (le_refl _) ?_
          apply mul_le_mul_of_nonneg_right _ hRAW0
          have hconv : T ^ ((N : ℝ) + 2) = T ^ (N + 2) := by
            rw [show (N : ℝ) + 2 = ((N + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          rw [hconv]
          exact pow_le_pow_left₀ hTpos.le hTle (N + 2)
    _ = (132 * C * K * (Real.log T / T)) *
            (T ^ (-(2 : ℝ)) + ((k : ℝ) + 1) ^ (N + 2) * dyadicQ ^ k) := by
          rw [hQpow]
    _ ≤ (132 * C * K * (Real.log T / T)) *
            (T ^ (-(2 : ℝ)) + (2 : ℝ) ^ (N + 2) * ((k : ℝ) ^ (N + 2) * dyadicQ ^ k)) := by
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (by positivity) (div_nonneg hlogT0 hTpos.le))
          refine add_le_add (le_refl _) ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hNpow_le hqk0
    _ = 132 * C * K * (Real.log T / T) *
            (T ^ (-(2 : ℝ)) +
              (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
                ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)) := by
          rw [← hN]

/-! ## The bad-fraction limit -/

/-- The dyadic size/mesh bad-fraction theorem: throughout the dyadic prime blocks
`(2^k, 2^(k+1)]`, the fraction of primes that are bad for the size estimate tends
to zero. -/
theorem dyadic_size_mesh_bad_fraction
    (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K L : ℝ) (hK : 0 < K) (hL : 0 ≤ L) :
    ∃ C_size : ℝ, 0 < C_size ∧
      Filter.Tendsto
        (fun k : ℕ =>
          (EllipticCoverage.M3DensityAssembly.blockBadCount
            (sizeBadSet A B K L C_size) k : ℝ) /
          (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ))
        Filter.atTop (nhds 0) := by
  classical
  let H₀ : ℝ := |(A : ℝ)| + |(B : ℝ)|
  let D : ℝ := 2 * L + 20
  have hH₀ : 0 ≤ H₀ := by positivity
  have hA : |(A : ℝ)| ≤ H₀ := by
    simp only [H₀]; linarith [abs_nonneg (B : ℝ)]
  have hB : |(B : ℝ)| ≤ H₀ := by
    simp only [H₀]; linarith [abs_nonneg (A : ℝ)]
  have hD : 6 ≤ D := by simp only [D]; linarith
  obtain ⟨C, hC, P₀, hBurgRaw⟩ := prop_size_burgess_unconditional H₀ 2 hH₀ (by norm_num)
  obtain ⟨C₁, hC₁, hw⟩ := EllipticCoverage.M4Bucket.bucketWeight_le_sqrt H₀ hH₀
  have hBurg : ∀ (P' X : ℕ) (a b : ℤ), (P₀ : ℝ) ≤ (P' : ℝ) → 1 ≤ X →
      (X : ℝ) ≤ 2 * Real.sqrt (P' : ℝ) →
      |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 →
      (1 / ((EllipticCoverage.M3Final.dyadicBlock P').card : ℝ)) *
          ∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P', intervalErrorSq a b X p ≤
        C * Real.log (P' : ℝ) *
          ((X : ℝ) ^ ((3 : ℝ) / 2) + (X : ℝ) ^ 2 * (P' : ℝ) ^ (-(1 / 128 : ℝ))) := by
    intro P' X a b hP hX hX' ha hb
    exact hBurgRaw P' X a b (by exact_mod_cast hP) hX
      (by simpa [Real.sqrt_eq_rpow] using hX') ha hb
  have hpowTop : Filter.Tendsto (fun k : ℕ => 2 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlogT_top :
      Filter.Tendsto (fun k : ℕ => Real.log (2 * ((2 ^ k : ℕ) : ℝ)))
        Filter.atTop Filter.atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp hpowTop)
  have hk1Ev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k := eventually_ge_atTop 1
  have hPbigEv : ∀ᶠ k : ℕ in Filter.atTop, 400000 ≤ 2 ^ k :=
    hpowTop.eventually (eventually_ge_atTop 400000)
  have hcoreEv := hpowTop.eventually (eventually_mesh_core K L hK hL)
  have hsuperEv := hpowTop.eventually (eventually_X_minus_superpolylog K D hK)
  have hdiscEv : ∀ᶠ k : ℕ in Filter.atTop,
      (4 * A ^ 3 + 27 * B ^ 2).natAbs < 2 ^ k := by
    have h := hpowTop.eventually
      (eventually_ge_atTop ((4 * A ^ 3 + 27 * B ^ 2).natAbs + 1))
    filter_upwards [h] with k hk
    omega
  have hPP₀Ev : ∀ᶠ k : ℕ in Filter.atTop, (P₀ : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    filter_upwards [hpowTop.eventually (eventually_ge_atTop P₀)] with k hk
    exact_mod_cast hk
  have hT2Ev : ∀ᶠ k : ℕ in Filter.atTop,
      2 ≤ Real.log (2 * ((2 ^ k : ℕ) : ℝ)) :=
    hlogT_top.eventually (eventually_ge_atTop 2)
  have hTbigEv : ∀ᶠ k : ℕ in Filter.atTop,
      2 * C₁ ≤ Real.log (2 * ((2 ^ k : ℕ) : ℝ)) :=
    hlogT_top.eventually (eventually_ge_atTop (2 * C₁))
  have hmeshEv : ∀ᶠ k : ℕ in Filter.atTop,
      meshBound K L C (2 * L + 20) (2 ^ k) ≤
        132 * C * K * (Real.log (dyadicT k) / dyadicT k) *
          ((dyadicT k) ^ (-(2 : ℝ)) +
            (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
              ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)) :=
    meshBound_dyadic_le K L C hK hC
  have hle_ratio : ∀ᶠ k : ℕ in Filter.atTop,
      (EllipticCoverage.M3DensityAssembly.blockBadCount
          (sizeBadSet A B K L 8) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
        132 * C * K * (Real.log (dyadicT k) / dyadicT k) *
          ((dyadicT k) ^ (-(2 : ℝ)) +
            (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
              ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)) := by
    filter_upwards [hk1Ev, hPbigEv, hcoreEv, hsuperEv, hdiscEv, hPP₀Ev, hT2Ev,
      hTbigEv, hmeshEv] with k hk1 hPbig hcore hsuper hdisc hPP₀ hT2 hTbig hmesh
    have hblockpos : 0 < (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) := by
      rw [blockPrimeCount_eq_dyadicBlock_card k hk1]
      exact_mod_cast EllipticCoverage.M3Final.dyadicBlock_card_pos (2 ^ k) hPbig
    have hbadle :=
      bad_card_le (A := A) (B := B) hΔ (K := K) (L := L) (C := C) (C₁ := C₁)
        (P₀ := (P₀ : ℝ)) (H₀ := H₀) (D := D) hK hL hH₀ hC hC₁ hw hBurg hA hB
        (P := 2 ^ k) (k := k) rfl hPbig hdisc hT2 hTbig hD hcore.2 hsuper hPP₀
    have hcardle :
        (EllipticCoverage.M3DensityAssembly.blockBadCount
          (sizeBadSet A B K L 8) k : ℝ) ≤
          ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ) := by
      exact_mod_cast blockBadCount_le_dyadicBadFinset (sizeBadSet A B K L 8) k hk1
    have hstep1 :
        (EllipticCoverage.M3DensityAssembly.blockBadCount
          (sizeBadSet A B K L 8) k : ℝ) /
          (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
          ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ) /
            (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) :=
      div_le_div_of_nonneg_right hcardle hblockpos.le
    have hstep2 :
        ((dyadicBadFinset (sizeBadSet A B K L 8) k).card : ℝ) /
            (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
          meshBound K L C D (2 ^ k) := by
      rw [blockPrimeCount_eq_dyadicBlock_card k hk1,
        div_le_iff₀ (by exact_mod_cast EllipticCoverage.M3Final.dyadicBlock_card_pos (2 ^ k) hPbig)]
      exact hbadle
    have hmesh' : meshBound K L C D (2 ^ k) ≤
        132 * C * K * (Real.log (dyadicT k) / dyadicT k) *
          ((dyadicT k) ^ (-(2 : ℝ)) +
            (2 : ℝ) ^ (Nat.ceil (L + 6) + 2) *
              ((k : ℝ) ^ (Nat.ceil (L + 6) + 2) * dyadicQ ^ k)) := by
      simpa only [D] using hmesh
    exact hstep1.trans (hstep2.trans hmesh')
  have hnonneg : ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ (EllipticCoverage.M3DensityAssembly.blockBadCount
          (sizeBadSet A B K L 8) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) := by
    filter_upwards with k
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨8, by norm_num, ?_⟩
  exact squeeze_zero' hnonneg hle_ratio (tendsto_G_zero K L C)

end EllipticCoverage.M4Size
