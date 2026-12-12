-- SPDX-License-Identifier: Apache-2.0
module

public import T4.DyadicCollisions
public import EllipticCoverage.M4Capstone.FactorialPartial

@[expose] public section

/-! ## FourPartial -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from sulmone/ai-research, elliptic-interval-sums, commit
-- a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9.  The immutable source snapshot is unchanged.
-- The new contribution here is the base-4 filtered tail and its integration.


namespace EllipticCoverage.M4Capstone4

open Filter Real Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Collisions
open EllipticCoverage.M4Capstone

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

-- Source declaration: tail_bad_fraction_tendsto
private lemma tail_bad_fraction_tendsto
    {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        ((M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card : ℝ) /
          ((dyadicGoodPrimes A B k).card : ℝ)) atTop (nhds 0) := by
  have hv' : Tendsto (vBlock v) atTop atTop := vBlock_tendsto hv
  have hN : ∀ k p, 0 ≤ M4Collisions4.markovN A B K (vBlock v) k p := by
    intro k p
    unfold M4Collisions4.markovN
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (cnt_nonneg A B k p m (xn p m))
      (mul_nonneg (by positivity)
        (show (0 : ℝ) < (m.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos m).le)
  have hδpos : ∀ k, 0 < M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact lt_of_lt_of_le (M4Collisions4.deltaTail_pos C₀ C_E' K (vBlock v) hC₀ hCE k)
      (le_max_right _ _)
  have havg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        M4Collisions4.markovN A B K (vBlock v) k p ≤ M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact le_max_left _ _
  have hbase : Tendsto (fun k => Real.sqrt (M4Collisions4.deltaTail C₀ C_E' K (vBlock v) k)) atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (M4Collisions4.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK (vBlock v) hv')
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k)) =ᶠ[atTop]
      (fun k => Real.sqrt (M4Collisions4.deltaTail C₀ C_E' K (vBlock v) k)) := by
    filter_upwards [M4Collisions4.eventually_avg_le_deltaTail hprop hK (vBlock v)] with k hk
    congr 1
    unfold M4Collisions4.markovDelta
    exact max_eq_right hk
  have hδ0 : Tendsto (fun k => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k))
      atTop (nhds 0) := Filter.Tendsto.congr' heq.symm hbase
  have hmarkov := tendsto_real_bad_fraction_of_markov
    (fun k => dyadicGoodPrimes A B k)
    (fun k p => M4Collisions4.markovN A B K (vBlock v) k p)
    (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) hN hδpos havg hδ0
  have hcardle : ∀ k, (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card ≤
      (((dyadicGoodPrimes A B k).filter
        (fun p => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
          M4Collisions4.markovN A B K (vBlock v) k p))).card := by
    intro k
    have hbs : M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k =
        (dyadicGoodPrimes A B k).filter
          (fun p => ∃ m ∈ M4Collisions4.admissibleTailSet (vBlock v) K k,
            Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
              (cnt A B k p m (xn p m) : ℝ) /
                ((xn p m : ℝ) ^ m * (m.factorial : ℝ))) := rfl
    rw [hbs]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpG, m, hmA, hgt⟩ := hp
    refine ⟨hpG, ?_⟩
    have hnonneg : ∀ i ∈ M4Collisions4.admissibleTailSet (vBlock v) K k,
        0 ≤ (cnt A B k p i (xn p i) : ℝ) /
            ((xn p i : ℝ) ^ i * (i.factorial : ℝ)) := by
      intro i hi
      exact div_nonneg (cnt_nonneg A B k p i (xn p i))
        (mul_nonneg (by positivity)
          (show (0 : ℝ) < (i.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos i).le)
    exact lt_of_lt_of_le hgt
      (by simpa [M4Collisions4.markovN] using Finset.single_le_sum hnonneg hmA)
  have hbad_nonneg : ∀ k,
      (0 : ℝ) ≤ (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card /
        ((dyadicGoodPrimes A B k).card : ℝ) := fun k => by positivity
  have hbad_le : ∀ᶠ k : ℕ in atTop,
      (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card /
          ((dyadicGoodPrimes A B k).card : ℝ) ≤
        (((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
            M4Collisions4.markovN A B K (vBlock v) k p))).card /
          ((dyadicGoodPrimes A B k).card : ℝ) :=
    Filter.Eventually.of_forall (fun k =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle k) (by positivity))
  exact squeeze_zero' (Filter.Eventually.of_forall hbad_nonneg) hbad_le
    (by simpa using hmarkov)


-- Source declaration: ETail
noncomputable def ETail (A B : ℤ) (K C₀ C_E' : ℝ) (v : ℕ → ℝ) : Set ℕ :=
  {p | ¬ M4Core.IsGoodPrime A B p} ∪
    {p | ∃ k, p ∈ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k}


-- Source declaration: mem_ETail
lemma mem_ETail {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p : ℕ} :
    p ∈ ETail A B K C₀ C_E' v ↔
      ¬ M4Core.IsGoodPrime A B p ∨
        ∃ k, p ∈ M4Collisions4.badTailSet A B K (vBlock v)
          (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := Iff.rfl


-- Source declaration: eventually_dyadicBadFinset_ETail_subset
lemma eventually_dyadicBadFinset_ETail_subset {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K C₀ C_E' : ℝ} {v : ℕ → ℝ} :
    ∀ᶠ k : ℕ in atTop,
      M4Size.dyadicBadFinset (ETail A B K C₀ C_E' v) k ⊆
        M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := by
  filter_upwards [eventually_dyadicGoodPrimes_eq A B hΔ] with k heq
  intro p hp
  rw [M4Size.dyadicBadFinset, Finset.mem_filter] at hp
  obtain ⟨hpblock, hpE⟩ := hp
  rw [mem_ETail] at hpE
  rcases hpE with hbad | ⟨j, hj⟩
  · exfalso
    apply hbad
    have hmemG : p ∈ dyadicGoodPrimes A B k := by rw [heq]; exact hpblock
    exact (Finset.mem_filter.mp hmemG).2.1
  · have hpdg : p ∈ dyadicGoodPrimes A B j := (Finset.mem_filter.mp hj).1
    have hpj : p ∈ M3Final.dyadicBlock (2 ^ j) := (Finset.mem_filter.mp hpdg).1
    have hjk : j = k := dyadicBlock_index_unique hpj hpblock
    simpa [hjk] using hj


-- Source declaration: tendsto_blockBadCount_ETail_ratio
lemma tendsto_blockBadCount_ETail_ratio {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        (M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0) := by
  have hlim := tail_bad_fraction_tendsto hprop hC₀ hCE hK hv
  have hcard : ∀ᶠ k : ℕ in atTop,
      M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k ≤
        (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card := by
    filter_upwards [eventually_dyadicBadFinset_ETail_subset (A := A) (B := B) hΔ
      (K := K) (C₀ := C₀) (C_E' := C_E') (v := v), eventually_ge_atTop (1 : ℕ)]
      with k hsub hk1
    exact le_trans (M4Size.blockBadCount_le_dyadicBadFinset _ k hk1)
      (Finset.card_le_card hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with k
    positivity
  · filter_upwards [hcard, eventually_blockPrimeCount_eq_dyadicGoodPrimes (A := A) (B := B) hΔ]
      with k hcardk hden
    rw [hden]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcardk) (by positivity)


-- Source declaration: oddMult_ratio_le_of_tail
lemma oddMult_ratio_le_of_tail
    {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p m k : ℕ} [Fact p.Prime]
    {ε : ℝ}
    (hpG : p ∈ M4Collisions.dyadicGoodPrimes A B k)
    (hk2 : 2 ≤ k) (hm2 : 2 ≤ m)
    (hmA : m ∈ M4Collisions4.admissibleTailSet (vBlock v) K k)
    (hnotBad : p ∉ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k)
    (hpLow : p ≤ 2 * 2 ^ k)
    (hδsmall : Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16)
    (hXp2F : (((M4Collisions.xn p m : ℝ) /
      ((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ)) ^ m) ≤ 2)
    (hF4 : 4 ≤ (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card)
    (hXp8 : 8 ≤ M4Collisions.xn p m) :
    ((M1CleanTransfer.oddMultZeroSumTuples
        (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m))
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Collisions.xn p m)) m).card : ℝ) /
      (((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ) ^ m *
        (m.factorial : ℝ)) ≤ ε / 8 := by
  classical
  set Xp : ℕ := M4Collisions.xn p m with hXpdef
  set F := M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
  set δ : ℝ := M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k with hδdef
  have hle : ¬ Real.sqrt δ <
      (M4Collisions.cnt A B k p m Xp : ℝ) / ((Xp : ℝ) ^ m * (m.factorial : ℝ)) := by
    intro hlt
    apply hnotBad
    rw [M4Collisions4.badTailSet, Finset.mem_filter]
    exact ⟨hpG, m, hmA, hlt⟩
  have hbound : (M4Collisions.cnt A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ m * (m.factorial : ℝ)) ≤ Real.sqrt δ := le_of_not_gt hle
  have hcnt : M4Collisions.cnt A B k p m Xp =
      M4Collisions.cntOf A B k p m Xp hpG :=
    M4Collisions.cnt_of_mem hpG
  have hcntOf : M4Collisions.cntOf A B k p m Xp hpG =
      (M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Core.X_plus (2 ^ k) m)) m).card := by
    unfold M4Collisions.cntOf
    rfl
  have hpblock : p ∈ M3Final.dyadicBlock (2 ^ k) :=
    (Finset.mem_filter.mp hpG).1
  have hpk_le : 2 ^ k ≤ p := (M3Final.mem_dyadicBlock.mp hpblock).1
  have hXX : Xp ≤ M4Core.X_plus (2 ^ k) m :=
    X_minus_le_X_plus hpLow (by omega)
  have hXp : M4Core.X_plus (2 ^ k) m < p :=
    lt_of_lt_of_le (M4Collisions.X_plus_lt_two_pow k m hk2 hm2) hpk_le
  have hcongr := oddMultZeroSumTuples_congr
    (F := F) (x := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
      (X := M4Core.X_plus (2 ^ k) m))
    (y := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp))
    (fun P hP => pointX_congr (A := A) (B := B) (p := p) (u := 1)
      (X := Xp) (X' := M4Core.X_plus (2 ^ k) m) hXX hXp P hP) m
  have hcntEq : (M4Collisions.cnt A B k p m Xp : ℝ) =
      ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) := by
    rw [hcnt, hcntOf, hcongr]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by
    have : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF4
    linarith
  have hXp8' : 8 ≤ Xp := by simpa [hXpdef] using hXp8
  have hXp0 : (0 : ℝ) < (Xp : ℝ) := by
    have : 0 < Xp := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hkey : ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) /
      ((F.card : ℝ) ^ m * (m.factorial : ℝ)) =
      ((M4Collisions.cnt A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ m * (m.factorial : ℝ))) *
      ((Xp : ℝ) / (F.card : ℝ)) ^ m := by
    rw [← hcntEq]
    field_simp [ne_of_gt hFpos, (pow_pos hXp0 m).ne', ne_of_gt hfacpos]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hFpos)]
  rw [hkey]
  have hnf : 0 ≤ (M4Collisions.cnt A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ m * (m.factorial : ℝ)) := by positivity
  calc ((M4Collisions.cnt A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ m * (m.factorial : ℝ))) *
        ((Xp : ℝ) / (F.card : ℝ)) ^ m
      ≤ Real.sqrt δ * 2 := by
        apply mul_le_mul hbound hXp2F
        · positivity
        · positivity
    _ ≤ ε / 8 := by
        have := hδsmall
        linarith



end EllipticCoverage.M4Capstone4
end
