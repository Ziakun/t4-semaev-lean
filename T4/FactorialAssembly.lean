-- SPDX-License-Identifier: Apache-2.0
module

public import T4.CollisionDensity
public import EllipticCoverage.M4Capstone.FactorialTheorem

@[expose] public section

/-! ## FourCapstone -/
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

theorem theorem_factorial_of_propBound_good_primes (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C₀ C_E' : ℝ) (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (P₀ : ℕ)
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F m ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          let r := m - 1
          |(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F r ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  classical
  have hprev := M4Collisions4.propBound_weaken hC₀.le hprop
  obtain ⟨C_size, hCpos, hfreqSize⟩ :=
    M4Size.dyadic_size_mesh_bad_fraction A B hΔ K 0 hK le_rfl
  let S : Set ℕ :=
    (M4Size.sizeBadSet A B K 0 C_size)ᶜ ∩
      (ETail A B K C₀ C_E' v)ᶜ ∩ (EPrev A B K C₀ C_E')ᶜ
  have hdSize : M3DensityAssembly.HasPrimeDensityOne
      (M4Size.sizeBadSet A B K 0 C_size)ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _ hfreqSize
  have hdTail : M3DensityAssembly.HasPrimeDensityOne
      (ETail A B K C₀ C_E' v)ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _
      (tendsto_blockBadCount_ETail_ratio hΔ hprop hC₀ hCE hK hv)
  have hdPrev : M3DensityAssembly.HasPrimeDensityOne
      (EPrev A B K C₀ C_E')ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _
      (tendsto_blockBadCount_EPrev_ratio hΔ hprev hC₀ hCE hK)
  have hdS : M3DensityAssembly.HasPrimeDensityOne S := by
    dsimp [S]
    exact M3DensityAssembly.hasPrimeDensityOne_inter
      (M3DensityAssembly.hasPrimeDensityOne_inter hdSize hdTail) hdPrev
  have hSgood : ∀ p ∈ S, M4Core.IsGoodPrime A B p := by
    intro p hpS
    exact (good_and_size_of_not_mem_sizeBadSet hpS.1.1).1
  refine ⟨S, hdS, hSgood, ?_⟩
  intro η hη
  let ε : ℝ := min (η / 8) (1 / 4)
  have hε0 : 0 < ε := by
    dsimp [ε]
    apply lt_min
    · positivity
    · norm_num
  have hε1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    exact min_le_right _ _
  have hεη : ε ≤ η / 8 := by
    dsimp [ε]
    exact min_le_left _ _
  have hlogT : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hKlog : ∀ᶠ p : ℕ in atTop,
      2 ≤ K * Real.log (Real.log (p : ℝ)) :=
    (Tendsto.const_mul_atTop hK hlogT).eventually (eventually_ge_atTop 2)
  have hAn := eventually_analytic_estimates (K := K) (ε := ε) hK hε0 hε1
  have hδmAll := eventually_mul_inv_log_sq_le (K := K) hK
    (C := 2 * C_size) (ε := Real.log 2 / 2) (by positivity) (by positivity)
  have hX8e := M4Core.eventually_Sixteen_pow_le_X_minus K hK
  have hfloorE := eventually_floor_rpow_pow_ratio (K := K) (ε := ε) hK hε0
  have hNatE := eventually_nat_pow_ratio_of_size (K := K) (C_size := C_size)
    hK hCpos.le hε0 hε1
  have hAvgTail := M4Collisions4.eventually_avg_le_deltaTail hprop hK (vBlock v)
  have hDeltaTail := M4Collisions4.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK
    (vBlock v) (vBlock_tendsto hv)
  have hMaxTailK : ∀ᶠ k : ℕ in atTop,
      M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k ≤ (ε / 16) ^ 2 := by
    filter_upwards [hAvgTail,
      hDeltaTail.eventually (Iic_mem_nhds (show 0 < (ε / 16) ^ 2 by positivity))]
      with k h1 h2
    unfold M4Collisions4.markovDelta
    exact max_le (le_trans h1 h2) h2
  have hSqrtTailK : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16 := by
    filter_upwards [hMaxTailK] with k hk
    calc Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k)
        ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hk
      _ = ε / 16 := Real.sqrt_sq (by positivity)
  have hSqrtTail : ∀ᶠ p : ℕ in atTop,
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)
        (Nat.log2 (p - 1))) ≤ ε / 16 :=
    tendsto_log2_pred_atTop.eventually hSqrtTailK
  have hAvgPrev := M4Collisions.eventually_avgPrev_le_deltaTailPrev hprev hK
  have hDeltaPrev := M4Collisions.tendsto_deltaTailPrev_zero C₀ C_E' K hC₀.le hCE hK
  have hMaxPrevK : ∀ᶠ k : ℕ in atTop,
      M4Collisions.markovDeltaPrev A B C₀ C_E' K k ≤ (ε / 16) ^ 2 := by
    filter_upwards [hAvgPrev,
      hDeltaPrev.eventually (Iic_mem_nhds (show 0 < (ε / 16) ^ 2 by positivity))]
      with k h1 h2
    unfold M4Collisions.markovDeltaPrev
    exact max_le (le_trans h1 h2) h2
  have hSqrtPrevK : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K k) ≤ ε / 16 := by
    filter_upwards [hMaxPrevK] with k hk
    calc Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K k)
        ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hk
      _ = ε / 16 := Real.sqrt_sq (by positivity)
  have hSqrtPrev : ∀ᶠ p : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K
        (Nat.log2 (p - 1))) ≤ ε / 16 :=
    tendsto_log2_pred_atTop.eventually hSqrtPrevK
  have hAll : ∀ᶠ p : ℕ in atTop,
      3 ≤ p ∧ 2 ≤ Nat.log2 (p - 1) ∧
      2 ≤ K * Real.log (Real.log (p : ℝ)) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) →
        1 ≤ Real.log (2 * (p : ℝ)) ∧
        16 * K ^ 2 / ε * Real.log (2 * (p : ℝ)) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
        8 * K * Real.log (2 * (p : ℝ)) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
        Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (M4Core.X_minus p m : ℝ) ≤ ε / 16) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        (m : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 ≤ Real.log 2 / 2) ∧
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)
        (Nat.log2 (p - 1))) ≤ ε / 16 ∧
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K
        (Nat.log2 (p - 1))) ≤ ε / 16 ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) →
        (16 : ℝ) ^ (m + 1) ≤ (M4Core.X_minus p m : ℝ)) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        |(((Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ m) / (p : ℝ) - 1)| ≤ ε) ∧
      (∀ (N X m : ℕ), 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        4 ≤ X →
        |(N : ℝ) - (X : ℝ)| ≤ C_size * (X : ℝ) / (Real.log (p : ℝ)) ^ 2 →
        |((X : ℝ) ^ m) / (p : ℝ) - 1| ≤ ε →
        |((N : ℝ) ^ m) / (p : ℝ) - 1| ≤ 4 * ε) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log2_pred_atTop.eventually (eventually_ge_atTop (2 : ℕ)),
      hAn, hKlog, hδmAll, hSqrtTail, hSqrtPrev, hX8e, hfloorE, hNatE]
      with p hp3 hk2 hAnp hKlogp hδmp hSqrtTailp hSqrtPrevp hX8p hfloorp hNatp
    exact ⟨hp3, hk2, hKlogp, hAnp, hδmp, hSqrtTailp, hSqrtPrevp, hX8p, hfloorp, hNatp⟩
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.1 hAll
  refine ⟨max P₁ 3, ?_⟩
  intro p hpS hPge hp
  have hPge1 : P₁ ≤ p := le_trans (le_max_left _ _) hPge
  obtain ⟨hp3, hk2, hKlogp, hAnp, hδmp, hSqrtTailp, hSqrtPrevp, hX8p, hfloorp, hNatp⟩ :=
    hP₁ p hPge1
  letI : Fact p.Prime := hp
  dsimp [S] at hpS
  simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hpS
  obtain ⟨⟨hpSize, hpTail⟩, hpPrev⟩ := hpS
  obtain ⟨hgood, hbound⟩ := good_and_size_of_not_mem_sizeBadSet hpSize
  have hnotdvd : ¬ ((p : ℤ) ∣ 1) := by
    intro hdvd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by
      exact_mod_cast (le_trans (by norm_num : 2 ≤ 3) (le_of_lt hgood.2.1))
    omega
  have hmemBlock : p ∈ M3Final.dyadicBlock (2 ^ Nat.log2 (p - 1)) :=
    mem_dyadicBlock_of_log2 hp (le_of_lt hgood.2.1)
  have hpG : p ∈ M4Collisions.dyadicGoodPrimes A B (Nat.log2 (p - 1)) := by
    rw [M4Collisions.dyadicGoodPrimes, Finset.mem_filter]
    exact ⟨hmemBlock, hgood, hnotdvd⟩
  have hpk_le : 2 ^ Nat.log2 (p - 1) ≤ p :=
    (M3Final.mem_dyadicBlock.mp hmemBlock).1
  have hpk_lt : 2 ^ Nat.log2 (p - 1) < p :=
    two_pow_lt_of_mem_dyadicBlock hp (le_of_lt hgood.2.1) hmemBlock
  have hpLow : p ≤ 2 * 2 ^ Nat.log2 (p - 1) := by
    have := (M3Final.mem_dyadicBlock.mp hmemBlock).2.1
    omega
  have hpIoc : p ∈ Finset.Ioc (2 ^ Nat.log2 (p - 1))
      (2 ^ (Nat.log2 (p - 1) + 1)) := by
    rw [Finset.mem_Ioc, pow_succ]
    exact ⟨hpk_lt, by simpa [Nat.mul_comm] using hpLow⟩
  have hvle : vBlock v (Nat.log2 (p - 1)) ≤ v p := vBlock_le hpIoc
  have hloglog2k : Real.log (Real.log (p : ℝ)) ≤
      Real.log (Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ))) :=
    log_log_le_log_log_two_pow (le_of_lt hgood.2.1) hpLow
  have hlog_le : Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) ≤
      Real.log (2 * (p : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : (2 * 2 ^ Nat.log2 (p - 1) : ℕ) ≤ 2 * p :=
      Nat.mul_le_mul_left 2 hpk_le
    exact_mod_cast this
  have hTailNotBad : ∀ k : ℕ, p ∉ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := by
    intro k hmem
    exact hpTail ((mem_ETail).mpr (Or.inr ⟨k, hmem⟩))
  have hPrevNotBad : ∀ k : ℕ, p ∉ M4Collisions.badPrevSet A B K
      (M4Collisions.markovDeltaPrev A B C₀ C_E' K) k := by
    intro k hmem
    exact hpPrev ((mem_EPrev).mpr (Or.inr ⟨k, hmem⟩))
  have hRange2p : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) := by
    intro m hm2 hRange
    exact le_trans hRange
      (mul_le_mul_of_nonneg_left (log_log_le_log_log_two_mul (le_of_lt hgood.2.1))
        (le_of_lt hK))
  refine ⟨hgood, ?_, ?_⟩
  · intro m hm2 hRange hfact
    dsimp only
    set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
    set F : Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
      M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
    have hRange2 := hRange2p m hm2 hRange
    have hAnm := hAnp m hm2 hRange2
    have hX8m : 8 ≤ M4Core.X_minus p m := by
      have h16 := hX8p m hm2 hRange2
      have h16' : (16 : ℝ) ^ 3 ≤ (M4Core.X_minus p m : ℝ) := by
        calc (16 : ℝ) ^ 3 ≤ (16 : ℝ) ^ (m + 1) := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (M4Core.X_minus p m : ℝ) := h16
      have h8R : (8 : ℝ) ≤ (M4Core.X_minus p m : ℝ) := by
        norm_num at h16' ⊢
        linarith
      exact_mod_cast h8R
    have hδ2 : C_size / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2 := by
      have hlogp : 0 < Real.log (p : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (show 1 < p by omega))
      have h2 := hδmp 2 (by norm_num) hKlogp
      have h4 : 4 * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ Real.log 2 / 2 := by
        calc 4 * (C_size / (Real.log (p : ℝ)) ^ 2)
            = (2 : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by ring
          _ ≤ Real.log 2 / 2 := h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hd : C_size / (Real.log (p : ℝ)) ^ 2 ≤ (Real.log 2 / 2) / 4 := by linarith
      linarith
    obtain ⟨hFge0, hFle0, hF40⟩ :=
      per_prime_card_bounds_of_size hp hpSize hm2 hRange hX8m hδ2
    have hFge : (1 / 2 : ℝ) * (Xp : ℝ) ≤ (F.card : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFge0
    have hFle : (F.card : ℝ) ≤ 2 * (Xp : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFle0
    have hF4 : 4 ≤ F.card := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hF40
    have hXp0 : 0 < Xp := by
      have : 8 ≤ Xp := by simpa [hXpdef, M4Core.X_minus] using hX8m
      omega
    have hXp_lt : Xp < p := by
      simpa [hXpdef, M4Core.X_minus] using X_minus_lt_self (le_trans (by norm_num) (le_of_lt hgood.2.1)) hm2
    have hsize : |(F.card : ℝ) - (Xp : ℝ)| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have := hbound hp m 1 hm2 hRange (by norm_num) (by simp)
      simpa [hFdef, hXpdef, M4Core.X_minus] using this
    have hXp2F : ((Xp : ℝ) / (F.card : ℝ)) ^ m ≤ 2 :=
      pow_X_div_card_le_two hCpos.le hXp0 hsize hδ2 (hδmp m hm2 hRange) (by omega)
    have hXp8 : 8 ≤ Xp := by
      simpa [hXpdef, M4Core.X_minus] using hX8m
    have hmA : m ∈ M4Collisions4.admissibleTailSet (vBlock v) K (Nat.log2 (p - 1)) := by
      -- membership in the admissible tail set
      rw [M4Collisions4.admissibleTailSet, M4Collisions4.tailSetP, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨hm2, Nat.le_floor ?_⟩
        have := mul_le_mul_of_nonneg_left hloglog2k (le_of_lt hK)
        linarith [hRange]
      · by_cases hvb : 0 < vBlock v (Nat.log2 (p - 1))
        · have hvp_nonneg : 0 ≤ v p := le_trans (le_of_lt hvb) hvle
          have hlog2p : 0 < Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (1 : ℕ) < 2 * 2 ^ Nat.log2 (p - 1) := by
              have h2k : 0 < 2 ^ Nat.log2 (p - 1) := by positivity
              nlinarith
            exact_mod_cast this
          calc vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m *
                Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ))
              = (vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m) *
                  Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by ring
            _ ≤ (v p * (4 : ℝ) ^ m) * Real.log (2 * (p : ℝ)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right hvle (by positivity)
                · exact hlog_le
                · exact le_of_lt hlog2p
                · exact mul_nonneg hvp_nonneg (by positivity)
            _ = v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) := by ring
            _ ≤ (m.factorial : ℝ) := hfact
        · have hvb_nonpos : vBlock v (Nat.log2 (p - 1)) ≤ 0 := le_of_not_gt hvb
          have hlogpos : 0 < Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (1 : ℕ) < 2 * 2 ^ Nat.log2 (p - 1) := by
              have h2k : 0 < 2 ^ Nat.log2 (p - 1) := by positivity
              nlinarith
            exact_mod_cast this
          have hnonpos : vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m *
              Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hvb_nonpos (by positivity))
              (le_of_lt hlogpos)
          have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos m
          linarith
    have hOdd := oddMult_ratio_le_of_tail (A := A) (B := B) (K := K) (C₀ := C₀)
      (C_E' := C_E') (v := v) (p := p) (m := m) (k := Nat.log2 (p - 1))
      (ε := ε) hpG hk2 hm2 hmA (hTailNotBad _) hpLow hSqrtTailp hXp2F hF4 hXp8
    obtain ⟨hSym, hrle, hTor⟩ := per_prime_analytic_estimates (A := A) (B := B)
      (p := p) (m := m) (K := K) (ε := ε) hK hε0 hAnm.1 hRange2 hm2
      hFge hAnm.2.1 hAnm.2.2.1 hAnm.2.2.2
    have hSym' : ((m : ℝ) ^ 2) / (F.card : ℝ) ≤ ε / 8 := by
      simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hSym
    have hrle' : m ≤ F.card / 4 := by
      have hreal : (m : ℝ) ≤ (F.card : ℝ) / 4 := by
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hrle
      have hfl : m ≤ ⌊(F.card : ℝ) / 4⌋₊ := Nat.le_floor hreal
      rw [show ⌊(F.card : ℝ) / 4⌋₊ = F.card / 4 from Nat.floor_div_eq_div F.card 4] at hfl
      exact hfl
    have hTor' : ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) /
        (F.card : ℝ) ≤ ε / 8 := by
      simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hTor
    have hOdd' : ((M1CleanTransfer.oddMultZeroSumTuples (perPrimeF A B p Xp)
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) /
        (((perPrimeF A B p Xp).card : ℝ) ^ m * (m.factorial : ℝ)) ≤ ε / 8 := by
      simpa [perPrimeF, hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hOdd
    have hRes := perPrime_factorial_bounds_of_estimates p A B Xp m hXp_lt (by omega)
      ε hε0 hε1 hFge hFle hF4 hSym' hrle' hTor' hOdd'
    refine ⟨le_trans hRes.1 (by linarith), ?_, ?_, ?_⟩
    · have hXratio : |(((Xp : ℝ) ^ m) / (p : ℝ)) - 1| ≤ ε := by
        simpa [hXpdef, M4Collisions.xn, M4Core.X_minus] using hfloorp m hm2 hRange
      have hB : |(((F.card : ℝ) ^ m) / (p : ℝ)) - 1| ≤ 4 * ε := by
        have := hNatp (F.card) Xp m hm2 hRange (by omega) hsize hXratio
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using this
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 2 ≤ 3) (le_of_lt hgood.2.1))
      have hpR : (0 : ℝ) < (p : ℝ) := by linarith
      have hFR : (0 : ℝ) < (F.card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) hF4)
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hratio : ((Composition.mF F m).card : ℝ) / ((p : ℝ) / (m.factorial : ℝ))
          = (((Composition.mF F m).card : ℝ) /
              ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
            (((F.card : ℝ) ^ m) / (p : ℝ)) := by
        field_simp [hpR.ne', hFR.ne', (pow_pos hFR m).ne', hfac.ne']
      rw [hratio]
      have hA1 : |(((Composition.mF F m).card : ℝ) /
          ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1| ≤ ε := hRes.1
      have hdecomp : (((Composition.mF F m).card : ℝ) /
            ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
          (((F.card : ℝ) ^ m) / (p : ℝ)) - 1
          = ((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ)) +
            ((((F.card : ℝ) ^ m) / (p : ℝ)) - 1) := by ring
      have hBabs : |(((F.card : ℝ) ^ m) / (p : ℝ))| ≤ 1 + 4 * ε := by
        calc |(((F.card : ℝ) ^ m) / (p : ℝ))|
            = |((((F.card : ℝ) ^ m) / (p : ℝ)) - 1) + 1| := by
              congr 1
              ring
          _ ≤ |(((F.card : ℝ) ^ m) / (p : ℝ)) - 1| + |(1 : ℝ)| := abs_add_le _ _
          _ ≤ 1 + 4 * ε := by linarith
      have hprod : |(((Composition.mF F m).card : ℝ) /
            ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
          (((F.card : ℝ) ^ m) / (p : ℝ)) - 1| ≤ 6 * ε := by
        rw [hdecomp]
        have h1 := abs_add_le
          (((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ)))
          ((((F.card : ℝ) ^ m) / (p : ℝ)) - 1)
        have h2 : |((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ))|
            ≤ ε * (1 + 4 * ε) := by
          rw [abs_mul]
          exact mul_le_mul hA1 hBabs (abs_nonneg _) (le_of_lt hε0)
        nlinarith [h1, h2, hB, hε0, hε1]
      nlinarith [hprod, hεη, hε0, hε1]
    · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
        (by simpa [perPrimeF, hFdef] using hRes.2.1)
    · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
        (by simpa [perPrimeF, hFdef] using hRes.2.2)
  · intro m hm2 hRange
    dsimp only
    set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
    set F : Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
      M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
    set r : ℕ := m - 1 with hrdef
    have hRange2 := hRange2p m hm2 hRange
    have hAnm := hAnp m hm2 hRange2
    have hX8m : 8 ≤ M4Core.X_minus p m := by
      have h16 := hX8p m hm2 hRange2
      have h16' : (16 : ℝ) ^ 3 ≤ (M4Core.X_minus p m : ℝ) := by
        calc (16 : ℝ) ^ 3 ≤ (16 : ℝ) ^ (m + 1) := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (M4Core.X_minus p m : ℝ) := h16
      have h8R : (8 : ℝ) ≤ (M4Core.X_minus p m : ℝ) := by
        norm_num at h16' ⊢
        linarith
      exact_mod_cast h8R
    have hδ2 : C_size / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2 := by
      have hlogp : 0 < Real.log (p : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (show 1 < p by omega))
      have h2 := hδmp 2 (by norm_num) hKlogp
      have h4 : 4 * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ Real.log 2 / 2 := by
        calc 4 * (C_size / (Real.log (p : ℝ)) ^ 2)
            = (2 : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by ring
          _ ≤ Real.log 2 / 2 := h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hd : C_size / (Real.log (p : ℝ)) ^ 2 ≤ (Real.log 2 / 2) / 4 := by linarith
      linarith
    obtain ⟨hFge0, hFle0, hF40⟩ :=
      per_prime_card_bounds_of_size hp hpSize hm2 hRange hX8m hδ2
    have hFge : (1 / 2 : ℝ) * (Xp : ℝ) ≤ (F.card : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFge0
    have hFle : (F.card : ℝ) ≤ 2 * (Xp : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFle0
    have hF4 : 4 ≤ F.card := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hF40
    have hXp0 : 0 < Xp := by
      have : 8 ≤ Xp := by simpa [hXpdef, M4Core.X_minus] using hX8m
      omega
    have hXp_lt : Xp < p := by
      simpa [hXpdef, M4Core.X_minus] using
        X_minus_lt_self (le_trans (by norm_num) (le_of_lt hgood.2.1)) hm2
    have hsize : |(F.card : ℝ) - (Xp : ℝ)| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have := hbound hp m 1 hm2 hRange (by norm_num) (by simp)
      simpa [hFdef, hXpdef, M4Core.X_minus] using this
    have hXp8 : 8 ≤ Xp := by
      simpa [hXpdef, M4Core.X_minus] using hX8m
    rcases eq_or_lt_of_le hm2 with hm2eq | hm2lt
    · -- m = 2, so r = 1
      have hR1 := perPrime_factorial_r_eq_one F (by omega)
      have hR1' : r = 1 := by simp [hrdef, ← hm2eq]
      rw [hR1']
      refine ⟨?_, ?_, ?_⟩
      · simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one]
        rw [hR1.1]
        have hFR : (0 : ℝ) < (F.card : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) hF4)
        field_simp [hFR.ne']
        norm_num
        linarith
      · rw [hR1.2.1]
        linarith
      · rw [hR1.2.2]
        linarith
    · have hm3 : 3 ≤ m := hm2lt
      have hr2 : 2 ≤ r := by simp [r]; omega
      have hr1 : 1 ≤ r := by omega
      have hδmr : ((r : ℝ) * (2 * C_size)) / (Real.log (p : ℝ)) ^ 2 ≤ Real.log 2 / 2 := by
        have hrle : (r : ℝ) ≤ (m : ℝ) := by
          dsimp [r]
          exact_mod_cast Nat.sub_le m 1
        have := hδmp m hm2 hRange
        have hden : 0 ≤ (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hrle hden
        exact le_trans (by simpa [mul_div_assoc'] using hmul) this
      have hXp2Fr : ((Xp : ℝ) / (F.card : ℝ)) ^ r ≤ 2 :=
        pow_X_div_card_le_two hCpos.le hXp0 hsize hδ2 hδmr hr1
      have hmAprev : m ∈ M4Collisions.admissiblePrevSet K (Nat.log2 (p - 1)) := by
        rw [M4Collisions.admissiblePrevSet, Finset.mem_Icc]
        refine ⟨hm3, Nat.le_floor ?_⟩
        have := mul_le_mul_of_nonneg_left hloglog2k (le_of_lt hK)
        linarith [hRange]
      have hOddPrev := oddMult_ratio_le_of_prev (A := A) (B := B) (K := K)
        (C₀ := C₀) (C_E' := C_E') (p := p) (m := m) (k := Nat.log2 (p - 1))
        (ε := ε) hpG hk2 hm3 hmAprev (hPrevNotBad _) hpLow hSqrtPrevp hXp2Fr hF4 hXp8
      obtain ⟨hSym, hrle, hTor⟩ := per_prime_analytic_estimates (A := A) (B := B)
        (p := p) (m := m) (K := K) (ε := ε) hK hε0 hAnm.1 hRange2 hm2
        hFge hAnm.2.1 hAnm.2.2.1 hAnm.2.2.2
      have hSym' : ((r : ℝ) ^ 2) / (F.card : ℝ) ≤ ε / 8 := by
        dsimp [r]
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using
          weaken_sym (R := F.card) (ε := ε) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hF4)) hSym
      have hrle' : r ≤ F.card / 4 := by
        have hreal : (r : ℝ) ≤ (F.card : ℝ) / 4 := by
          dsimp [r]
          exact weaken_r_le (R := F.card) hrle
        have hfl : r ≤ ⌊(F.card : ℝ) / 4⌋₊ := Nat.le_floor hreal
        rw [show ⌊(F.card : ℝ) / 4⌋₊ = F.card / 4 from Nat.floor_div_eq_div F.card 4] at hfl
        exact hfl
      have hTor' : ((r : ℝ) * (2 : ℝ) ^ r * 4 * (r.factorial : ℝ)) /
          (F.card : ℝ) ≤ ε / 8 := by
        dsimp [r]
        simpa using weaken_tor (R := F.card) (ε := ε)
          (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hF4)) hTor
      have hOddPrev' : ((M1CleanTransfer.oddMultZeroSumTuples (perPrimeF A B p Xp)
          (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) r).card : ℝ) /
          (((perPrimeF A B p Xp).card : ℝ) ^ r * (r.factorial : ℝ)) ≤ ε / 8 := by
        simpa [r, perPrimeF, hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hOddPrev
      have hRes := perPrime_factorial_bounds_of_estimates p A B Xp r hXp_lt hr1
        ε hε0 hε1 hFge hFle hF4 hSym' hrle' hTor' hOddPrev'
      refine ⟨le_trans hRes.1 (by linarith), ?_, ?_⟩
      · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
          (by simpa [perPrimeF, hFdef] using hRes.2.1)
      · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
          (by simpa [perPrimeF, hFdef] using hRes.2.2)



end EllipticCoverage.M4Capstone4
end
