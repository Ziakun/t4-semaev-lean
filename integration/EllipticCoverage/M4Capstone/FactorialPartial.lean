-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Capstone.FactorialPerPrime
public import EllipticCoverage.M4Collisions.FactorialBadFraction
public import EllipticCoverage.M4Size.DyadicSizeMesh
public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
public import EllipticCoverage.M1CleanTransfer.WordTransfer
public import EllipticCoverage.M4Core.Asymptotics
public import EllipticCoverage.M3Final.DensityAndFactorialClose
public import EllipticCoverage.M3DensityAssembly.DyadicBlockSum

@[expose] public section

namespace EllipticCoverage.M4Capstone

open Filter Finset
open scoped Topology
open EllipticCoverage.M4Collisions

set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable


noncomputable def vBlock (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty then
    (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).inf' h v else 0

lemma vBlock_le {v : ℕ → ℝ} {k p : ℕ}
    (hp : p ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1))) : vBlock v k ≤ v p := by
  have h : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty := ⟨p, hp⟩
  simp only [vBlock, h, ↓reduceDIte]
  exact Finset.inf'_le v hp

lemma vBlock_tendsto {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (vBlock v) atTop atTop := by
  rw [tendsto_atTop] at hv ⊢
  intro M
  rw [eventually_atTop] at ⊢
  have hvM : ∀ᶠ (a : ℕ) in atTop, M ≤ v a := hv M
  rw [eventually_atTop] at hvM
  obtain ⟨N, hN⟩ := hvM
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlt : 2 ^ k < 2 ^ k + 1 := Nat.lt_succ_self _
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    have hpoweq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have hne : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty := by
    refine ⟨2 ^ k + 1, ?_⟩
    rw [Finset.mem_Ioc]
    exact ⟨hlt, hle⟩
  simp only [vBlock, hne, ↓reduceDIte]
  apply Finset.le_inf'
  intro p hp
  rw [Finset.mem_Ioc] at hp
  apply hN
  have hpk : k < p := lt_of_le_of_lt (Nat.le_of_lt (Nat.lt_two_pow_self)) hp.1
  omega

lemma eventually_dyadicGoodPrimes_eq (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∀ᶠ k : ℕ in atTop,
      M4Collisions.dyadicGoodPrimes A B k = M3Final.dyadicBlock (2 ^ k) := by
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, (4 * A ^ 3 + 27 * B ^ 2).natAbs < 2 ^ K0 := by
    refine ⟨(4 * A ^ 3 + 27 * B ^ 2).natAbs + 1, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ _))
  rw [eventually_atTop]
  refine ⟨max K0 2, fun k hk => ?_⟩
  have hk0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hP3 : 3 < 2 ^ k := by
    have h4 : 4 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk2
      simpa using this
    omega
  have hPΔ : (4 * A ^ 3 + 27 * B ^ 2).natAbs < 2 ^ k :=
    lt_of_lt_of_le hK0 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk0)
  ext p
  simp only [M4Collisions.dyadicGoodPrimes, Finset.mem_filter, M3Final.mem_dyadicBlock]
  constructor
  · rintro ⟨hmem, -⟩
    exact hmem
  · intro hmem
    have hpp : Nat.Prime p := hmem.2.2.1
    have hpne : p ≠ 2 := hmem.2.2.2
    have hmem' : p ∈ M3Final.dyadicBlock (2 ^ k) := M3Final.mem_dyadicBlock.mpr hmem
    refine ⟨hmem, M4Size.isGoodPrime_of_mem_dyadicBlock_of_large hΔ hPΔ hP3 hmem', ?_⟩
    intro hdvd
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by
      have hpge : 2 ≤ p := hpp.two_le
      have : 2 < p := by
        rcases lt_or_eq_of_le hpge with h | h
        · exact h
        · exact absurd h.symm hpne
      exact_mod_cast this.le
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hdvd
    omega

private lemma tail_bad_fraction_tendsto
    {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        ((badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k).card : ℝ) /
          ((dyadicGoodPrimes A B k).card : ℝ)) atTop (nhds 0) := by
  have hv' : Tendsto (vBlock v) atTop atTop := vBlock_tendsto hv
  have hN : ∀ k p, 0 ≤ markovN A B K (vBlock v) k p := by
    intro k p
    unfold markovN
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (cnt_nonneg A B k p m (xn p m))
      (mul_nonneg (by positivity)
        (show (0 : ℝ) < (m.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos m).le)
  have hδpos : ∀ k, 0 < markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact lt_of_lt_of_le (deltaTail_pos C₀ C_E' K (vBlock v) hC₀ hCE k)
      (le_max_right _ _)
  have havg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        markovN A B K (vBlock v) k p ≤ markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact le_max_left _ _
  have hbase : Tendsto (fun k => Real.sqrt (deltaTail C₀ C_E' K (vBlock v) k)) atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK (vBlock v) hv')
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (markovDelta A B C₀ C_E' K (vBlock v) k)) =ᶠ[atTop]
      (fun k => Real.sqrt (deltaTail C₀ C_E' K (vBlock v) k)) := by
    filter_upwards [eventually_avg_le_deltaTail hprop hK (vBlock v)] with k hk
    congr 1
    unfold markovDelta
    exact max_eq_right hk
  have hδ0 : Tendsto (fun k => Real.sqrt (markovDelta A B C₀ C_E' K (vBlock v) k))
      atTop (nhds 0) := Filter.Tendsto.congr' heq.symm hbase
  have hmarkov := tendsto_real_bad_fraction_of_markov
    (fun k => dyadicGoodPrimes A B k)
    (fun k p => markovN A B K (vBlock v) k p)
    (markovDelta A B C₀ C_E' K (vBlock v)) hN hδpos havg hδ0
  have hcardle : ∀ k, (badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k).card ≤
      (((dyadicGoodPrimes A B k).filter
        (fun p => Real.sqrt (markovDelta A B C₀ C_E' K (vBlock v) k) <
          markovN A B K (vBlock v) k p))).card := by
    intro k
    have hbs : badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k =
        (dyadicGoodPrimes A B k).filter
          (fun p => ∃ m ∈ admissibleTailSet (vBlock v) K k,
            Real.sqrt (markovDelta A B C₀ C_E' K (vBlock v) k) <
              (cnt A B k p m (xn p m) : ℝ) /
                ((xn p m : ℝ) ^ m * (m.factorial : ℝ))) := rfl
    rw [hbs]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpG, m, hmA, hgt⟩ := hp
    refine ⟨hpG, ?_⟩
    have hnonneg : ∀ i ∈ admissibleTailSet (vBlock v) K k,
        0 ≤ (cnt A B k p i (xn p i) : ℝ) /
            ((xn p i : ℝ) ^ i * (i.factorial : ℝ)) := by
      intro i hi
      exact div_nonneg (cnt_nonneg A B k p i (xn p i))
        (mul_nonneg (by positivity)
          (show (0 : ℝ) < (i.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos i).le)
    exact lt_of_lt_of_le hgt
      (by simpa [markovN] using Finset.single_le_sum hnonneg hmA)
  have hbad_nonneg : ∀ k,
      (0 : ℝ) ≤ (badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k).card /
        ((dyadicGoodPrimes A B k).card : ℝ) := fun k => by positivity
  have hbad_le : ∀ᶠ k : ℕ in atTop,
      (badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k).card /
          ((dyadicGoodPrimes A B k).card : ℝ) ≤
        (((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (markovDelta A B C₀ C_E' K (vBlock v) k) <
            markovN A B K (vBlock v) k p))).card /
          ((dyadicGoodPrimes A B k).card : ℝ) :=
    Filter.Eventually.of_forall (fun k =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle k) (by positivity))
  exact squeeze_zero' (Filter.Eventually.of_forall hbad_nonneg) hbad_le
    (by simpa using hmarkov)

lemma dyadicBlock_index_unique {a b p : ℕ}
    (ha : p ∈ M3Final.dyadicBlock (2 ^ a))
    (hb : p ∈ M3Final.dyadicBlock (2 ^ b)) : a = b := by
  rw [M3Final.mem_dyadicBlock] at ha hb
  obtain ⟨ha1, ha2, -, -⟩ := ha
  obtain ⟨hb1, hb2, -, -⟩ := hb
  rcases le_total a b with hab | hba
  · rcases eq_or_lt_of_le hab with h | hlt
    · exact h
    · exfalso
      have h1 : a + 1 ≤ b := Nat.succ_le_of_lt hlt
      have hpow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h1
      have hpoweq : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
      omega
  · rcases eq_or_lt_of_le hba with h | hlt
    · exact h.symm
    · exfalso
      have h1 : b + 1 ≤ a := Nat.succ_le_of_lt hlt
      have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h1
      have hpoweq : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
      omega

private lemma prev_bad_fraction_tendsto
    {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ}
    (hprop : M4Collisions.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K) :
    Tendsto (fun k =>
        ((badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card : ℝ) /
          ((dyadicGoodPrimes A B k).card : ℝ)) atTop (nhds 0) := by
  have hN : ∀ k p, 0 ≤ markovPrevN A B K k p := by
    intro k p
    unfold markovPrevN
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (cntPrev_nonneg A B k p m (xn p m))
      (mul_nonneg (by positivity)
        (show (0 : ℝ) < ((m - 1).factorial : ℝ) from
          by exact_mod_cast Nat.factorial_pos (m - 1)).le)
  have hδpos : ∀ k, 0 < markovDeltaPrev A B C₀ C_E' K k := by
    intro k
    exact lt_of_lt_of_le (deltaTailPrev_pos C₀ C_E' K hC₀ hCE k)
      (le_max_right _ _)
  have havg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        markovPrevN A B K k p ≤ markovDeltaPrev A B C₀ C_E' K k := by
    intro k
    exact le_max_left _ _
  have hbase : Tendsto (fun k => Real.sqrt (deltaTailPrev C₀ C_E' K k)) atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (tendsto_deltaTailPrev_zero C₀ C_E' K hC₀.le hCE hK)
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (markovDeltaPrev A B C₀ C_E' K k)) =ᶠ[atTop]
      (fun k => Real.sqrt (deltaTailPrev C₀ C_E' K k)) := by
    filter_upwards [eventually_avgPrev_le_deltaTailPrev hprop hK] with k hk
    congr 1
    unfold markovDeltaPrev
    exact max_eq_right hk
  have hδ0 : Tendsto (fun k => Real.sqrt (markovDeltaPrev A B C₀ C_E' K k))
      atTop (nhds 0) := Filter.Tendsto.congr' heq.symm hbase
  have hmarkov := tendsto_real_bad_fraction_of_markov
    (fun k => dyadicGoodPrimes A B k) (fun k p => markovPrevN A B K k p)
    (markovDeltaPrev A B C₀ C_E' K) hN hδpos havg hδ0
  have hcardle : ∀ k, (badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card ≤
      (((dyadicGoodPrimes A B k).filter
        (fun p => Real.sqrt (markovDeltaPrev A B C₀ C_E' K k) <
          markovPrevN A B K k p))).card := by
    intro k
    have hbs : badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k =
        (dyadicGoodPrimes A B k).filter
          (fun p => ∃ m ∈ admissiblePrevSet K k,
            Real.sqrt (markovDeltaPrev A B C₀ C_E' K k) <
              (cntPrev A B k p m (xn p m) : ℝ) /
                ((xn p m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) := rfl
    rw [hbs]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpG, m, hmA, hgt⟩ := hp
    refine ⟨hpG, ?_⟩
    have hnonneg : ∀ i ∈ admissiblePrevSet K k,
        0 ≤ (cntPrev A B k p i (xn p i) : ℝ) /
            ((xn p i : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ)) := by
      intro i hi
      exact div_nonneg (cntPrev_nonneg A B k p i (xn p i))
        (mul_nonneg (by positivity)
          (show (0 : ℝ) < ((i - 1).factorial : ℝ) from
            by exact_mod_cast Nat.factorial_pos (i - 1)).le)
    exact lt_of_lt_of_le hgt
      (by simpa [markovPrevN] using Finset.single_le_sum hnonneg hmA)
  have hbad_nonneg : ∀ k,
      (0 : ℝ) ≤ (badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card /
        ((dyadicGoodPrimes A B k).card : ℝ) := fun k => by positivity
  have hbad_le : ∀ᶠ k : ℕ in atTop,
      (badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card /
          ((dyadicGoodPrimes A B k).card : ℝ) ≤
        (((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (markovDeltaPrev A B C₀ C_E' K k) <
            markovPrevN A B K k p))).card /
          ((dyadicGoodPrimes A B k).card : ℝ) :=
    Filter.Eventually.of_forall (fun k =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle k) (by positivity))
  exact squeeze_zero' (Filter.Eventually.of_forall hbad_nonneg) hbad_le
    (by simpa using hmarkov)

noncomputable def ETail (A B : ℤ) (K C₀ C_E' : ℝ) (v : ℕ → ℝ) : Set ℕ :=
  {p | ¬ M4Core.IsGoodPrime A B p} ∪
    {p | ∃ k, p ∈ badTailSet A B K (vBlock v)
      (markovDelta A B C₀ C_E' K (vBlock v)) k}

noncomputable def EPrev (A B : ℤ) (K C₀ C_E' : ℝ) : Set ℕ :=
  {p | ¬ M4Core.IsGoodPrime A B p} ∪
    {p | ∃ k, p ∈ badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k}

lemma mem_ETail {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p : ℕ} :
    p ∈ ETail A B K C₀ C_E' v ↔
      ¬ M4Core.IsGoodPrime A B p ∨
        ∃ k, p ∈ badTailSet A B K (vBlock v)
          (markovDelta A B C₀ C_E' K (vBlock v)) k := Iff.rfl

lemma mem_EPrev {A B : ℤ} {K C₀ C_E' : ℝ} {p : ℕ} :
    p ∈ EPrev A B K C₀ C_E' ↔
      ¬ M4Core.IsGoodPrime A B p ∨
        ∃ k, p ∈ badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k := Iff.rfl

lemma eventually_dyadicBadFinset_ETail_subset {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K C₀ C_E' : ℝ} {v : ℕ → ℝ} :
    ∀ᶠ k : ℕ in atTop,
      M4Size.dyadicBadFinset (ETail A B K C₀ C_E' v) k ⊆
        badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k := by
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

lemma eventually_blockPrimeCount_eq_dyadicGoodPrimes {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∀ᶠ k : ℕ in atTop,
      M3DensityAssembly.blockPrimeCount k = (dyadicGoodPrimes A B k).card := by
  filter_upwards [eventually_dyadicGoodPrimes_eq A B hΔ, eventually_ge_atTop (1 : ℕ)]
    with k heq hk
  rw [M4Size.blockPrimeCount_eq_dyadicBlock_card k hk, heq]

lemma tendsto_blockBadCount_ETail_ratio {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        (M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0) := by
  have hlim := tail_bad_fraction_tendsto hprop hC₀ hCE hK hv
  have hcard : ∀ᶠ k : ℕ in atTop,
      M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k ≤
        (badTailSet A B K (vBlock v) (markovDelta A B C₀ C_E' K (vBlock v)) k).card := by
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

lemma eventually_dyadicBadFinset_EPrev_subset {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K C₀ C_E' : ℝ} :
    ∀ᶠ k : ℕ in atTop,
      M4Size.dyadicBadFinset (EPrev A B K C₀ C_E') k ⊆
        badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k := by
  filter_upwards [eventually_dyadicGoodPrimes_eq A B hΔ] with k heq
  intro p hp
  rw [M4Size.dyadicBadFinset, Finset.mem_filter] at hp
  obtain ⟨hpblock, hpE⟩ := hp
  rw [mem_EPrev] at hpE
  rcases hpE with hbad | ⟨j, hj⟩
  · exfalso
    apply hbad
    have hmemG : p ∈ dyadicGoodPrimes A B k := by rw [heq]; exact hpblock
    exact (Finset.mem_filter.mp hmemG).2.1
  · have hpdg : p ∈ dyadicGoodPrimes A B j := (Finset.mem_filter.mp hj).1
    have hpj : p ∈ M3Final.dyadicBlock (2 ^ j) := (Finset.mem_filter.mp hpdg).1
    have hjk : j = k := dyadicBlock_index_unique hpj hpblock
    simpa [hjk] using hj

lemma tendsto_blockBadCount_EPrev_ratio {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {C₀ C_E' K : ℝ} {P₀ : ℕ}
    (hprop : M4Collisions.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K) :
    Tendsto (fun k =>
        (M3DensityAssembly.blockBadCount (EPrev A B K C₀ C_E') k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0) := by
  have hlim := prev_bad_fraction_tendsto hprop hC₀ hCE hK
  have hcard : ∀ᶠ k : ℕ in atTop,
      M3DensityAssembly.blockBadCount (EPrev A B K C₀ C_E') k ≤
        (badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card := by
    filter_upwards [eventually_dyadicBadFinset_EPrev_subset (A := A) (B := B) hΔ
      (K := K) (C₀ := C₀) (C_E' := C_E'), eventually_ge_atTop (1 : ℕ)]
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



lemma eventually_mul_inv_log_sq_le {K : ℝ} (hK : 0 < K)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      (m : ℝ) * C / (Real.log (p : ℝ)) ^ 2 ≤ ε := by
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : 0 < max 1 (K * C / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hlog.eventually (eventually_ge_atTop (max 1 (K * C / ε)))]
    with p hp
  intro m hm hRange
  have hL1 : 1 ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp
  have hLpos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one hL1
  have hLge : K * C / ε ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hp
  have hloglog : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) :=
    Real.log_le_self (le_of_lt hLpos)
  have hm' : (m : ℝ) ≤ K * Real.log (p : ℝ) := le_trans hRange
    (mul_le_mul_of_nonneg_left hloglog hK.le)
  have hmC : (m : ℝ) * C ≤ K * Real.log (p : ℝ) * C :=
    mul_le_mul_of_nonneg_right hm' hC
  have hKC : 0 ≤ K * C := mul_nonneg hK.le hC
  have hdiv : K * C / Real.log (p : ℝ) ≤ ε := by
    rw [div_le_iff₀ hLpos]
    have h := (div_le_iff₀ hε).mp hLge
    linarith
  have hsq : Real.log (p : ℝ) ^ 2 = Real.log (p : ℝ) * Real.log (p : ℝ) := by ring
  rw [hsq, div_le_iff₀ (by positivity)]
  calc (m : ℝ) * C ≤ K * Real.log (p : ℝ) * C := hmC
    _ = (K * C / Real.log (p : ℝ)) * (Real.log (p : ℝ) * Real.log (p : ℝ)) := by
        field_simp [ne_of_gt hLpos]
    _ ≤ ε * (Real.log (p : ℝ) * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)

lemma eventually_floor_rpow_pow_ratio {K : ℝ} (hK : 0 < K)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      |((Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ m) / (p : ℝ) - 1| ≤ ε := by
  filter_upwards [M4Core.eventually_log_rpow_le_rpow_inv_log K 2 hK,
    eventually_mul_inv_log_sq_le (K := K) hK (C := 1) (ε := ε) zero_le_one hε0,
    eventually_ge_atTop (2 : ℕ)] with p hlog2 hsmall hp2
  intro m hm hRange
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  set a : ℝ := (p : ℝ) ^ (1 / (m : ℝ))
  set X : ℕ := Nat.floor a
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hp0 _
  have ha1 : 1 ≤ a := by
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (m : ℝ))]
      nlinarith [show (2:ℝ) ≤ (m:ℝ) by exact_mod_cast hm]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ p)
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / (m : ℝ)) := by simp
      _ ≤ (p : ℝ) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hp1 (by positivity)
  have hXle : (X : ℝ) ≤ a := Nat.floor_le (le_of_lt ha_pos)
  have hXge : a - 1 ≤ (X : ℝ) := by
    have h := Nat.lt_floor_add_one a
    linarith
  have hXm_le : (X : ℝ) ^ m ≤ (p : ℝ) := by
    have h := M4Collisions.floor_rpow_pow_le (a := (p : ℝ)) (le_of_lt hp0) m (by omega)
    simpa only [X, a] using h
  have hpow_a : a ^ m = (p : ℝ) := by
    dsimp [a]
    rw [show (1 / (m : ℝ)) = ((m : ℝ)⁻¹) by ring]
    exact Real.rpow_inv_natCast_pow (le_of_lt hp0) (by omega)
  have ht_le : 1 / a ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact ha1
  have ht_nonneg : 0 ≤ 1 / a := by positivity
  have hbern : 1 - (m : ℝ) * (1 / a) ≤ (1 - 1 / a) ^ m := by
    have h := one_add_mul_le_pow (a := -(1 / a)) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using h
  have hfactor : (a - 1) ^ m = (p : ℝ) * (1 - 1 / a) ^ m := by
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have : a - 1 = a * (1 - 1 / a) := by field_simp [ha_ne]
    rw [this, mul_pow, hpow_a]
  have hlog2p_le : (Real.log (p : ℝ)) ^ 2 ≤ a := by
    have hlp : Real.log (p : ℝ) ≤ Real.log (2 * (p : ℝ)) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have hlogpos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq : (Real.log (p : ℝ)) ^ 2 ≤ (Real.log (2 * (p : ℝ))) ^ 2 := by
      apply sq_le_sq'
      · linarith [le_of_lt hlogpos, hlp]
      · exact hlp
    have hRange2 : (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) := by
      have h1 : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (2 * (p : ℝ))) := by
        apply Real.log_le_log hlogpos hlp
      exact le_trans hRange (mul_le_mul_of_nonneg_left h1 hK.le)
    have h' : (Real.log (2 * (p : ℝ))) ^ 2 ≤ a := by
      simpa only [a, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hlog2 m hm hRange2
    exact le_trans hsq h'
  have ht_small : (m : ℝ) * (1 / a) ≤ ε := by
    have ha_ge : (Real.log (p : ℝ)) ^ 2 ≤ a := hlog2p_le
    have hlogpos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have h1 : 1 / a ≤ 1 / (Real.log (p : ℝ)) ^ 2 := by
      rw [one_div_le_one_div (by positivity) (pow_pos hlogpos 2)]
      exact ha_ge
    have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
    calc (m : ℝ) * (1 / a) ≤ (m : ℝ) * (1 / (Real.log (p : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hm_nonneg
      _ = (m : ℝ) * 1 / (Real.log (p : ℝ)) ^ 2 := by ring
      _ ≤ ε := hsmall m hm hRange
  have hlow : (p : ℝ) * (1 - ε) ≤ (X : ℝ) ^ m := by
    calc (p : ℝ) * (1 - ε) ≤ (p : ℝ) * (1 - (m : ℝ) * (1 / a)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hp0)
          nlinarith [ht_small]
      _ ≤ (p : ℝ) * (1 - 1 / a) ^ m := by
          apply mul_le_mul_of_nonneg_left hbern (le_of_lt hp0)
      _ = (a - 1) ^ m := hfactor.symm
      _ ≤ (X : ℝ) ^ m := pow_le_pow_left₀ (by linarith) hXge m
  have hratio_ge : 1 - ε ≤ ((X : ℝ) ^ m) / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    linarith
  have hratio_le : ((X : ℝ) ^ m) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp0]
    exact hXm_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EllipticCoverage.M4Capstone

namespace EllipticCoverage.M4Capstone

open Filter Finset
open scoped Topology

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
  have hsum : (∑ i ∈ Finset.range 2, x ^ i / ((i.factorial : ℕ) : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  rw [abs_of_nonneg hx0] at h
  norm_num [Nat.factorial] at h
  have hle : Real.exp x ≤ 1 + x + x ^ 2 := by
    rw [abs_le] at h
    linarith [h.2]
  nlinarith [sq_nonneg x]

lemma eventually_nat_pow_ratio_of_size {K C_size ε : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C_size) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∀ᶠ p : ℕ in atTop, ∀ (N X m : ℕ), 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      4 ≤ X →
      |(N : ℝ) - (X : ℝ)| ≤ C_size * (X : ℝ) / (Real.log (p : ℝ)) ^ 2 →
      |((X : ℝ) ^ m) / (p : ℝ) - 1| ≤ ε →
      |((N : ℝ) ^ m) / (p : ℝ) - 1| ≤ 4 * ε := by
  filter_upwards [eventually_mul_inv_log_sq_le (K := K) hK (C := C_size) hC hε0,
    eventually_ge_atTop (2 : ℕ)] with p hsmall hp2
  intro N X m hm hRange hX4 hsize hXr
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hLpos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  set δ : ℝ := C_size / (Real.log (p : ℝ)) ^ 2 with hδdef
  have hδ0 : 0 ≤ δ := div_nonneg hC (by positivity)
  have hmδ : (m : ℝ) * δ ≤ ε := by
    have h := hsmall m hm hRange
    have heq : (m : ℝ) * δ = (m : ℝ) * C_size / (Real.log (p : ℝ)) ^ 2 := by
      dsimp [δ]; ring
    rw [heq]
    exact h
  have hδ_le : δ ≤ 1 / 2 := by
    have h2δ : 2 * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm2R hδ0
    nlinarith [hmδ, hε1, hδ0]
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hsize' : |(N : ℝ) - (X : ℝ)| ≤ δ * (X : ℝ) := by
    calc |(N : ℝ) - (X : ℝ)| ≤ C_size * (X : ℝ) / (Real.log (p : ℝ)) ^ 2 := hsize
      _ = δ * (X : ℝ) := by dsimp [δ]; ring
  have hN_low : (X : ℝ) * (1 - δ) ≤ (N : ℝ) := by
    have h := (abs_le.mp hsize').1
    nlinarith
  have hN_up : (N : ℝ) ≤ (X : ℝ) * (1 + δ) := by
    have h := (abs_le.mp hsize').2
    nlinarith
  have hNpos : 0 < (N : ℝ) := by
    have hpos : 0 < (X : ℝ) * (1 - δ) := mul_pos (by positivity) (by linarith)
    linarith
  have hbern : 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using h
  have hexp : (1 + δ) ^ m ≤ 1 + 2 * ((m : ℝ) * δ) := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : (1 + δ) ^ m ≤ (Real.exp δ) ^ m :=
      pow_le_pow_left₀ (by linarith) h1 m
    have h3 : (Real.exp δ) ^ m = Real.exp ((m : ℝ) * δ) := by
      rw [← Real.exp_nat_mul]
    rw [h3] at h2
    have hx0 : 0 ≤ (m : ℝ) * δ := mul_nonneg hm0.le hδ0
    have hx1 : (m : ℝ) * δ ≤ 1 := le_trans hmδ (le_trans hε1 (by norm_num))
    exact le_trans h2 (exp_le_one_add_two_mul hx0 hx1)
  have hpow_up : (N : ℝ) ^ m ≤ (X : ℝ) ^ m * (1 + δ) ^ m := by
    calc (N : ℝ) ^ m ≤ ((X : ℝ) * (1 + δ)) ^ m :=
          pow_le_pow_left₀ hNpos.le hN_up m
      _ = (X : ℝ) ^ m * (1 + δ) ^ m := mul_pow _ _ _
  have hpow_low : (X : ℝ) ^ m * (1 - δ) ^ m ≤ (N : ℝ) ^ m := by
    calc (X : ℝ) ^ m * (1 - δ) ^ m = ((X : ℝ) * (1 - δ)) ^ m := (mul_pow _ _ _).symm
      _ ≤ (N : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hN_low m
  have hXm_ge : (p : ℝ) * (1 - ε) ≤ (X : ℝ) ^ m := by
    have h := (abs_le.mp hXr).1
    have hge : 1 - ε ≤ ((X : ℝ) ^ m) / (p : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hp0.le
    field_simp [ne_of_gt hp0] at hmul
    linarith
  have hXm_le : (X : ℝ) ^ m ≤ (p : ℝ) * (1 + ε) := by
    have h := (abs_le.mp hXr).2
    have hle : ((X : ℝ) ^ m) / (p : ℝ) ≤ 1 + ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hp0.le
    field_simp [ne_of_gt hp0] at hmul
    linarith
  have hNm_ge : (p : ℝ) * (1 - ε) * (1 - (m : ℝ) * δ) ≤ (N : ℝ) ^ m := by
    calc (p : ℝ) * (1 - ε) * (1 - (m : ℝ) * δ)
        ≤ (X : ℝ) ^ m * (1 - (m : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hXm_ge (by linarith [hmδ, hε1])
      _ ≤ (X : ℝ) ^ m * (1 - δ) ^ m :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ ≤ (N : ℝ) ^ m := hpow_low
  have hNm_le : (N : ℝ) ^ m ≤ (p : ℝ) * (1 + ε) * (1 + 2 * ((m : ℝ) * δ)) := by
    calc (N : ℝ) ^ m ≤ (X : ℝ) ^ m * (1 + δ) ^ m := hpow_up
      _ ≤ ((p : ℝ) * (1 + ε)) * (1 + 2 * ((m : ℝ) * δ)) := by
          apply mul_le_mul hXm_le hexp (by positivity) (by positivity)
  have hlow2 : 1 - 2 * ε ≤ (1 - ε) * (1 - (m : ℝ) * δ) := by
    nlinarith [hmδ, hε0.le, hδ0, mul_nonneg hε0.le (mul_nonneg hm0.le hδ0)]
  have hup2 : (1 + ε) * (1 + 2 * ((m : ℝ) * δ)) ≤ 1 + 4 * ε := by
    have hprod : 2 * ε * ((m : ℝ) * δ) ≤ 2 * ε * ε :=
      mul_le_mul_of_nonneg_left hmδ (by positivity)
    nlinarith [hprod, hε0.le, hε1]
  have hratio_ge : 1 - 4 * ε ≤ ((N : ℝ) ^ m) / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    have h1 : (p : ℝ) * (1 - 4 * ε) ≤ (p : ℝ) * (1 - 2 * ε) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      linarith
    have h2 : (p : ℝ) * (1 - 2 * ε) ≤ (p : ℝ) * ((1 - ε) * (1 - (m : ℝ) * δ)) :=
      mul_le_mul_of_nonneg_left hlow2 hp0.le
    have h3 : (p : ℝ) * ((1 - ε) * (1 - (m : ℝ) * δ)) =
        (p : ℝ) * (1 - ε) * (1 - (m : ℝ) * δ) := by ring
    linarith [h1, h2, h3, hNm_ge]
  have hratio_le : ((N : ℝ) ^ m) / (p : ℝ) ≤ 1 + 4 * ε := by
    rw [div_le_iff₀ hp0]
    have h2 : (p : ℝ) * ((1 + ε) * (1 + 2 * ((m : ℝ) * δ))) ≤
        (p : ℝ) * (1 + 4 * ε) := mul_le_mul_of_nonneg_left hup2 hp0.le
    have h3 : (p : ℝ) * (1 + ε) * (1 + 2 * ((m : ℝ) * δ)) =
        (p : ℝ) * ((1 + ε) * (1 + 2 * ((m : ℝ) * δ))) := by ring
    linarith [hNm_le, h2, h3]
  exact abs_le.mpr ⟨by linarith, by linarith⟩



lemma pointX_congr {A B : ℤ} {p u X X' : ℕ} [Fact p.Prime]
    (hXX : X ≤ X') (hX'p : X' < p) :
    ∀ P ∈ M4Core.dilatedIntervalPoints A B p u X,
      M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P =
        M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P := by
  intro P hP
  have hP' : P ∈ M4Core.dilatedIntervalPoints A B p u X' := by
    simpa only [M4Core.dilatedIntervalPoints] using
      (M4Core.intervalPoints_mono p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) hXX
        (by simpa only [M4Core.dilatedIntervalPoints] using hP))
  obtain ⟨hns, hPeq⟩ := M4Energy.pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X) hP
  obtain ⟨hns', hPeq'⟩ := M4Energy.pointY_spec (A := A) (B := B) (p := p) (u := u) (X := X') hP'
  have hEq : WeierstrassCurve.Affine.Point.some
        (((M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P : ℤ) : ZMod p))
        (M4Energy.pointY (A := A) (B := B) (p := p) (u := u) (X := X') P) hns' =
      WeierstrassCurve.Affine.Point.some
        (((M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p))
        (M4Energy.pointY (A := A) (B := B) (p := p) (u := u) (X := X) P) hns :=
    hPeq'.symm.trans hPeq
  have hxmod : ((M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P : ℤ) : ZMod p) =
      ((M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P : ℤ) : ZMod p) :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _ |>.mp hEq).1
  have hdvd : (p : ℤ) ∣
      M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P -
        M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hxmod
  have hy := Finset.mem_Icc.mp
    (M4Energy.pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X') hP')
  have hx := Finset.mem_Icc.mp
    (M4Energy.pointX_mem (A := A) (B := B) (p := p) (u := u) (X := X) hP)
  by_contra hne
  have hpos : (0 : ℤ) < |M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P -
      M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P| := by
    rw [abs_pos]
    intro h0
    exact hne (sub_eq_zero.mp h0).symm
  have hdvd' : (p : ℤ) ∣ |M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P -
      M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P| :=
    (dvd_abs _ _).mpr hdvd
  have hle := Int.le_of_dvd hpos hdvd'
  have hlt : |M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X) P -
      M4Energy.pointX (A := A) (B := B) (p := p) (u := u) (X := X') P| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  omega

lemma oddMultZeroSumTuples_congr {G α : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] [DecidableEq α] {F : Finset G} {x y : G → α}
    (h : ∀ P ∈ F, x P = y P) (r : ℕ) :
    M1CleanTransfer.oddMultZeroSumTuples F x r =
      M1CleanTransfer.oddMultZeroSumTuples F y r := by
  classical
  unfold M1CleanTransfer.oddMultZeroSumTuples
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_univ] at hp
  have hmem : (∀ i, p.1 i ∈ F) ∧ (∀ i, p.2 i ∈ F) →
      (∀ a : α, M1CleanTransfer.abscissaMultiplicity p x a =
        M1CleanTransfer.abscissaMultiplicity p y a) := by
    rintro ⟨h1, h2⟩ a
    simp only [M1CleanTransfer.abscissaMultiplicity, Finset.card_filter]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; rw [h _ (h1 i)]
    · apply Finset.sum_congr rfl; intro i _; rw [h _ (h2 i)]
  by_cases hp : (∀ i, p.1 i ∈ F) ∧ (∀ i, p.2 i ∈ F)
  · simp only [hp]
    have hab := hmem hp
    simp only [hab]
  · constructor <;> intro h <;> exact absurd ⟨h.1, h.2.1⟩ hp


lemma X_minus_le_X_plus {p k m : ℕ} (hp : p ≤ 2 * 2 ^ k) (hm : 1 ≤ m) :
    M4Core.X_minus p m ≤ M4Core.X_plus (2 ^ k) m := by
  unfold M4Core.X_minus M4Core.X_plus
  apply Nat.floor_mono
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hbase : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hpR : (p : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hp
  have hpow : (p : ℝ) ^ (1 / (m : ℝ)) ≤
      (((2 * 2 ^ k : ℕ) : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow hbase hpR (by positivity)
  simpa using hpow

lemma card_bounds_of_size {N X : ℕ} {C L : ℝ}
    (hX8 : 8 ≤ X)
    (hsize : |(N : ℝ) - (X : ℝ)| ≤ C * (X : ℝ) / L ^ 2)
    (hδ : C / L ^ 2 ≤ 1 / 2) :
    (1 / 2 : ℝ) * (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * (X : ℝ) ∧ 4 ≤ N := by
  set δ : ℝ := C / L ^ 2 with hδdef
  have hδX : C * (X : ℝ) / L ^ 2 = δ * (X : ℝ) := by rw [hδdef]; ring
  rw [hδX] at hsize
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have habs := abs_le.mp hsize
  have hmul : δ * (X : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right hδ hX0
  constructor
  · linarith [habs.1]
  constructor
  · linarith [habs.2]
  · have hNR : (4 : ℝ) ≤ (N : ℝ) := by
      have h4 : (4 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) := by
        have hX8R : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
        linarith
      linarith [habs.1, hmul]
    exact_mod_cast hNR


lemma oddMult_ratio_le_of_tail
    {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p m k : ℕ} [Fact p.Prime]
    {ε : ℝ}
    (hpG : p ∈ M4Collisions.dyadicGoodPrimes A B k)
    (hk2 : 2 ≤ k) (hm2 : 2 ≤ m)
    (hmA : m ∈ M4Collisions.admissibleTailSet (vBlock v) K k)
    (hnotBad : p ∉ M4Collisions.badTailSet A B K (vBlock v)
      (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v)) k)
    (hpLow : p ≤ 2 * 2 ^ k)
    (hδsmall : Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16)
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
  set δ : ℝ := M4Collisions.markovDelta A B C₀ C_E' K (vBlock v) k with hδdef
  have hle : ¬ Real.sqrt δ <
      (M4Collisions.cnt A B k p m Xp : ℝ) / ((Xp : ℝ) ^ m * (m.factorial : ℝ)) := by
    intro hlt
    apply hnotBad
    rw [M4Collisions.badTailSet, Finset.mem_filter]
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

lemma eventually_exp_mul_log_div_X_minus_le {K C η : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) / (M4Core.X_minus P m : ℝ) ≤ η := by
  have hbound := M4Core.eventually_exp_mul_log_div_X_minus_le_exp_neg K C hK hC
  have hlim := M4Core.tendsto_exp_neg_s_zero_const K hK 2 (by norm_num)
  have hsmall : ∀ᶠ P : ℕ in atTop,
      Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 2)) ≤ η :=
    hlim.eventually (Iic_mem_nhds hη)
  filter_upwards [hbound, hsmall] with P hb hs
  intro m hm hrange
  exact le_trans (hb m hm hrange) hs

lemma pow_X_div_card_le_two {N X m : ℕ} {C_size L : ℝ}
    (hC : 0 ≤ C_size) (hX0 : 0 < X)
    (hsize : |(N : ℝ) - (X : ℝ)| ≤ C_size * (X : ℝ) / L ^ 2)
    (hδ2 : C_size / L ^ 2 ≤ 1 / 2)
    (hδm : (m : ℝ) * (2 * C_size) / L ^ 2 ≤ Real.log 2 / 2)
    (_hm1 : 1 ≤ m) :
    ((X : ℝ) / (N : ℝ)) ^ m ≤ 2 := by
  set δ : ℝ := C_size / L ^ 2 with hδdef
  have hδX : C_size * (X : ℝ) / L ^ 2 = δ * (X : ℝ) := by rw [hδdef]; ring
  rw [hδX] at hsize
  have hX0R : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX0
  have hδm' : (m : ℝ) * (2 * δ) ≤ Real.log 2 := by
    have : (m : ℝ) * (2 * C_size) / L ^ 2 = (m : ℝ) * (2 * δ) := by
      rw [hδdef]; ring
    rw [this] at hδm
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hδnn : 0 ≤ δ := by
    rw [hδdef]
    exact div_nonneg hC (sq_nonneg L)
  have hNlow : (1 - δ) * (X : ℝ) ≤ (N : ℝ) := by
    have habs := abs_le.mp hsize
    linarith [habs.1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1δ : (0 : ℝ) < 1 - δ := by linarith
    have : (0 : ℝ) < (1 - δ) * (X : ℝ) := mul_pos h1δ hX0R
    linarith
  have h1δpos : (0 : ℝ) < 1 - δ := by linarith
  have hratio : (X : ℝ) / (N : ℝ) ≤ 1 / (1 - δ) := by
    rw [div_le_iff₀ hNpos]
    have htmp : (1 : ℝ) / (1 - δ) * (N : ℝ) = (N : ℝ) / (1 - δ) := by ring
    rw [htmp, le_div_iff₀ h1δpos]
    linarith
  have hratio2 : (X : ℝ) / (N : ℝ) ≤ 1 + 2 * δ := by
    have hle : 1 / (1 - δ) ≤ 1 + 2 * δ := by
      rw [div_le_iff₀ h1δpos]
      nlinarith [hδnn, hδ2]
    linarith
  have hbase : (0 : ℝ) ≤ (X : ℝ) / (N : ℝ) := by positivity
  have h1 : ((X : ℝ) / (N : ℝ)) ^ m ≤ (1 + 2 * δ) ^ m :=
    pow_le_pow_left₀ hbase hratio2 m
  have h2 : (1 + 2 * δ) ^ m ≤ Real.exp ((m : ℝ) * (2 * δ)) := by
    have hb : 1 + 2 * δ ≤ Real.exp (2 * δ) := by
      have := Real.add_one_le_exp (2 * δ)
      linarith
    have hb0 : (0 : ℝ) ≤ 1 + 2 * δ := by nlinarith
    calc (1 + 2 * δ) ^ m ≤ (Real.exp (2 * δ)) ^ m := pow_le_pow_left₀ hb0 hb m
      _ = Real.exp ((m : ℝ) * (2 * δ)) := by
        rw [← Real.exp_nat_mul]
  have h3 : Real.exp ((m : ℝ) * (2 * δ)) ≤ Real.exp (Real.log 2) :=
    Real.exp_le_exp.mpr hδm'
  have h4 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  linarith [h1, h2, h3, h4]

lemma tor_bound {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * (2 : ℝ) ^ r * 4 * (r.factorial : ℝ) ≤
      Real.exp (8 * (r : ℝ) * Real.log (r : ℝ)) := by
  set T : ℝ := 2 * (r : ℝ) * Real.log (r : ℝ) with hT
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) < (r : ℝ) := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlogpos : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have hlog2 : Real.log 2 ≤ Real.log (r : ℝ) := Real.log_le_log (by norm_num) hrR
  have hTr : T = 2 * (r : ℝ) * Real.log (r : ℝ) := rfl
  have hTnonneg : 0 ≤ T := by rw [hT]; positivity
  have hlogr_le : Real.log (r : ℝ) ≤ T := by
    rw [hT]; nlinarith [hlogpos, hrR]
  have hfaclog : Real.log (r.factorial : ℝ) ≤ T := by
    have hfac : Real.log (r.factorial : ℝ) ≤ Real.log ((r : ℝ) ^ r) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.factorial_le_pow r
    rw [Real.log_pow] at hfac
    calc Real.log (r.factorial : ℝ) ≤ (r : ℝ) * Real.log (r : ℝ) := hfac
      _ ≤ T := by rw [hT]; nlinarith [hlogpos]
  have hpowlog : Real.log ((2 : ℝ) ^ r) ≤ T := by
    rw [Real.log_pow]
    calc (r : ℝ) * Real.log 2 ≤ (r : ℝ) * Real.log (r : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ T := by rw [hT]; nlinarith [hlogpos]
  have h4log : Real.log 4 ≤ T := by
    have h4r : (4 : ℝ) ≤ (r : ℝ) ^ r := by
      have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
      have h2 : (2 : ℝ) ^ r ≤ (r : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) hrR r
      norm_num at h1 ⊢
      linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4r
    rw [Real.log_pow] at h
    calc Real.log 4 ≤ (r : ℝ) * Real.log (r : ℝ) := h
      _ ≤ T := by rw [hT]; nlinarith [hlogpos]
  have h1 : (r : ℝ) ≤ Real.exp T :=
    (Real.log_le_iff_le_exp hrpos).mp hlogr_le
  have h2 : (2 : ℝ) ^ r ≤ Real.exp T :=
    (Real.log_le_iff_le_exp (by positivity)).mp hpowlog
  have h3 : (4 : ℝ) ≤ Real.exp T :=
    (Real.log_le_iff_le_exp (by norm_num)).mp h4log
  have h4 : (r.factorial : ℝ) ≤ Real.exp T :=
    (Real.log_le_iff_le_exp (by positivity)).mp hfaclog
  calc (r : ℝ) * (2 : ℝ) ^ r * 4 * (r.factorial : ℝ)
      ≤ Real.exp T * Real.exp T * Real.exp T * Real.exp T := by gcongr
    _ = Real.exp (8 * (r : ℝ) * Real.log (r : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hT]; ring

lemma per_prime_analytic_estimates
    {A B : ℤ} {p m : ℕ} [Fact p.Prime] {K ε : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε)
    (hL1 : 1 ≤ Real.log (2 * (p : ℝ)))
    (hRange : (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))))
    (hm2 : 2 ≤ m)
    (hFge : (1 / 2 : ℝ) * (M4Core.X_minus p m : ℝ) ≤
      ((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ))
    (hXsym : (16 * K ^ 2 / ε) * (Real.log (2 * (p : ℝ))) ^ 2 ≤
      (M4Core.X_minus p m : ℝ))
    (hXhr : (8 * K) * (Real.log (2 * (p : ℝ))) ^ 2 ≤
      (M4Core.X_minus p m : ℝ))
    (hExp : Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) /
      (M4Core.X_minus p m : ℝ) ≤ ε / 16) :
    ((m : ℝ) ^ 2 /
        ((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ) ≤ ε / 8) ∧
      ((m : ℝ) ≤
        ((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ) / 4) ∧
      ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ) /
        ((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ) ≤ ε / 8) := by
  set X : ℕ := M4Core.X_minus p m with hXdef
  set F : Finset (M4Core.shortWeierstrassMod p (A * (1 : ℤ) ^ 4) (B * (1 : ℤ) ^ 6)).Point :=
    M4Core.dilatedIntervalPoints A B p 1 X with hFdef
  set L : ℝ := Real.log (2 * (p : ℝ)) with hLdef
  set L2 : ℝ := Real.log (Real.log (2 * (p : ℝ))) with hL2def
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hX0 : (0 : ℝ) < (X : ℝ) := by
    have : (0 : ℝ) < (8 * K) * L ^ 2 := by positivity
    have h := lt_of_lt_of_le this hXhr
    simpa [X, L] using h
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * (X : ℝ) := mul_pos (by norm_num) hX0
    have h := lt_of_lt_of_le this hFge
    simpa [X, F] using h
  have hlog_le : L2 ≤ L := by
    have h : Real.log L ≤ L := Real.log_le_self (x := L) (le_of_lt hLpos)
    simpa [hL2def, hLdef] using h
  have hL2lognonneg : 0 ≤ L2 := by
    exact Real.log_nonneg hL1
  have hm_sq : ((m : ℝ)) ^ 2 ≤ K ^ 2 * L ^ 2 := by
    have hbase : 0 ≤ K * L2 := mul_nonneg hK.le hL2lognonneg
    have h1 : (m : ℝ) ^ 2 ≤ (K * L2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRange 2
    have h2 : (K * L2) ^ 2 ≤ K ^ 2 * L ^ 2 := by
      rw [mul_pow]
      have hL2sq : L2 ^ 2 ≤ L ^ 2 := by
        apply pow_le_pow_left₀ hL2lognonneg hlog_le
      nlinarith [sq_nonneg K, hL2sq]
    linarith
  constructor
  · have hdiv : ((m : ℝ) ^ 2 / (F.card : ℝ)) ≤ (m : ℝ) ^ 2 / ((1 / 2 : ℝ) * (X : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity)
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (X : ℝ)) hFge
    have hhalf : (m : ℝ) ^ 2 / ((1 / 2 : ℝ) * (X : ℝ)) = 2 * (m : ℝ) ^ 2 / (X : ℝ) := by
      field_simp [ne_of_gt hX0]
    have hXbig : (16 * K ^ 2 / ε) * L ^ 2 ≤ (X : ℝ) := by simpa [X, L] using hXsym
    have hK2pos : 0 < K ^ 2 := by positivity
    have hL2sqpos : 0 < L ^ 2 := by positivity
    have htarget : 2 * (m : ℝ) ^ 2 / (X : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hX0]
      have hmul : 2 * (m : ℝ) ^ 2 ≤ 2 * (K ^ 2 * L ^ 2) := by linarith
      have hconst : 2 * (K ^ 2 * L ^ 2) = (16 * K ^ 2 / ε) * L ^ 2 * (ε / 8) := by
        field_simp [ne_of_gt hε0]
        ring
      calc 2 * (m : ℝ) ^ 2 ≤ 2 * (K ^ 2 * L ^ 2) := hmul
        _ = (16 * K ^ 2 / ε) * L ^ 2 * (ε / 8) := hconst
        _ ≤ (ε / 8) * (X : ℝ) := by
            have hle := mul_le_mul_of_nonneg_right hXbig (by positivity : (0 : ℝ) ≤ ε / 8)
            have hcomm : (X : ℝ) * (ε / 8) = (ε / 8) * (X : ℝ) := by ring
            linarith
    calc (m : ℝ) ^ 2 / (F.card : ℝ) ≤ (m : ℝ) ^ 2 / ((1 / 2 : ℝ) * (X : ℝ)) := hdiv
      _ = 2 * (m : ℝ) ^ 2 / (X : ℝ) := hhalf
      _ ≤ ε / 8 := htarget
  constructor
  · have hXbig : (8 * K) * L ^ 2 ≤ (X : ℝ) := by simpa [X, L] using hXhr
    have hLsq_ge : L ≤ L ^ 2 := by nlinarith [hLpos]
    have hm_le : (m : ℝ) ≤ K * L := le_trans hRange (mul_le_mul_of_nonneg_left hlog_le hK.le)
    have hKL_le : K * L ≤ K * L ^ 2 := mul_le_mul_of_nonneg_left hLsq_ge hK.le
    have hXhalf : (1 / 2 : ℝ) * (X : ℝ) ≤ (F.card : ℝ) := by simpa [X, F] using hFge
    have hm_le_X8 : (m : ℝ) ≤ (X : ℝ) / 8 := by
      have : K * L ^ 2 ≤ (X : ℝ) / 8 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have hX8_le : (X : ℝ) / 8 ≤ (F.card : ℝ) / 4 := by
      have h := div_le_div_of_nonneg_right hXhalf (by norm_num : (0 : ℝ) ≤ 4)
      convert h using 1; ring
    linarith
  · have htor := tor_bound (by omega : 2 ≤ m)
    have hFhalf : (1 / 2 : ℝ) * (X : ℝ) ≤ (F.card : ℝ) := by simpa [X, F] using hFge
    have hExp' : Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (X : ℝ) ≤ ε / 16 := by
      simpa [X] using hExp
    have hratio : ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / (F.card : ℝ) ≤
        2 * (Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (X : ℝ)) := by
      have hnum_nonneg : 0 ≤ (m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ) := by positivity
      calc ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / (F.card : ℝ)
          ≤ ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nonneg
              (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (X : ℝ)) hFhalf
        _ = 2 * (((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / (X : ℝ)) := by
            field_simp [ne_of_gt hX0]
        _ ≤ 2 * (Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (X : ℝ)) := by
            have hstep : ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / (X : ℝ) ≤
                Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (X : ℝ) :=
              div_le_div_of_nonneg_right htor (by positivity : (0 : ℝ) ≤ (X : ℝ))
            exact mul_le_mul_of_nonneg_left hstep (by norm_num)
    nlinarith [hExp']

attribute [local instance] Classical.propDecidable

lemma tendsto_sqrt_markovDelta_zero_of_nonpaired
    (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧
      Tendsto (fun k => Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K v k))
        atTop (𝓝 0) := by
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    M4Energy.prop_dyadic_oddMult_of_nonpaired A B hΔ C_E hC_E hNonpaired
  refine ⟨C₀, C_E', hC₀, hCE, ?_⟩
  have hbase : Tendsto (fun k => Real.sqrt (M4Collisions.deltaTail C₀ C_E' K v k))
      atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (M4Collisions.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK v hv)
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K v k)) =ᶠ[atTop]
      (fun k => Real.sqrt (M4Collisions.deltaTail C₀ C_E' K v k)) := by
    filter_upwards [M4Collisions.eventually_avg_le_deltaTail hprop hK v] with k hk
    congr 1
    unfold M4Collisions.markovDelta
    exact max_eq_right hk
  exact Filter.Tendsto.congr' heq.symm hbase

lemma eventually_analytic_estimates {K ε : ℝ} (hK : 0 < K)
    (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 4) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) →
      1 ≤ Real.log (2 * (p : ℝ)) ∧
      (16 * K ^ 2 / ε) * (Real.log (2 * (p : ℝ))) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
      (8 * K) * (Real.log (2 * (p : ℝ))) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
      Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (M4Core.X_minus p m : ℝ) ≤ ε / 16 := by
  have hL1 : ∀ᶠ p : ℕ in atTop, 1 ≤ Real.log (2 * (p : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with p hp2
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h4 : (4 : ℝ) ≤ 2 * (p : ℝ) := by linarith
    have he4 : Real.exp 1 < 4 := by
      linarith [Real.exp_one_lt_three]
    have hexp : Real.exp 1 ≤ 2 * (p : ℝ) := le_trans he4.le h4
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    simpa using h
  have hXbig := M4Core.eventually_const_mul_log_rpow_le_X_minus K
    (max (16 * K ^ 2 / ε) (8 * K)) 2 hK (by positivity)
  have hExpBig := eventually_exp_mul_log_div_X_minus_le (K := K) (C := 8)
    (η := ε / 16) hK (by norm_num) (by positivity)
  filter_upwards [hL1, hXbig, hExpBig] with p h1 hX hE
  intro m hm hrange
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h := hX m hm hrange
    rw [Real.rpow_two] at h
    have hle : 16 * K ^ 2 / ε ≤ max (16 * K ^ 2 / ε) (8 * K) := le_max_left _ _
    have : (16 * K ^ 2 / ε) * (Real.log (2 * (p : ℝ))) ^ 2 ≤
        max (16 * K ^ 2 / ε) (8 * K) * (Real.log (2 * (p : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    exact le_trans this h
  · have h := hX m hm hrange
    rw [Real.rpow_two] at h
    have hle : 8 * K ≤ max (16 * K ^ 2 / ε) (8 * K) := le_max_right _ _
    have : (8 * K) * (Real.log (2 * (p : ℝ))) ^ 2 ≤
        max (16 * K ^ 2 / ε) (8 * K) * (Real.log (2 * (p : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    exact le_trans this h
  · exact hE m hm hrange


/-! ## Reading the size-mesh complement -/

lemma good_and_size_of_not_mem_sizeBadSet {A B : ℤ} {K C_size : ℝ} {p : ℕ}
    (h : p ∉ M4Size.sizeBadSet A B K 0 C_size) :
    M4Core.IsGoodPrime A B p ∧
      ∀ (_hp : Fact p.Prime) (m u : ℕ), 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ (0 : ℝ) →
        |((M4Core.dilatedIntervalPoints A B p u
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)| ≤
          C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) /
            (Real.log (p : ℝ)) ^ 2 := by
  rw [M4Size.mem_sizeBadSet] at h
  push Not at h
  obtain ⟨hgood, hbound⟩ := h
  refine ⟨hgood, ?_⟩
  intro hp m u hm2 hmK hu1 huL
  exact hbound hp m u hm2 hmK hu1 huL

lemma per_prime_card_bounds_of_size {A B : ℤ} {K C_size : ℝ} {p m : ℕ}
    (hpF : Fact p.Prime)
    (hgood : p ∉ M4Size.sizeBadSet A B K 0 C_size)
    (hm2 : 2 ≤ m)
    (hmK : (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)))
    (hX8 : 8 ≤ M4Core.X_minus p m)
    (hδ2 : C_size / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2) :
    ((1 / 2 : ℝ) * (M4Core.X_minus p m : ℝ) ≤
        ((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ)) ∧
      (((M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card : ℝ) ≤
        2 * (M4Core.X_minus p m : ℝ)) ∧
      (4 ≤ (M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_minus p m)).card) := by
  obtain ⟨-, hbound⟩ :=
    good_and_size_of_not_mem_sizeBadSet hgood
  have hsize := hbound hpF m 1 hm2 hmK (by norm_num)
    (by simp)
  have h := card_bounds_of_size (N := (M4Core.dilatedIntervalPoints A B p 1
      (M4Core.X_minus p m)).card) (X := M4Core.X_minus p m)
      (C := C_size) (L := Real.log (p : ℝ)) hX8 ?_ hδ2
  · exact h
  · simpa [M4Core.X_minus] using hsize

end EllipticCoverage.M4Capstone
