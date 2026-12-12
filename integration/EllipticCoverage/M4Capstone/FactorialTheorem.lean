-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Capstone.FactorialPartial
public import EllipticCoverage.M4Capstone.FactorialPerPrime
public import EllipticCoverage.M4Size.DyadicSizeMesh
public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity
public import EllipticCoverage.M3Final.DensityAndFactorialClose

@[expose] public section

open Filter Finset
open scoped Topology

namespace EllipticCoverage.M4Capstone

open EllipticCoverage.M4Collisions
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

lemma log_log_le_log_log_two_mul {p : ℕ} (hp3 : 3 ≤ p) :
    Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (2 * (p : ℝ))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hle : Real.log (p : ℝ) ≤ Real.log (2 * (p : ℝ)) := by
    apply Real.log_le_log hp0
    nlinarith
  exact Real.log_le_log hlogp hle

lemma tendsto_nat_log2_atTop : Tendsto (fun n : ℕ => Nat.log2 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ b, ?_⟩
  intro n hn
  rw [Nat.le_log2 (k := b) (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hn))]
  exact hn

lemma tendsto_log2_pred_atTop :
    Tendsto (fun p : ℕ => Nat.log2 (p - 1)) atTop atTop := by
  have htwo : Tendsto (fun p : ℕ => p - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, ?_⟩
    intro a ha
    omega
  exact tendsto_nat_log2_atTop.comp htwo

lemma factorial_ge_exp_inv (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) := by
  have hst := Stirling.le_factorial_stirling m
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * m) := by
    rw [Real.one_le_sqrt]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith [Real.pi_pos]
  have hnn : (0 : ℝ) ≤ ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hmul : ((m : ℝ) / Real.exp 1) ^ m
      ≤ Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m := by
    simpa using mul_le_mul_of_nonneg_right hsqrt hnn
  exact le_trans hmul hst

lemma X_minus_lt_self {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    M4Core.X_minus p m < p := by
  rw [M4Core.X_minus]
  rw [Nat.floor_lt (Real.rpow_nonneg (by positivity) _)]
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp : (1 : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one hm0]
    exact_mod_cast hm
  have h := Real.rpow_lt_rpow_of_exponent_lt hpR hexp
  rwa [Real.rpow_one] at h

lemma pow_log2_pred_le {p : ℕ} (hp : 2 ≤ p) :
    2 ^ Nat.log2 (p - 1) ≤ p - 1 :=
  Nat.log2_self_le (by omega)

lemma pred_lt_pow_succ_log2 {p : ℕ} :
    p - 1 < 2 ^ (Nat.log2 (p - 1) + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p - 1)
  rwa [← Nat.log2_eq_log_two] at h

lemma mem_dyadicBlock_of_log2 {p : ℕ} (hp : Fact p.Prime) (hp3 : 3 ≤ p) :
    p ∈ M3Final.dyadicBlock (2 ^ Nat.log2 (p - 1)) := by
  rw [M3Final.mem_dyadicBlock]
  refine ⟨by have := pow_log2_pred_le (p := p) (by omega); omega, ?_, hp.out, by omega⟩
  have hlt := pred_lt_pow_succ_log2 (p := p)
  have hle : p ≤ 2 * 2 ^ Nat.log2 (p - 1) := by
    have h2 : 2 ^ (Nat.log2 (p - 1) + 1) = 2 * 2 ^ Nat.log2 (p - 1) := by
      rw [pow_succ]
      ring
    omega
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h2dvd : 2 ∣ p := by
      rw [h]
      exact dvd_mul_right 2 _
    have hpeq : p = 2 := (Nat.Prime.dvd_iff_eq hp.out (by norm_num)).mp h2dvd
    omega

lemma two_pow_lt_of_mem_dyadicBlock {p k : ℕ} (hp : Fact p.Prime) (hp3 : 3 ≤ p)
    (hmem : p ∈ M3Final.dyadicBlock (2 ^ k)) : 2 ^ k < p := by
  have hle : 2 ^ k ≤ p := (M3Final.mem_dyadicBlock.mp hmem).1
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk] at h
      norm_num at h
      omega
    have h2dvd : 2 ∣ p := by
      rw [← h]
      exact dvd_pow_self 2 hk0
    have hpeq : p = 2 := (Nat.Prime.dvd_iff_eq hp.out (by norm_num)).mp h2dvd
    omega

lemma log_log_le_log_log_two_pow {p k : ℕ} (hp3 : 3 ≤ p) (hkp : p ≤ 2 * 2 ^ k) :
    Real.log (Real.log (p : ℝ)) ≤
      Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hle : Real.log (p : ℝ) ≤ Real.log (2 * ((2 ^ k : ℕ) : ℝ)) := by
    apply Real.log_le_log hp0
    have : (p : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hkp
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  exact Real.log_le_log hlogp hle

lemma weaken_sym {R m : ℕ} {ε : ℝ} (hRpos : (0 : ℝ) < R) :
    ((m : ℝ) ^ 2) / R ≤ ε / 8 →
      (((m - 1 : ℕ) : ℝ) ^ 2) / R ≤ ε / 8 := by
  intro h
  have hmr_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hsq : (((m - 1 : ℕ) : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmr_le 2
  exact le_trans (div_le_div_of_nonneg_right hsq (le_of_lt hRpos)) h

lemma weaken_r_le {R m : ℕ} :
    (m : ℝ) ≤ (R : ℝ) / 4 → ((m - 1 : ℕ) : ℝ) ≤ (R : ℝ) / 4 := by
  intro h
  have hmr_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  exact le_trans hmr_le h

lemma weaken_tor {R m : ℕ} {ε : ℝ} (hRpos : (0 : ℝ) < R) :
    ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) / R ≤ ε / 8 →
      (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * 4 *
        (((m - 1).factorial : ℕ) : ℝ)) / R ≤ ε / 8 := by
  intro h
  have h1 : m - 1 ≤ m := Nat.sub_le m 1
  have hnat : (m - 1) * 2 ^ (m - 1) * 4 * (m - 1).factorial ≤
      m * 2 ^ m * 4 * m.factorial :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 (pow_le_pow_right₀ (by norm_num) h1))
        (le_refl 4))
      (Nat.factorial_le h1)
  have hcast : (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * 4 *
      (((m - 1).factorial : ℕ) : ℝ)) ≤
      ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) := by
    exact_mod_cast hnat
  exact le_trans (div_le_div_of_nonneg_right hcast (le_of_lt hRpos)) h

example {p : ℕ} (hp : 2 ≤ p) (hdvd : (p : ℤ) ∣ 1) : False := by
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  omega


lemma oddMult_ratio_le_of_prev
    {A B : ℤ} {K C₀ C_E' : ℝ} {p m k : ℕ} [Fact p.Prime]
    {ε : ℝ}
    (hpG : p ∈ M4Collisions.dyadicGoodPrimes A B k)
    (hk2 : 2 ≤ k) (hm3 : 3 ≤ m)
    (hmA : m ∈ M4Collisions.admissiblePrevSet K k)
    (hnotBad : p ∉ M4Collisions.badPrevSet A B K
      (M4Collisions.markovDeltaPrev A B C₀ C_E' K) k)
    (hpLow : p ≤ 2 * 2 ^ k)
    (hδsmall : Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K k) ≤ ε / 16)
    (hXp2F : (((M4Collisions.xn p m : ℝ) /
      ((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ)) ^ (m - 1)) ≤ 2)
    (hF4 : 4 ≤ (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card)
    (hXp8 : 8 ≤ M4Collisions.xn p m) :
    ((M1CleanTransfer.oddMultZeroSumTuples
        (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m))
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Collisions.xn p m)) (m - 1)).card : ℝ) /
      (((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ) ^ (m - 1) *
        (((m - 1).factorial : ℕ) : ℝ)) ≤ ε / 8 := by
  classical
  set Xp : ℕ := M4Collisions.xn p m with hXpdef
  set F := M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
  set δ : ℝ := M4Collisions.markovDeltaPrev A B C₀ C_E' K k with hδdef
  have hle : ¬ Real.sqrt δ <
      (M4Collisions.cntPrev A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ)) := by
    intro hlt
    apply hnotBad
    rw [M4Collisions.badPrevSet, Finset.mem_filter]
    exact ⟨hpG, m, hmA, hlt⟩
  have hbound : (M4Collisions.cntPrev A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ)) ≤ Real.sqrt δ :=
    le_of_not_gt hle
  have hcnt : M4Collisions.cntPrev A B k p m Xp =
      M4Collisions.cntPrevOf A B k p m Xp hpG :=
    M4Collisions.cntPrev_of_mem hpG
  have hcntOf : M4Collisions.cntPrevOf A B k p m Xp hpG =
      (M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Core.X_plus (2 ^ k) m)) (m - 1)).card := by
    unfold M4Collisions.cntPrevOf
    rfl
  have hpblock : p ∈ M3Final.dyadicBlock (2 ^ k) :=
    (Finset.mem_filter.mp hpG).1
  have hpk_le : 2 ^ k ≤ p := (M3Final.mem_dyadicBlock.mp hpblock).1
  have hXX : Xp ≤ M4Core.X_plus (2 ^ k) m :=
    X_minus_le_X_plus hpLow (by omega)
  have hXp : M4Core.X_plus (2 ^ k) m < p :=
    lt_of_lt_of_le (M4Collisions.X_plus_lt_two_pow k m hk2 (by omega)) hpk_le
  have hcongr := oddMultZeroSumTuples_congr
    (F := F) (x := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
      (X := M4Core.X_plus (2 ^ k) m))
    (y := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp))
    (fun P hP => pointX_congr (A := A) (B := B) (p := p) (u := 1)
      (X := Xp) (X' := M4Core.X_plus (2 ^ k) m) hXX hXp P hP) (m - 1)
  have hcntEq : (M4Collisions.cntPrev A B k p m Xp : ℝ) =
      ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp))
        (m - 1)).card : ℝ) := by
    rw [hcnt, hcntOf, hcongr]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by
    have : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF4
    linarith
  have hXp8' : 8 ≤ Xp := by simpa [hXpdef] using hXp8
  have hXp0 : (0 : ℝ) < (Xp : ℝ) := by
    have : 0 < Xp := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hfacpos : (0 : ℝ) < (((m - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  have hkey : ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp))
        (m - 1)).card : ℝ) /
      ((F.card : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ)) =
      ((M4Collisions.cntPrev A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ))) *
      ((Xp : ℝ) / (F.card : ℝ)) ^ (m - 1) := by
    rw [← hcntEq]
    field_simp [ne_of_gt hFpos, (pow_pos hXp0 (m - 1)).ne', ne_of_gt hfacpos]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hFpos)]
  rw [hkey]
  have hnf : 0 ≤ (M4Collisions.cntPrev A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ)) := by positivity
  calc ((M4Collisions.cntPrev A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ (m - 1) * (((m - 1).factorial : ℕ) : ℝ))) *
        ((Xp : ℝ) / (F.card : ℝ)) ^ (m - 1)
      ≤ Real.sqrt δ * 2 := by
        apply mul_le_mul hbound hXp2F
        · positivity
        · positivity
    _ ≤ ε / 8 := by
        have := hδsmall
        linarith


theorem theorem_factorial_of_nonpaired (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((EllipticCoverage.M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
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
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    M4Energy.prop_dyadic_oddMult_of_nonpaired A B hΔ C_E hC_E hNonpaired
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
      (tendsto_blockBadCount_EPrev_ratio hΔ hprop hC₀ hCE hK)
  have hdS : M3DensityAssembly.HasPrimeDensityOne S := by
    dsimp [S]
    exact M3DensityAssembly.hasPrimeDensityOne_inter
      (M3DensityAssembly.hasPrimeDensityOne_inter hdSize hdTail) hdPrev
  refine ⟨S, hdS, ?_⟩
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
  have hAvgTail := M4Collisions.eventually_avg_le_deltaTail hprop hK (vBlock v)
  have hDeltaTail := M4Collisions.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK
    (vBlock v) (vBlock_tendsto hv)
  have hMaxTailK : ∀ᶠ k : ℕ in atTop,
      M4Collisions.markovDelta A B C₀ C_E' K (vBlock v) k ≤ (ε / 16) ^ 2 := by
    filter_upwards [hAvgTail,
      hDeltaTail.eventually (Iic_mem_nhds (show 0 < (ε / 16) ^ 2 by positivity))]
      with k h1 h2
    unfold M4Collisions.markovDelta
    exact max_le (le_trans h1 h2) h2
  have hSqrtTailK : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16 := by
    filter_upwards [hMaxTailK] with k hk
    calc Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v) k)
        ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hk
      _ = ε / 16 := Real.sqrt_sq (by positivity)
  have hSqrtTail : ∀ᶠ p : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v)
        (Nat.log2 (p - 1))) ≤ ε / 16 :=
    tendsto_log2_pred_atTop.eventually hSqrtTailK
  have hAvgPrev := M4Collisions.eventually_avgPrev_le_deltaTailPrev hprop hK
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
      Real.sqrt (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v)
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
  have hTailNotBad : ∀ k : ℕ, p ∉ M4Collisions.badTailSet A B K (vBlock v)
      (M4Collisions.markovDelta A B C₀ C_E' K (vBlock v)) k := by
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
    have hmA : m ∈ M4Collisions.admissibleTailSet (vBlock v) K (Nat.log2 (p - 1)) := by
      -- membership in the admissible tail set
      rw [M4Collisions.admissibleTailSet, M4Collisions.tailSetP, Finset.mem_filter]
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
          calc vBlock v (Nat.log2 (p - 1)) * (64 : ℝ) ^ m *
                Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ))
              = (vBlock v (Nat.log2 (p - 1)) * (64 : ℝ) ^ m) *
                  Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by ring
            _ ≤ (v p * (64 : ℝ) ^ m) * Real.log (2 * (p : ℝ)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right hvle (by positivity)
                · exact hlog_le
                · exact le_of_lt hlog2p
                · exact mul_nonneg hvp_nonneg (by positivity)
            _ = v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) := by ring
            _ ≤ (m.factorial : ℝ) := hfact
        · have hvb_nonpos : vBlock v (Nat.log2 (p - 1)) ≤ 0 := le_of_not_gt hvb
          have hlogpos : 0 < Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (1 : ℕ) < 2 * 2 ^ Nat.log2 (p - 1) := by
              have h2k : 0 < 2 ^ Nat.log2 (p - 1) := by positivity
              nlinarith
            exact_mod_cast this
          have hnonpos : vBlock v (Nat.log2 (p - 1)) * (64 : ℝ) ^ m *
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

theorem corollary_factorial_critical_c_gt_one_of_nonpaired (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((EllipticCoverage.M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (c : ℝ) (hc : 1 < c) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        1 - η ≤ M4Core.uniqueWordFraction F m ∧
        1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m := by
  classical
  let L : ℕ → ℝ := fun p => Real.log (Real.log (p : ℝ))
  let v : ℕ → ℝ := fun p => Real.log (Real.log (Real.log (p : ℝ)))
  have hc0 : 0 < c := by linarith
  have hL : Tendsto L atTop atTop := by
    dsimp [L]
    exact Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto v atTop atTop := by
    dsimp [v]
    exact Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨S, hS, hmain⟩ :=
    theorem_factorial_of_nonpaired A B hΔ C_E hC_E hNonpaired (c + 1)
      (by linarith) v hv
  let δ : ℝ := (c - 1) / (8 * c)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ8 : δ < 1 / 8 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ1 : 0 < 1 - δ := by nlinarith [hδ8]
  have harm : 1 + 3 * δ ≤ c * (1 - δ) ^ 2 - δ * (1 - δ) := by
    dsimp [δ] at *
    field_simp
    nlinarith [sq_nonneg (c - 1), hc]
  have hv_o_L : v =o[atTop] L := by
    simpa [L, v, Function.comp_def] using
      Real.isLittleO_log_id_atTop.comp_tendsto hL
  have hlogv_o_v : (fun p => Real.log (v p)) =o[atTop] v :=
    Real.isLittleO_log_id_atTop.comp_tendsto hv
  have hLM : Tendsto (fun p => L p / v p) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hBbound : ∀ᶠ p : ℕ in atTop, B * v p ≤ L p ∧ 0 < v p := by
      by_cases hB : B ≤ 0
      · filter_upwards [hv.eventually_gt_atTop 0, hL.eventually_ge_atTop 0]
          with p hvpos hLnonneg
        constructor
        · nlinarith
        · exact hvpos
      · have hBpos : 0 < B := lt_of_not_ge hB
        have hsmall : ∀ᶠ p : ℕ in atTop, ‖v p‖ ≤ (1 / (2 * B)) * ‖L p‖ :=
          hv_o_L.def (by positivity)
        filter_upwards [hsmall, hv.eventually_gt_atTop 0, hL.eventually_ge_atTop 0]
          with p hsmall hvpos hLnonneg
        have hLabs : ‖L p‖ = L p := by
          rw [Real.norm_eq_abs, abs_of_nonneg hLnonneg]
        have hvabs : ‖v p‖ = v p := by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hvpos)]
        rw [hLabs, hvabs] at hsmall
        constructor
        · have hcoef : B * ((1 / (2 * B)) * L p) = L p / 2 := by
            field_simp [ne_of_gt hBpos]
          nlinarith
        · exact hvpos
    obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp hBbound
    refine ⟨P, fun p hp => ?_⟩
    have hbound := (hP p hp).1
    have hvpos := (hP p hp).2
    exact (le_div_iff₀ hvpos).mpr hbound
  have hx_tend : Tendsto (fun p => c * L p / v p) atTop atTop := by
    have h := Filter.Tendsto.const_mul_atTop hc0 hLM
    simpa [mul_div_assoc] using h
  have hfac_event : ∀ᶠ p : ℕ in atTop,
      let m := Nat.floor (c * L p / v p)
      2 ≤ m ∧ (m : ℝ) ≤ (c + 1) * L p ∧
      v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) := by
    have hLpos : ∀ᶠ p : ℕ in atTop, 0 < L p := hL.eventually_gt_atTop 0
    have hLdelta : ∀ᶠ p : ℕ in atTop, 1 / δ ≤ L p :=
      hL.eventually_ge_atTop (1 / δ)
    have hMpos : ∀ᶠ p : ℕ in atTop, 0 < v p := hv.eventually_gt_atTop 0
    have hM4 : ∀ᶠ p : ℕ in atTop, 4 ≤ v p := hv.eventually_ge_atTop 4
    have hM64 : ∀ᶠ p : ℕ in atTop, c * Real.log 64 / δ ≤ v p :=
      hv.eventually_ge_atTop (c * Real.log 64 / δ)
    have hMcdelta : ∀ᶠ p : ℕ in atTop, c / δ ≤ v p :=
      hv.eventually_ge_atTop (c / δ)
    have hlogv_small : ∀ᶠ p : ℕ in atTop, Real.log (v p) ≤ (δ / 2) * v p := by
      have h := hlogv_o_v.def (by positivity : (0 : ℝ) < δ / 2)
      filter_upwards [h, hv.eventually_gt_atTop 0] with p hp hvpos
      have hvabs : ‖v p‖ = v p := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hvpos)]
      rw [hvabs] at hp
      have hle : Real.log (v p) ≤ ‖Real.log (v p)‖ := by
        simpa only [Real.norm_eq_abs] using le_abs_self (Real.log (v p))
      linarith
    have hx4 : ∀ᶠ p : ℕ in atTop, 4 ≤ c * L p / v p :=
      hx_tend.eventually_ge_atTop 4
    have hxlarge : ∀ᶠ p : ℕ in atTop, 2 / δ ≤ c * L p / v p :=
      hx_tend.eventually_ge_atTop (2 / δ)
    have hp2 : ∀ᶠ p : ℕ in atTop, 2 ≤ p := eventually_ge_atTop 2
    filter_upwards [hLpos, hLdelta, hMpos, hM4, hM64, hMcdelta, hlogv_small,
      hx4, hxlarge, hp2] with p hLpos hLdelta hMpos hM4 hM64 hMcdelta
        hlogv_small hx4 hxlarge hp2
    let m : ℕ := Nat.floor (c * L p / v p)
    have hxpos : 0 < c * L p / v p := by positivity
    have hm_upper : (m : ℝ) ≤ c * L p / v p := Nat.floor_le hxpos.le
    have hxsub : c * L p / v p - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : 1 ≤ (δ / 2) * (c * L p / v p) := by
      calc (1 : ℝ) = (δ / 2) * (2 / δ) := by
            field_simp [ne_of_gt hδpos]
        _ ≤ (δ / 2) * (c * L p / v p) :=
            mul_le_mul_of_nonneg_left hxlarge (by positivity)
    have hxsub_ge : (1 - δ / 2) * (c * L p / v p) ≤ c * L p / v p - 1 := by
      nlinarith
    have hm_lower' : (1 - δ / 2) * (c * L p / v p) ≤ (m : ℝ) :=
      le_of_lt (lt_of_le_of_lt hxsub_ge hxsub)
    have hm_lower : (1 - δ) * (c * L p / v p) ≤ (m : ℝ) := by
      nlinarith [hm_lower', hδpos, hxpos]
    have hm2R : (2 : ℝ) ≤ (m : ℝ) := by
      have h2x : (2 : ℝ) ≤ (1 - δ) * (c * L p / v p) := by
        nlinarith [hx4, hδ8, hδpos]
      linarith
    have hm2 : 2 ≤ m := by exact_mod_cast hm2R
    have hm3R : (3 : ℝ) ≤ (m : ℝ) := by
      have h3x : (3 : ℝ) ≤ (1 - δ) * (c * L p / v p) := by
        nlinarith [hx4, hδ8]
      linarith
    have hm3 : 3 ≤ m := by exact_mod_cast hm3R
    have hMge1 : 1 ≤ v p := by linarith [hMpos]
    have hx_le_cL : c * L p / v p ≤ c * L p := by
      rw [div_le_iff₀ hMpos]
      simpa using mul_le_mul_of_nonneg_left hMge1 (mul_nonneg hc0.le hLpos.le)
    have hRange : (m : ℝ) ≤ (c + 1) * L p := by
      have hLnn : 0 ≤ L p := le_of_lt hLpos
      nlinarith [hm_upper, hx_le_cL, hLnn]
    have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmRne : (m : ℝ) ≠ 0 := ne_of_gt hmRpos
    have hlog1d : -2 * δ ≤ Real.log (1 - δ) := by
      have hpos : 0 < 1 / (1 - δ) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have hinv : Real.log (1 / (1 - δ)) = - Real.log (1 - δ) := by
        rw [one_div, Real.log_inv]
      have hbound : 1 / (1 - δ) - 1 ≤ 2 * δ := by
        field_simp [show (1 : ℝ) - δ ≠ 0 by linarith]
        nlinarith [hδ8, hδpos]
      linarith
    have hclog : 0 ≤ Real.log c := Real.log_nonneg hc.le
    have hlogm1 : Real.log ((1 - δ) * (c * L p / v p)) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm_lower
    have hlogexpr : Real.log ((1 - δ) * (c * L p / v p)) =
        Real.log (1 - δ) + Real.log c + v p - Real.log (v p) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      simp [L, v]
      ring
    have hlogm : (1 - δ) * v p ≤ Real.log (m : ℝ) := by
      have hthis := hlogm1
      rw [hlogexpr] at hthis
      nlinarith [hthis, hlog1d, hclog, hlogv_small, hM4, hδpos]
    have hlog2p_pos : 0 < Real.log (2 * (p : ℝ)) := by
      apply Real.log_pos
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      nlinarith
    have hlogp_pos : 0 < Real.log (p : ℝ) := by
      apply Real.log_pos
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      exact this
    have hlog2p_le : Real.log (2 * (p : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
      have hmul : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < p))]
      have h2p : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
      linarith
    have hloglog2p : Real.log (Real.log (2 * (p : ℝ))) ≤ (1 + δ) * L p := by
      have hmono := Real.log_le_log hlog2p_pos hlog2p_le
      have hsplit : Real.log (2 * Real.log (p : ℝ)) = Real.log 2 + L p := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hlogp_pos)]
      rw [hsplit] at hmono
      have hlog2le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdeltaL : 1 ≤ δ * L p := by
        calc (1 : ℝ) = δ * (1 / δ) := by
              field_simp [ne_of_gt hδpos]
          _ ≤ δ * L p := mul_le_mul_of_nonneg_left hLdelta hδpos.le
      nlinarith
    have hv_ne : v p ≠ 0 := ne_of_gt hMpos
    have hpow_ne : (64 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hlog2p_ne : Real.log (2 * (p : ℝ)) ≠ 0 := ne_of_gt hlog2p_pos
    have hlogA : Real.log (v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ))) =
        Real.log (v p) + (m : ℝ) * Real.log 64 +
          Real.log (Real.log (2 * (p : ℝ))) := by
      rw [Real.log_mul (mul_ne_zero hv_ne hpow_ne) hlog2p_ne]
      rw [Real.log_mul hv_ne hpow_ne, Real.log_pow]
    have hmlog64 : (m : ℝ) * Real.log 64 ≤ δ * L p := by
      have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
      have hxlog : c * L p / v p * Real.log 64 ≤ δ * L p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
        have hcoef : δ * L p * (c * Real.log 64 / δ) = c * L p * Real.log 64 := by
          field_simp [ne_of_gt hδpos]
        calc c * L p * Real.log 64 = δ * L p * (c * Real.log 64 / δ) := hcoef.symm
          _ ≤ δ * L p * v p := by
              apply mul_le_mul_of_nonneg_left hM64
              positivity
      exact le_trans (mul_le_mul_of_nonneg_right hm_upper hlog64) hxlog
    have hv_le_L : v p ≤ L p := by
      have h := Real.log_le_sub_one_of_pos hLpos
      linarith
    have hlogvL : Real.log (v p) ≤ (δ / 2) * L p := by
      nlinarith [hlogv_small, hv_le_L, hδpos]
    have hlogA_bound : Real.log (v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ))) ≤
        (1 + 3 * δ) * L p := by
      rw [hlogA]
      nlinarith [hlogvL, hmlog64, hloglog2p]
    have hx_le_deltaL : c * L p / v p ≤ δ * L p := by
      rw [div_le_iff₀ hMpos]
      have hcoef : δ * L p * (c / δ) = c * L p := by
        field_simp [ne_of_gt hδpos]
      calc c * L p = δ * L p * (c / δ) := hcoef.symm
        _ ≤ δ * L p * v p := by
            apply mul_le_mul_of_nonneg_left hMcdelta
            positivity
    have hprod : ((1 - δ) * v p - 1) * ((1 - δ) * (c * L p / v p)) ≤
        (Real.log (m : ℝ) - 1) * (m : ℝ) := by
      have hb : (1 - δ) * v p - 1 ≤ Real.log (m : ℝ) - 1 := by
        linarith [hlogm]
      have ha : 0 ≤ (1 - δ) * (c * L p / v p) := by positivity
      have hbnonneg : 0 ≤ Real.log (m : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have hmono3 : Real.log 3 ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by norm_num) h3
        have hlog3' : (1 : ℝ) ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        linarith
      simpa [mul_comm] using mul_le_mul hb hm_lower ha hbnonneg
    have hprod_expand : ((1 - δ) * v p - 1) * ((1 - δ) * (c * L p / v p)) =
        (1 - δ) ^ 2 * (c * L p) - (1 - δ) * (c * L p / v p) := by
      field_simp [ne_of_gt hMpos]
    have hprod_lower : ((1 - δ) ^ 2 * c - δ * (1 - δ)) * L p ≤
        ((1 - δ) * v p - 1) * ((1 - δ) * (c * L p / v p)) := by
      rw [hprod_expand]
      nlinarith [hx_le_deltaL, hδpos, hLpos, hδ8]
    have hcoef_lower : (1 + 3 * δ) * L p ≤
        ((1 - δ) ^ 2 * c - δ * (1 - δ)) * L p := by
      have hLnn : 0 ≤ L p := le_of_lt hLpos
      nlinarith [harm, hLnn]
    have hRHS : (1 + 3 * δ) * L p ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) :=
      le_trans hcoef_lower (le_trans hprod_lower (by simpa [mul_comm] using hprod))
    have hBpos : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
    have hlogB : Real.log (((m : ℝ) / Real.exp 1) ^ m) =
        (m : ℝ) * (Real.log (m : ℝ) - 1) := by
      rw [Real.log_pow, Real.log_div hmRne (Real.exp_ne_zero 1), Real.log_exp]
    have hlogineq : Real.log (v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ))) ≤
        Real.log (((m : ℝ) / Real.exp 1) ^ m) := by
      rw [hlogB]
      exact le_trans hlogA_bound hRHS
    have hApos : 0 < v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) := by positivity
    have hfac : v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) := by
      have hle := (Real.log_le_log_iff hApos hBpos).mp hlogineq
      exact le_trans hle (factorial_ge_exp_inv m (by omega))
    exact ⟨hm2, hRange, hfac⟩
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp hfac_event
  refine ⟨S, hS, ?_⟩
  intro η hη
  obtain ⟨P₀, hP₀⟩ := hmain η hη
  refine ⟨max P₀ P₁, ?_⟩
  intro p hpS hpP hpFact
  have hpP0 : P₀ ≤ p := le_trans (le_max_left _ _) hpP
  have hpP1 : P₁ ≤ p := le_trans (le_max_right _ _) hpP
  have hmainp := hP₀ p hpS hpP0 hpFact
  refine ⟨hmainp.1, ?_⟩
  have hp1 := hP₁ p hpP1
  exact hmainp.2.1 (Nat.floor (c * L p / v p)) hp1.1 hp1.2.1 hp1.2.2

end EllipticCoverage.M4Capstone
