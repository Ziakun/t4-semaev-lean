-- SPDX-License-Identifier: Apache-2.0
module

public import T4.BaseFourMean
public import EllipticCoverage.M4Collisions.FactorialBadFraction

@[expose] public section

/-! ## FourBadFraction -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from sulmone/ai-research, elliptic-interval-sums, commit
-- a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9.  The immutable source snapshot is unchanged.
-- The new contribution here is the base-4 filtered tail and its integration.


namespace EllipticCoverage.M4Collisions4

open Filter Real Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Collisions

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

noncomputable def rhs2P (P m : ℕ) : ℝ :=
  (m : ℝ) * (4 : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ (2 * m) *
    Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)

noncomputable def rhs2 (k m : ℕ) : ℝ := rhs2P (2 ^ k) m

lemma rhs2_nonneg (k m : ℕ)
    (hX : 1 ≤ (M4Core.X_plus (2 ^ k) m : ℝ)) : 0 ≤ rhs2 k m := by
  unfold rhs2 rhs2P
  apply div_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · positivity
    · apply Real.log_nonneg
      nlinarith [hX]
  · positivity

def PropBound (A B : ℤ) (C₀ C_E' : ℝ) (P₀ : ℕ) : Prop :=
  ∀ (P r X : ℕ), P₀ ≤ P → 2 ≤ r → 1 ≤ X → X < P →
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
    0 < GoodP.card ∧
    (1 / (GoodP.card : ℝ)) *
      ∑ p ∈ GoodP.attach,
        (letI : Fact p.1.Prime :=
           ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
         ((M1CleanTransfer.oddMultZeroSumTuples
            (M4Core.dilatedIntervalPoints A B p.1 1 X)
            (M4Energy.pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
      C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
          Real.log (2 * (X : ℝ)) / (P : ℝ))

/-- Convert the abstract averaged bound into the `cnt`/`X_plus` language used by
the Markov step.  The hypothesis `hprop` is the (zeta-reduced) conclusion of
`prop_dyadic_oddMult_of_nonpaired`. -/
lemma prop_bound_cnt {A B : ℤ} {C₀ C_E' : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀)
    (k m : ℕ) (hP : P₀ ≤ 2 ^ k) (hm : 2 ≤ m)
    (hX1 : 1 ≤ M4Core.X_plus (2 ^ k) m) (hXP : M4Core.X_plus (2 ^ k) m < 2 ^ k) :
    (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)
      ≤ C₀ * (rhs1 C_E' k m + rhs2 k m) := by
  classical
  obtain ⟨-, hb⟩ := hprop (2 ^ k) m (M4Core.X_plus (2 ^ k) m) hP hm hX1 hXP
  simpa [dyadicGoodPrimes, cnt, cntOf, rhs1, rhs2, rhs1P, rhs2P] using hb

-- Source declaration: tailSetP
noncomputable def tailSetP (w K : ℝ) (P : ℕ) : Finset ℕ :=
  (Finset.Icc 2
      (Nat.floor (K * Real.log (Real.log (2 * (P : ℝ)))))).filter
    (fun m =>
      w * (4 : ℝ) ^ m * Real.log (2 * (P : ℝ)) ≤ (m.factorial : ℝ))


-- Source declaration: admissibleTailSet
noncomputable def admissibleTailSet (v : ℕ → ℝ) (K : ℝ) (k : ℕ) : Finset ℕ :=
  tailSetP (v k) K (2 ^ k)


-- Source declaration: deltaTail
noncomputable def deltaTail (C₀ C_E' : ℝ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
      C₀ * (rhs1 C_E' k m + rhs2 k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))
    + 1 / (k + 1)


-- Source declaration: badTailSet
noncomputable def badTailSet (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (δ : ℕ → ℝ)
    (k : ℕ) : Finset ℕ := by
  classical
  exact (dyadicGoodPrimes A B k).filter
    (fun p => ∃ m ∈ admissibleTailSet v K k,
      Real.sqrt (δ k) <
        (cnt A B k p m (xn p m) : ℝ) /
          ((xn p m : ℝ) ^ m * (m.factorial : ℝ)))


-- Source declaration: card_admissibleTailSet_le
lemma card_admissibleTailSet_le (v : ℕ → ℝ) (K : ℝ) (k : ℕ) :
    ((admissibleTailSet v K k).card : ℝ) ≤
      max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) := by
  unfold admissibleTailSet tailSetP
  calc (((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).filter
        (fun m => v k * (4 : ℝ) ^ m * Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤
          (m.factorial : ℝ))).card : ℝ)
      ≤ ((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ ≤ max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        card_Icc_floor_le _


-- Source declaration: eventually_term1_sum_le
lemma eventually_term1_sum_le (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs1 C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [h2k.eventually (eventually_term1_uniform C₀ C_E' K hC₀ hCE hK),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ))),
    h2k.eventually (eventually_log_succ_le_exp_s K hK)] with k hunif hT1 hlog
  have hLLpos : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
  have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by positivity
  have hpoint : ∀ m ∈ admissibleTailSet v K k,
      C₀ * rhs1 C_E' k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.exp (-(sTail K k) / 192) := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hIcc).2
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    have := hunif m hm2 hmK
    simpa [rhs1, T, sTail] using this
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((admissibleTailSet v K k).card : ℝ) ≤
      K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1) := by
    have hc := card_admissibleTailSet_le v K k
    rw [max_eq_right hKLnn] at hc
    nlinarith [hK, hc]
  have hcnonneg : 0 ≤ 16 * C₀ * Real.exp (-(sTail K k) / 192) := by positivity
  have step1 : ((admissibleTailSet v K k).card : ℝ) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) ≤
      (K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) :=
    mul_le_mul_of_nonneg_right hcard hcnonneg
  have hlog' : Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1 ≤
      Real.exp (sTail K k / 384) := by simpa [sTail] using hlog
  have hKE : K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1) ≤
      K * Real.exp (sTail K k / 384) :=
    mul_le_mul_of_nonneg_left hlog' hK.le
  have step2 : (K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) ≤
      (K * Real.exp (sTail K k / 384)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) :=
    mul_le_mul_of_nonneg_right hKE hcnonneg
  have hcomb : (K * Real.exp (sTail K k / 384)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) =
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by
    have hexpcomb : Real.exp (sTail K k / 384) * Real.exp (-(sTail K k) / 192) =
        Real.exp (-(sTail K k) / 384) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (K * Real.exp (sTail K k / 384)) *
          (16 * C₀ * Real.exp (-(sTail K k) / 192))
        = 16 * C₀ * K *
            (Real.exp (sTail K k / 384) * Real.exp (-(sTail K k) / 192)) := by ring
      _ = 16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by rw [hexpcomb]
  exact hsum.trans (step1.trans (step2.trans hcomb.le))


-- Source declaration: eventually_term2_uniform
lemma eventually_term2_uniform (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      C₀ * rhs2P P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.log (2 * (P : ℝ)) *
          IntervalSums.BaseFourTail.weight m := by
  simpa only [rhs2P, M4Core.X_minus, M4Core.X_plus,
    IntervalSums.FourMean.rhs2P,
    IntervalSums.SharpFactorialAsymptotics.X_minus,
    IntervalSums.SharpFactorialAsymptotics.X_plus] using
    IntervalSums.FourMean.eventually_term2_uniform C₀ K hC₀ hK

-- Source declaration: eventually_term2_sum_le
lemma eventually_term2_sum_le (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        32 * C₀ / v k := by
  simpa only [admissibleTailSet, tailSetP, rhs2, rhs2P,
    M4Core.X_minus, M4Core.X_plus,
    IntervalSums.FourMean.admissibleTailSet,
    IntervalSums.FourMean.tailSetP,
    IntervalSums.FourMean.rhs2,
    IntervalSums.FourMean.rhs2P,
    IntervalSums.SharpFactorialAsymptotics.X_minus,
    IntervalSums.SharpFactorialAsymptotics.X_plus] using
    IntervalSums.FourMean.eventually_term2_sum_le C₀ K hC₀ hK v hv

-- Source declaration: eventually_deltaTail_bound
lemma eventually_deltaTail_bound (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      deltaTail C₀ C_E' K v k ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 32 * C₀ / v k + 1 / (k + 1) := by
  filter_upwards [eventually_term1_sum_le C₀ C_E' K hC₀ hCE hK v,
    eventually_term2_sum_le C₀ K hC₀ hK v hv] with k h1 h2
  unfold deltaTail
  have hsplit : (∑ m ∈ admissibleTailSet v K k,
        C₀ * (rhs1 C_E' k m + rhs2 k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) =
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs1 C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) +
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_add, add_div]
  rw [hsplit]
  linarith


-- Source declaration: tendsto_deltaTail_zero
theorem tendsto_deltaTail_zero (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    Tendsto (deltaTail C₀ C_E' K v) atTop (𝓝 0) := by
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(sTail K k) / 384)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun P : ℕ => Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 384))) atTop (𝓝 0) :=
      M4Core.tendsto_exp_neg_s_zero_const K hK 384 (by norm_num)
    have hcomp := Filter.Tendsto.comp hbase h2k
    simpa [sTail, Function.comp_def, neg_div] using hcomp
  have hinv : Tendsto (fun k : ℕ => 32 * C₀ / v k) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hv).const_mul (32 * C₀)
    simpa [div_eq_mul_inv, mul_comm] using this
  have hk1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : Tendsto (fun k : ℕ =>
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 32 * C₀ / v k + 1 / (k + 1))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun k : ℕ => 16 * C₀ * K * Real.exp (-(sTail K k) / 384))
        atTop (𝓝 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (16 * C₀ * K)
    simpa [add_assoc] using (hA.add hinv).add hk1
  refine squeeze_zero' ?_ ?_ hbound
  · let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
    have hT : Tendsto T atTop atTop := by
      apply Real.tendsto_log_atTop.comp
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    filter_upwards [h2k.eventually (M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK),
      h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ)))] with k hq hT1
    have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
      positivity
    unfold deltaTail
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m hm
      have hIcc : m ∈ Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
        (Finset.mem_filter.mp hm).1
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
      have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        (Finset.mem_Icc.mp hIcc).2
      have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
        have hfl : (m : ℝ) ≤
            (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
          exact_mod_cast hmfloor
        have hle := Nat.floor_le hKLnn
        linarith
      have hxm : (1 : ℝ) ≤ (M4Core.X_minus (2 ^ k) m : ℝ) := by
        have := hq m hm2 hmK
        have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith [this, hm2']
      have hxp1 : (1 : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) := by
        have hle : (M4Core.X_minus (2 ^ k) m : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) := by
          exact_mod_cast X_minus_le_X_plus (2 ^ k) m
        linarith
      apply div_nonneg
      · exact mul_nonneg hC₀ (add_nonneg (rhs1_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2_nonneg k m hxp1))
      · positivity
    · positivity
  · filter_upwards [eventually_deltaTail_bound C₀ C_E' K hC₀ hCE hK v hv] with k hk
    exact hk


-- Source declaration: deltaTail_pos
lemma deltaTail_pos (C₀ C_E' K : ℝ) (v : ℕ → ℝ) (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E')
    (k : ℕ) : 0 < deltaTail C₀ C_E' K v k := by
  unfold deltaTail
  have hsum : 0 ≤ ∑ m ∈ admissibleTailSet v K k,
      C₀ * (rhs1 C_E' k m + rhs2 k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
    apply Finset.sum_nonneg
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 1 ≤ m := le_trans (by norm_num) (Finset.mem_Icc.mp hIcc).1
    apply div_nonneg
    · exact mul_nonneg (le_of_lt hC₀)
        (add_nonneg (rhs1_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2_nonneg k m (X_plus_mem_pos (P := 2 ^ k) (Nat.one_le_two_pow))))
    · exact mul_nonneg (pow_nonneg (by positivity) _) (by positivity)
  have hpos : 0 < (1 : ℝ) / (k + 1) := by positivity
  linarith


-- Source declaration: eventually_avg_le_deltaTail
lemma eventually_avg_le_deltaTail {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀) (hK : 0 < K) (v : ℕ → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ deltaTail C₀ C_E' K v k := by
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [eventually_ge_atTop (max 2 P₀),
    h2k.eventually (M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK)]
    with k hk hq
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 P₀) hk
  have hP0 : P₀ ≤ 2 ^ k :=
    le_trans (le_trans (le_max_right 2 P₀) hk) (Nat.lt_two_pow_self (n := k)).le
  have hXplus1 : ∀ m, (1 : ℕ) ≤ M4Core.X_plus (2 ^ k) m := fun m => by
    exact_mod_cast X_plus_mem_pos (P := 2 ^ k) Nat.one_le_two_pow
  have hxmpos_of : ∀ m ∈ admissibleTailSet v K k,
      (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ) := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hIcc).2
    have hfloorpos : 0 < Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      lt_of_lt_of_le (by norm_num) (le_trans hm2 hmfloor)
    have ha1 : (1 : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) :=
      Nat.floor_pos.mp hfloorpos
    have hKLnn : (0 : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) :=
      le_trans zero_le_one ha1
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    exact X_minus_pos_of_large (2 ^ k) m hm2 (hq m hm2 hmK)
  have hB : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro m hm
    exact term_div_le_plus (A := A) (B := B) (k := k) (p := p.1) (m := m)
      p.2 (hxmpos_of m hm)
  have hC : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ ∑ m ∈ admissibleTailSet v K k,
          C₀ * (rhs1 C_E' k m + rhs2 k m) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hDpos : (0 : ℝ) <
        (M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ) :=
      mul_pos (pow_pos (hxmpos_of m hm) m) (by exact_mod_cast Nat.factorial_pos m)
    have hPb := prop_bound_cnt (A := A) (B := B) (C₀ := C₀) (C_E' := C_E') (P₀ := P₀)
      hprop k m hP0 hm2 (hXplus1 m) (X_plus_lt_two_pow k m hk2 hm2)
    have hfac : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) =
        ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [← Finset.sum_div, mul_div_assoc]
    calc (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
        = ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
            ∑ p ∈ (dyadicGoodPrimes A B k).attach,
              (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := hfac
      _ ≤ (C₀ * (rhs1 C_E' k m + rhs2 k m)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hPb (le_of_lt hDpos)
  have hD : (∑ m ∈ admissibleTailSet v K k,
        C₀ * (rhs1 C_E' k m + rhs2 k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ deltaTail C₀ C_E' K v k := by
    unfold deltaTail
    have h1 : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    linarith
  exact le_trans hB (le_trans hC hD)


-- Source declaration: markovN
noncomputable def markovN (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k p : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
    (cnt A B k p m (xn p m) : ℝ) /
      ((xn p m : ℝ) ^ m * (m.factorial : ℝ))


-- Source declaration: markovAvg
noncomputable def markovAvg (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
    ∑ p ∈ (dyadicGoodPrimes A B k).attach, markovN A B K v k p.1


-- Source declaration: markovDelta
noncomputable def markovDelta (A B : ℤ) (C₀ C_E' K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (markovAvg A B K v k) (deltaTail C₀ C_E' K v k)



lemma propBound_weaken {A B : ℤ} {C₀ C_E' : ℝ} {P₀ : ℕ}
    (hC₀ : 0 ≤ C₀) (hprop : PropBound A B C₀ C_E' P₀) :
    M4Collisions.PropBound A B C₀ C_E' P₀ := by
  intro P r X hP hr hX hXP
  obtain ⟨h1,h2⟩ := hprop P r X hP hr hX hXP
  refine ⟨h1,h2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC₀
  apply add_le_add_right
  have hlog : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by
    have : 1 ≤ (X : ℝ) := by exact_mod_cast hX
    linarith)
  gcongr
  norm_num

end EllipticCoverage.M4Collisions4
end
