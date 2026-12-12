-- SPDX-License-Identifier: Apache-2.0
module

public import T4.WeightedCollisionCounts

@[expose] public section

/-! ## WeightedIncidence -/
section
-- SPDX-License-Identifier: Apache-2.0
-- The prime counting and normalization steps are adapted from
-- sulmone/ai-research, a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9,
-- EllipticCoverage/M4Energy/ConcreteDyadicEnergy.lean.
-- The new weighted sum over primes uses the full factorization, not its support.

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.style.haveILetI false

namespace T4.Weighted

open EllipticCoverage EllipticCoverage.M4Energy Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The sum formula holds for the zero convention as well. -/
theorem weighted_log_le (N : ℤ) (s : Finset ℕ) :
    (∑ p ∈ s, (N.natAbs.factorization p : ℝ) * Real.log p) ≤ Real.log |(N : ℝ)| := by
  have hn : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hn, Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset N.natAbs.factorization
    (show N.natAbs.factorization.support ⊆ s ∪ N.natAbs.factorization.support
      from Finset.subset_union_right) _ (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left ?_
  intro p hp hps
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hps)
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))

/-- On a dyadic block, p-adic valuations can be summed without any loss
depending on the number of coordinates. -/
theorem weighted_block_le (N : ℤ) (s : Finset ℕ) {P : ℕ}
    (hP : 2 ≤ P) (hs : ∀ p ∈ s, P ≤ p) :
    (∑ p ∈ s, (N.natAbs.factorization p : ℝ)) ≤ Real.log |(N : ℝ)| / Real.log P := by
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  rw [le_div_iff₀ hlogP, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (weighted_log_le N s)
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast hs p hp)) (by positivity)

private lemma log_abs_three_mul_le (Δ0 : ℤ) (hΔ0 : Δ0 ≠ 0) (u P : ℕ)
    (hu : 0 < u) (huP : u < P) (hP : 400000 ≤ P)
    (hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16) :
    Real.log |(((3 * Δ0 * (u : ℤ) : ℤ) : ℝ))| ≤ (P : ℝ) / 8 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have huRpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hΔabs : (0 : ℝ) < |(Δ0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ0)
  have hcast : (((3 * Δ0 * (u : ℤ) : ℤ) : ℝ)) = 3 * (Δ0 : ℝ) * (u : ℝ) := by
    push_cast; ring
  rw [hcast, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)),
    Real.log_mul (by positivity) (ne_of_gt huRpos),
    Real.log_mul (by norm_num) (ne_of_gt hΔabs)]
  have hlogu : Real.log (u : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log huRpos (by exact_mod_cast (le_of_lt huP))
  have hlogP : Real.log (P : ℝ) ≤ (P : ℝ) / 16 := by
    have hlog := Real.log_natCast_le_rpow_div P (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have hsq : (P : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (P : ℝ) := by
      rw [Real.rpow_div_two_eq_sqrt _ (le_of_lt hPpos)]; norm_num
    rw [hsq] at hlog
    have hlog2 : Real.log (P : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
      rw [div_eq_mul_inv] at hlog
      nlinarith [hlog]
    have hsqrt_le : 2 * Real.sqrt (P : ℝ) ≤ (P : ℝ) / 16 := by
      have hP1024 : (1024 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1024 ≤ P)
      have hsqr : Real.sqrt (P : ℝ) ^ 2 = (P : ℝ) := Real.sq_sqrt (le_of_lt hPpos)
      nlinarith [Real.sqrt_nonneg (P : ℝ), hsqr, hP1024]
    exact le_trans hlog2 hsqrt_le
  have hconst' : Real.log 3 + Real.log |(Δ0 : ℝ)| ≤ (P : ℝ) / 16 := by
    simpa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hΔabs)] using hconst
  linarith

private noncomputable def goodP (A B : ℤ) (P u : ℕ) : Finset ℕ := by
  classical
  exact (M3Final.dyadicBlock P).filter
    (fun (p : ℕ) => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))

private lemma mem_goodP {A B : ℤ} {P u p : ℕ} :
    p ∈ goodP A B P u ↔
      p ∈ M3Final.dyadicBlock P ∧ M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ) := by
  classical
  rw [goodP, Finset.mem_filter]

private lemma goodP_card_lower (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P u : ℕ) (hP : 400000 ≤ P) (hu : 0 < u) (huP : u < P)
    (hconst : Real.log (3 * |(((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ))|) ≤ (P : ℝ) / 16) :
    (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P u).card := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let N : ℤ := 3 * Δ0 * (u : ℤ)
  let block := M3Final.dyadicBlock P
  let GoodP := goodP A B P u
  let bad := block.filter (fun p => ¬ (M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hNne : N ≠ 0 := by
    have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hu
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΔ) huZ
  have hP2 : 2 ≤ P := by omega
  have hbadsub : bad ⊆ (Finset.Ico P (2 * P)).filter
      (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpblock, hpbad⟩ := hp
    rw [M3Final.mem_dyadicBlock] at hpblock
    obtain ⟨hPle, hp2P, hpprime, hpne2⟩ := hpblock
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hPle, hp2P⟩, hpprime, ?_⟩
    by_cases hpu : (p : ℤ) ∣ (u : ℤ)
    · exact dvd_mul_of_dvd_right hpu _
    · have hnotgood : ¬ M4Core.IsGoodPrime A B p := by
        intro hg
        exact hpbad ⟨hg, hpu⟩
      by_cases h3 : 3 < p
      · have hdiv : (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) := by
          by_contra h
          exact hnotgood ⟨hpprime, h3, h⟩
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨3 * (u : ℤ) * k, ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = (p : ℤ) * (3 * (u : ℤ) * k)
        rw [hk]; ring
      · have hp3 : p = 3 := by
          have hpge2 : 2 ≤ p := hpprime.two_le
          omega
        subst hp3
        refine ⟨(4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ), ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = 3 * ((4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ))
        ring
  have hbadcard : (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤
        (((Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbadsub
      _ ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) :=
          M3Char0Dyadic.primes_dividing_nonzero_int_card_le N hNne P hP2
  have hlogN : Real.log |(N : ℝ)| ≤ (P : ℝ) / 8 := by
    simpa [N, Δ0] using log_abs_three_mul_le Δ0 (by simpa [Δ0] using hΔ) u P hu huP hP
      (by simpa [Δ0] using hconst)
  have hlogPpos : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hbad_le : (bad.card : ℝ) ≤ (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := hbadcard
      _ ≤ ((P : ℝ) / 8) / Real.log (P : ℝ) :=
          div_le_div_of_nonneg_right hlogN (le_of_lt hlogPpos)
      _ = (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have hsum : GoodP.card + bad.card = block.card := by
    simpa [GoodP, bad, goodP] using
      (Finset.card_filter_add_card_filter_not (s := block)
        (p := fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hcastsum : (GoodP.card : ℝ) + (bad.card : ℝ) = (block.card : ℝ) := by
    exact_mod_cast hsum
  have hdyad : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (block.card : ℝ) := by
    simpa [block] using M3Final.dyadicBlock_card_lower P hP
  have hquarter : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) =
      (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) +
        (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
    linarith
  simpa [GoodP] using this

private lemma weight_sum_le {A B : ℤ} {P m X : ℕ} (H0 C_S : ℝ)
    (hC_Spos : 0 < C_S)
    (hm : 2 ≤ m) (hX : 1 ≤ X) (hP2 : 2 ≤ P)
    (ha : |(A : ℝ)| ≤ H0 * (X : ℝ) ^ 2)
    (hb : |(B : ℝ)| ≤ H0 * (X : ℝ) ^ 3)
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X)) :
    (∑ p ∈ goodP A B P 1, (weight A B p X m : ℝ)) ≤
      ((allAbscissaTuples X (2 * m)).card : ℝ) *
        (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
  classical
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hs : ∀ p ∈ goodP A B P 1, P ≤ p := fun _ hp =>
    (M3Final.mem_dyadicBlock.mp (mem_goodP.mp hp).1).1
  simp only [weight, Nat.cast_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro x hx
  refine le_trans (weighted_block_le (snValue A B x) _ hP2 hs)
    (div_le_div_of_nonneg_right ?_ hlogP.le)
  by_cases hn : snValue A B x = 0
  · have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
    rw [hn, Int.cast_zero, abs_zero, Real.log_zero]
    positivity
  · have hxabs : ∀ i, |(x i : ℝ)| ≤ (X : ℝ) := by
      intro i
      rw [allAbscissaTuples, Fintype.mem_piFinset] at hx
      have hxi := Finset.mem_Icc.mp (hx i)
      have hxi1 : (0 : ℝ) ≤ (x i : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) hxi.1)
      rw [abs_of_nonneg hxi1]
      exact_mod_cast hxi.2
    exact hC_S m (X : ℝ) A B x hm (by exact_mod_cast hX) ha hb hxabs hn

private lemma avg_odd_le {A B : ℤ} {P r X : ℕ} (hV2 : V2 A B) (H0 C_S C_E C_E' : ℝ)
    (hC_Spos : 0 < C_S) (_hC_E : 1 ≤ C_E) (_hCE' : 1 ≤ C_E')
    (hr : 2 ≤ r) (hX : 1 ≤ X) (hP : 400000 ≤ P)
    (hH0 : 1 ≤ H0) (hA0 : |(A : ℝ)| ≤ H0) (hB0 : |(B : ℝ)| ≤ H0)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r))
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X))
    (hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P 1).card) :
    let GoodP := goodP A B P 1
    (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
      (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let GoodP := goodP A B P 1
  let Cnt : ℝ := (oddCharZeroTuples A B X (2 * r)).card
  have hP2 : 2 ≤ P := by omega
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hGoodposNat : 0 < GoodP.card := by
    have hpos : (0 : ℝ) < (GoodP.card : ℝ) := by
      have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by positivity
      exact lt_of_lt_of_le hbase (by simpa [GoodP] using hgoodcardR)
    exact_mod_cast hpos
  have hGoodposR : 0 < (GoodP.card : ℝ) := by exact_mod_cast hGoodposNat
  have hcardAll : ((allAbscissaTuples X (2 * r)).card : ℝ) ≤ (X : ℝ) ^ (2 * r) := by
    have hnat : (allAbscissaTuples X (2 * r)).card ≤ X ^ (2 * r) := by
      rw [allAbscissaTuples, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
        rw [Int.card_Icc]
        omega
      rw [Finset.prod_const, hc, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hlog2Xnonneg : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hIncAttach : (∑ p ∈ GoodP.attach, (weight A B p.1 X r : ℝ)) =
      ∑ p ∈ GoodP, (weight A B p X r : ℝ) := by
    simpa using Finset.sum_attach (s := GoodP)
      (f := fun p => (weight A B p X r : ℝ))
  have hterm : ∀ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (4 : ℝ) ^ r * Cnt + 2 * (weight A B p.1 X r : ℝ) := by
    intro p _
    letI : Fact p.1.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
    have h := odd_le_charZero_add_weight (A := A) (B := B) (p := p.1)
      (X := X) (r := r) hV2 (mem_goodP.mp p.2).2.1 hr hΔ
    dsimp only [Cnt]
    exact_mod_cast h
  have hsumE : (∑ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))) ≤
      (GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
        2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ)) := by
    calc (∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)))
        ≤ ∑ p ∈ GoodP.attach, ((4 : ℝ) ^ r * Cnt + 2 * (weight A B p.1 X r : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
            2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_attach,
            ← Finset.mul_sum, hIncAttach]
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have ha : |(A : ℝ)| ≤ H0 * (X : ℝ) ^ 2 :=
    hA0.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hXR))
  have hb : |(B : ℝ)| ≤ H0 * (X : ℝ) ^ 3 :=
    hB0.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hXR))
  have hInc : (∑ p ∈ GoodP, (weight A B p X r : ℝ)) ≤
      ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
    simpa [GoodP] using weight_sum_le (A := A) (B := B) (P := P) (m := r)
      (X := X) H0 C_S hC_Spos hr hX hP2 ha hb hC_S
  have hIncAvg : (∑ p ∈ GoodP, (weight A B p X r : ℝ)) /
        (GoodP.card : ℝ) ≤
      8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    have hlogG : (P : ℝ) / 8 ≤ Real.log (P : ℝ) * (GoodP.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgoodcardR (le_of_lt hlogP)
      field_simp at hmul ⊢
      nlinarith
    have hrecip : 1 / (Real.log (P : ℝ) * (GoodP.card : ℝ)) ≤ 8 / (P : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ p ∈ GoodP, (weight A B p X r : ℝ)) / (GoodP.card : ℝ)
        ≤ (((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ))) /
              (GoodP.card : ℝ) := by
          exact div_le_div_of_nonneg_right hInc (le_of_lt hGoodposR)
      _ = ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (1 / (Real.log (P : ℝ) * (GoodP.card : ℝ))) := by
          field_simp
      _ ≤ ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (8 / (P : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hrecip
          positivity
      _ = 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          ring
  calc (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
      ≤ (1 / (GoodP.card : ℝ)) *
          ((GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
            2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (4 : ℝ) ^ r * Cnt + 2 *
            ((∑ p ∈ GoodP, (weight A B p X r : ℝ)) / (GoodP.card : ℝ)) := by
        field_simp [ne_of_gt hGoodposR]
    _ ≤ (4 : ℝ) ^ r *
          (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) +
          2 *
            (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
              (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (by simpa [Cnt] using hNonpaired r X hr hX) (by positivity)
        · exact mul_le_mul_of_nonneg_left hIncAvg (by positivity)
    _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        apply add_le_add
        · calc (4 : ℝ) ^ r *
              (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
              = ((4 : ℝ) ^ r * C_E ^ (2 * r)) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by ring
            _ ≤ C_E' ^ (2 * r) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
                apply mul_le_mul_of_nonneg_right hCEpow
                exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
            _ = (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r) := by ring
        · have hnon : 0 ≤ 8 * (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            positivity
          have h : 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) ≤
              8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hcardAll hnon
          calc 2 * (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)))
              ≤ 2 * (8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
                exact mul_le_mul_of_nonneg_left h (by positivity)
            _ = (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
                Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring

/-- Concrete dyadic bound with base four, conditional on the geometric
estimate for true ordered lifts and the characteristic-zero count. -/
theorem prop_dyadic_oddMult_of_nonpaired (A B : ℤ) (hV2 : V2 A B)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧ ∃ P₀ : ℕ,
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
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
          C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let H0 : ℝ := max 1 (max |(A : ℝ)| |(B : ℝ)|)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  obtain ⟨C_S, hC_Spos, hC_S⟩ := M4Semaev.log_abs_Sn_eval_le H0 hH0
  let C₀ : ℝ := max 1 (16 * C_S)
  let C_E' : ℝ := max 1 (2 * C_E)
  let P₀ : ℕ := max 400000 (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1)
  have hNonpaired' : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
    intro r X hr hX
    simpa [oddCharZeroTuples] using hNonpaired r X hr hX
  refine ⟨C₀, C_E', ?_, ?_, P₀, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · exact le_max_left _ _
  · intro P r X hP0 hr hX hXP
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
    have hP : 400000 ≤ P := le_trans (le_max_left _ _) hP0
    have hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16 := by
      have hceil : 16 * Real.log (3 * |(Δ0 : ℝ)|) ≤
          (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) :=
        Nat.le_ceil _
      have hP0R : (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1 ≤ P := by
          exact le_trans (le_max_right _ _) hP0
        exact_mod_cast hle
      nlinarith
    have hgoodcard := goodP_card_lower A B hΔ P 1 hP (by norm_num) (by omega : 1 < P)
      (by simpa [Δ0] using hconst)
    have hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
      simpa [GoodP, goodP] using hgoodcard
    have hgoodpos : 0 < GoodP.card := by
      have hposR : (0 : ℝ) < (GoodP.card : ℝ) := by
        have hlogP : 0 < Real.log (P : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < P))
        have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) :=
          div_pos (by positivity) hlogP
        exact lt_of_lt_of_le hbase hgoodcardR
      exact_mod_cast hposR
    have hA0 : |(A : ℝ)| ≤ H0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hB0 : |(B : ℝ)| ≤ H0 := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r) := by
      have hCEle : 2 * C_E ≤ C_E' := le_max_right _ _
      have hpow : (2 * C_E) ^ (2 * r) ≤ C_E' ^ (2 * r) :=
        pow_le_pow_left₀ (by nlinarith [hC_E]) hCEle _
      have h2 : (2 * C_E) ^ (2 * r) = (4 : ℝ) ^ r * C_E ^ (2 * r) := by
        rw [mul_pow]
        have h2r : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
          rw [pow_mul]
          norm_num
        rw [h2r]
      rw [h2] at hpow
      exact hpow
    have hAvg := avg_odd_le (A := A) (B := B) (P := P) (r := r) (X := X)
      hV2 H0 C_S C_E C_E' hC_Spos hC_E (le_max_left _ _) hr hX hP hH0 hA0 hB0
      (by simpa [Δ0] using hΔ) hNonpaired' hCEpow hC_S hgoodcardR
    refine ⟨hgoodpos, ?_⟩
    have hAvg' : (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples
              (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
      simpa [GoodP, goodP] using hAvg
    have hC₀ : 16 * C_S ≤ C₀ := le_max_right _ _
    have hC₀1 : 1 ≤ C₀ := le_max_left _ _
    have hT : 0 ≤ (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
        Real.log (2 * (X : ℝ)) / (P : ℝ) := by
      have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)) hlog2X
      · positivity
    have hfirst_nonneg : 0 ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
        (2 * r : ℝ) ^ (2 * r) := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (by positivity)
    calc (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             ((M1CleanTransfer.oddMultZeroSumTuples
                (M4Core.dilatedIntervalPoints A B p.1 1 X)
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
        ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := hAvg'
      _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            C₀ * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_right hC₀ hT
      _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)) +
            C₀ * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_left
          calc (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)
              = 1 * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by ring
            _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by
                exact mul_le_mul_of_nonneg_right hC₀1 hfirst_nonneg
      _ = C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring

end T4.Weighted
end
