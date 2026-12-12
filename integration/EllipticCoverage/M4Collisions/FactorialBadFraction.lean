-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
public import EllipticCoverage.M4Collisions.ConcreteDyadicCollisions
public import EllipticCoverage.M4Core.Asymptotics
public import EllipticCoverage.M3DensityAssembly.FactorialAndExtraTheorems

@[expose] public section

/-!
# Discharging `hNonpaired` for the dyadic factorial tail

This file proves that the averaged odd-multiplicity collision bound of
`prop_dyadic_oddMult_of_nonpaired` drives the fraction of bad primes in the
dyadic block to zero, both for the factorial tail (`m`) and for the previous
order (`m - 1`).

The bad primes are characterised by an existential over admissible orders
`m` (a slow-growth `m ≤ K log log (2·2^k)` together with a factorial lower
bound `v k · 64^m · log(2·2^k) ≤ m!`).  A single Markov step on the *sum*
over all admissible `m` then bounds the bad fraction by `√(δ k)`.
-/

namespace EllipticCoverage.M4Collisions

open Filter Real
open scoped BigOperators Topology

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000

/-! ## The point abscissa endpoints and normalised collision counts -/

/-- The natural-number upper endpoint `⌊p ^ (1/m)⌋` used for the abscissa
range at a single prime `p`. -/
noncomputable def xn (p m : ℕ) : ℕ :=
  Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))

/-- The odd-multiplicity collision count for the interval `1 ≤ x ≤ X` at a
prime `p` and order `m`, using the canonical prime proof extracted from
membership of `p` in the `k`-th dyadic good-prime set (and `0` off that set).
This single definition is used both for the actual endpoint `X = ⌊p^(1/m)⌋` and
for the sandwich endpoint `X = X_plus (2^k) m`, so the two are comparable. -/
noncomputable def cntOf (A B : ℤ) (k p m X : ℕ)
    (h : p ∈ dyadicGoodPrimes A B k) : ℕ := by
  classical
  exact
    (letI : Fact p.Prime :=
       ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp h).1).2.2.1⟩
     (M1CleanTransfer.oddMultZeroSumTuples
       (M4Core.dilatedIntervalPoints A B p 1 X)
       (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
         (X := M4Core.X_plus (2 ^ k) m)) m).card)

/-- Total version of `cntOf`, equal to `0` off the dyadic good-prime set. -/
noncomputable def cnt (A B : ℤ) (k p m X : ℕ) : ℕ := by
  classical
  exact if h : p ∈ dyadicGoodPrimes A B k then cntOf A B k p m X h else 0

/-! ## Admissible orders and the averaged threshold -/

/-- The admissible orders at a generic scale `P`, with factorial threshold
weight `w`. -/
noncomputable def tailSetP (w K : ℝ) (P : ℕ) : Finset ℕ :=
  (Finset.Icc 2
      (Nat.floor (K * Real.log (Real.log (2 * (P : ℝ)))))).filter
    (fun m =>
      w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ)) ≤ (m.factorial : ℝ))

/-- The admissible orders for the factorial-tail regime at scale `k`. -/
noncomputable def admissibleTailSet (v : ℕ → ℝ) (K : ℝ) (k : ℕ) : Finset ℕ :=
  tailSetP (v k) K (2 ^ k)

/-- The first (char-zero) summand of the averaged bound, at the upper endpoint
`X_plus P m`, before dividing by `X_minus^m · m!`. -/
noncomputable def rhs1P (C_E' : ℝ) (P m : ℕ) : ℝ :=
  (M4Core.X_plus P m : ℝ) ^ ((m : ℝ) - 1 / 48) *
    C_E' ^ (2 * m) * (2 * m : ℝ) ^ (2 * m)

/-- The second (mod-`p` Semaev) summand of the averaged bound. -/
noncomputable def rhs2P (P m : ℕ) : ℝ :=
  (m : ℝ) * (16 : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ (2 * m) *
    Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)

noncomputable def rhs1 (C_E' : ℝ) (k m : ℕ) : ℝ := rhs1P C_E' (2 ^ k) m

noncomputable def rhs2 (k m : ℕ) : ℝ := rhs2P (2 ^ k) m

/-- The decay rate `s k = log(2·2^k) / (4K log log(2·2^k))`. -/
noncomputable def sTail (K : ℝ) (k : ℕ) : ℝ :=
  Real.log (2 * ((2 ^ k : ℕ) : ℝ)) /
    (4 * K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))

/-- The explicit Markov threshold `δ_k`, including a `1/(k+1)` slack so that it
is strictly positive at every scale. -/
noncomputable def deltaTail (C₀ C_E' : ℝ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
      C₀ * (rhs1 C_E' k m + rhs2 k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))
    + 1 / (k + 1)

/-- The set of bad primes in the dyadic block at scale `k`: those for which some
admissible order has normalised collision count (at the actual endpoint
`⌊p^(1/m)⌋`) exceeding `√(δ_k)`. -/
noncomputable def badTailSet (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (δ : ℕ → ℝ)
    (k : ℕ) : Finset ℕ := by
  classical
  exact (dyadicGoodPrimes A B k).filter
    (fun p => ∃ m ∈ admissibleTailSet v K k,
      Real.sqrt (δ k) <
        (cnt A B k p m (xn p m) : ℝ) /
          ((xn p m : ℝ) ^ m * (m.factorial : ℝ)))

/-! ## Monotonicity of the collision tuples in the interval -/

lemma oddMultZeroSumTuples_mono {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {α : Type*} [DecidableEq α] {F₁ F₂ : Finset G}
    (hsub : F₁ ⊆ F₂) (xCoord : G → α) (r : ℕ) :
    M1CleanTransfer.oddMultZeroSumTuples F₁ xCoord r ⊆
      M1CleanTransfer.oddMultZeroSumTuples F₂ xCoord r := by
  intro p hp
  simp only [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp ⊢
  exact ⟨fun i => hsub (hp.1 i), fun i => hsub (hp.2.1 i), hp.2.2.1, hp.2.2.2⟩

lemma cnt_of_mem {A B : ℤ} {k p m X : ℕ} (h : p ∈ dyadicGoodPrimes A B k) :
    cnt A B k p m X = cntOf A B k p m X h := by
  unfold cnt
  rw [dite_eq_left h]

lemma cnt_mono {A B : ℤ} {k p m : ℕ} {X X' : ℕ} (hXX : X ≤ X') :
    cnt A B k p m X ≤ cnt A B k p m X' := by
  classical
  by_cases h : p ∈ dyadicGoodPrimes A B k
  · rw [cnt_of_mem h, cnt_of_mem h]
    unfold cntOf
    letI : Fact p.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp h).1).2.2.1⟩
    refine Finset.card_le_card ?_
    have hsub : M4Core.dilatedIntervalPoints A B p 1 X ⊆
        M4Core.dilatedIntervalPoints A B p 1 X' := by
      intro y hy
      unfold M4Core.dilatedIntervalPoints at hy ⊢
      exact M4Core.intervalPoints_mono p (A * ((1 : ℕ) : ℤ) ^ 4)
        (B * ((1 : ℕ) : ℤ) ^ 6) hXX hy
    exact oddMultZeroSumTuples_mono hsub
      (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
        (X := M4Core.X_plus (2 ^ k) m)) m
  · rw [show cnt A B k p m X = 0 from by unfold cnt; rw [dite_eq_right h],
      show cnt A B k p m X' = 0 from by unfold cnt; rw [dite_eq_right h]]

lemma cnt_nonneg (A B : ℤ) (k p m X : ℕ) : (0 : ℝ) ≤ (cnt A B k p m X : ℝ) := by
  exact Nat.cast_nonneg _

/-! ## Pointwise Markov step for real-valued counts -/

/-- If the average of a non-negative real function over a finite index set is at
most `δ`, then a `√δ`-fraction of the indices have value exceeding `√δ`. -/
theorem real_badFraction_le_sqrt_delta {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (δ : ℝ) (hf : ∀ i, 0 ≤ f i) (hδ : 0 < δ)
    (havg : (1 / (s.card : ℝ)) * ∑ i ∈ s.attach, f i ≤ δ) :
    ((s.filter (fun i => Real.sqrt δ < f i)).card : ℝ) /
        (s.card : ℝ) ≤ Real.sqrt δ := by
  classical
  set bad : Finset ι := s.filter (fun i => Real.sqrt δ < f i) with hbad
  have hsqrtpos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  by_cases hcard : s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.1 hcard
    simp [hs, hbad]
  · have hcardpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hcancel : (1 / (s.card : ℝ)) * (s.card : ℝ) = 1 := by
      field_simp [ne_of_gt hcardpos]
    have hprod : ((1 / (s.card : ℝ)) * ∑ i ∈ s.attach, f i) *
        (s.card : ℝ) = ∑ i ∈ s.attach, f i := by
      rw [mul_assoc,
        mul_comm (∑ i ∈ s.attach, f i) (s.card : ℝ),
        ← mul_assoc, hcancel, one_mul]
    have hsum_le : ∑ i ∈ s.attach, f i ≤ δ * (s.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right havg (le_of_lt hcardpos)
      rwa [hprod] at h
    have hbad_sum : (bad.card : ℝ) ≤
        (1 / Real.sqrt δ) * ∑ i ∈ s.attach, f i := by
      have hpt : ∀ i ∈ bad, (1 : ℝ) ≤ f i / Real.sqrt δ := by
        intro i hi
        have hi' : Real.sqrt δ < f i := (Finset.mem_filter.1 hi).2
        rw [le_div_iff₀ hsqrtpos]
        simpa using hi'.le
      calc (bad.card : ℝ) = ∑ i ∈ bad, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ bad, f i / Real.sqrt δ := Finset.sum_le_sum hpt
        _ = (1 / Real.sqrt δ) * ∑ i ∈ bad, f i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ (1 / Real.sqrt δ) * ∑ i ∈ s, f i := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun i _ _ => hf i)) (by positivity)
        _ = (1 / Real.sqrt δ) * ∑ i ∈ s.attach, f i := by
            congr 1
            exact (Finset.sum_attach s f).symm
    have hbad_bound : (bad.card : ℝ) ≤ Real.sqrt δ * (s.card : ℝ) := by
      calc (bad.card : ℝ) ≤
          (1 / Real.sqrt δ) * ∑ i ∈ s.attach, f i := hbad_sum
        _ ≤ (1 / Real.sqrt δ) * (δ * (s.card : ℝ)) := by gcongr
        _ = Real.sqrt δ * (s.card : ℝ) := by
            rw [show (1 / Real.sqrt δ) * (δ * (s.card : ℝ)) =
                (δ / Real.sqrt δ) * (s.card : ℝ) by ring,
              Real.div_sqrt]
    rw [div_le_iff₀ hcardpos]
    exact hbad_bound

/-- **Sequence form** for real-valued counts. -/
theorem tendsto_real_bad_fraction_of_markov
    (GoodP : ℕ → Finset ℕ) (N : ℕ → ℕ → ℝ) (δ : ℕ → ℝ)
    (hN : ∀ k p, 0 ≤ N k p) (hδpos : ∀ k, 0 < δ k)
    (havg : ∀ k, (1 / ((GoodP k).card : ℝ)) *
        ∑ p ∈ (GoodP k).attach, N k p ≤ δ k)
    (hδ0 : Tendsto (fun k => Real.sqrt (δ k)) atTop (𝓝 0)) :
    Tendsto (fun k => (((GoodP k).filter
          (fun p => Real.sqrt (δ k) < N k p)).card : ℝ) /
        ((GoodP k).card : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hδ0
  · positivity
  · exact real_badFraction_le_sqrt_delta (GoodP k) (N k) (δ k) (hN k) (hδpos k) (havg k)

/-! ## Elementary endpoint comparisons -/

lemma X_minus_le_X_plus (P m : ℕ) : M4Core.X_minus P m ≤ M4Core.X_plus P m := by
  unfold M4Core.X_minus M4Core.X_plus
  apply Nat.floor_mono
  have hcast : (P : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by
    have : P ≤ 2 * P := Nat.le_mul_of_pos_left P (by norm_num)
    exact_mod_cast this
  exact Real.rpow_le_rpow (by positivity) hcast (by positivity)

/-! ## Asymptotic helpers for the summed bound -/

/-- `exp (D · log log(2P)) ≤ exp (s / 192)` where `s = log(2P)/(4K log log(2P))`. -/
lemma eventually_exp_const_mul_log_log_le_exp_s (K D : ℝ) (hK : 0 < K) (hD : 0 ≤ D) :
    ∀ᶠ P : ℕ in atTop,
      Real.exp (D * Real.log (Real.log (2 * (P : ℝ)))) ≤
        Real.exp (Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 192) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hsq : (fun P : ℕ => (Real.log (T P)) ^ 2) =o[atTop] T := by
    simpa [T, Function.comp_def] using
      (isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hT
  by_cases hD0 : D = 0
  · subst D
    filter_upwards [hT.eventually (eventually_gt_atTop (1 : ℝ))] with P hT1
    have hLpos : 0 < Real.log (T P) := Real.log_pos hT1
    have hTpos : 0 < T P := by linarith
    have hden : 0 < 4 * K * Real.log (T P) := by positivity
    have hsnn : 0 ≤ T P / (4 * K * Real.log (T P)) / 192 := by positivity
    rw [zero_mul, Real.exp_zero]
    exact Real.one_le_exp hsnn
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    have hEpos : 0 < 768 * K * D + 1 := by positivity
    have hc : 0 < 1 / (768 * K * D + 1) := by positivity
    filter_upwards [hsq.def hc, hT.eventually (eventually_gt_atTop (1 : ℝ))]
      with P hsmall hT1
    let L : ℝ := Real.log (T P)
    have hLpos : 0 < L := Real.log_pos hT1
    have hTpos : 0 < T P := by linarith
    have hsmall' : L ^ 2 ≤ (1 / (768 * K * D + 1)) * T P := by
      simpa [L, Real.norm_eq_abs, abs_pow, abs_of_nonneg hLpos.le, abs_of_pos hTpos]
        using hsmall
    have hEL2 : (768 * K * D + 1) * L ^ 2 ≤ T P := by
      have hmul := mul_le_mul_of_nonneg_left hsmall' hEpos.le
      have hsimp : (768 * K * D + 1) * ((1 / (768 * K * D + 1)) * T P) = T P := by
        field_simp [ne_of_gt hEpos]
      rw [hsimp] at hmul
      exact hmul
    have hbig : 768 * K * D * L ^ 2 ≤ T P := by
      have hle : 768 * K * D ≤ 768 * K * D + 1 := by linarith
      nlinarith [hEL2, hle, sq_nonneg L]
    have hden : 0 < 768 * K * L := by positivity
    have hDL : D * L ≤ T P / (768 * K * L) := by
      rw [le_div_iff₀ hden]
      nlinarith [hbig]
    have hs_eq : T P / (4 * K * L) / 192 = T P / (768 * K * L) := by
      field_simp [ne_of_gt hK, ne_of_gt hLpos]
      ring
    rw [hs_eq]
    exact Real.exp_le_exp.mpr hDL

/-- `log log(2P) + 1 ≤ exp (s / 384)` where `s = log(2P)/(4K log log(2P))`. -/
lemma eventually_log_succ_le_exp_s (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      Real.log (Real.log (2 * (P : ℝ))) + 1 ≤
        Real.exp (Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 384) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hsq : (fun P : ℕ => (Real.log (T P)) ^ 2) =o[atTop] T := by
    simpa [T, Function.comp_def] using
      (isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hT
  have hEpos : 0 < 1536 * K + 1 := by positivity
  have hc : 0 < 1 / (1536 * K + 1) := by positivity
  filter_upwards [hsq.def hc, hT.eventually (eventually_gt_atTop (1 : ℝ))]
    with P hsmall hT1
  let L : ℝ := Real.log (T P)
  have hLpos : 0 < L := Real.log_pos hT1
  have hTpos : 0 < T P := by linarith
  have hsmall' : L ^ 2 ≤ (1 / (1536 * K + 1)) * T P := by
    simpa [L, Real.norm_eq_abs, abs_pow, abs_of_nonneg hLpos.le, abs_of_pos hTpos]
      using hsmall
  have hEL2 : (1536 * K + 1) * L ^ 2 ≤ T P := by
    have hmul := mul_le_mul_of_nonneg_left hsmall' hEpos.le
    have hsimp : (1536 * K + 1) * ((1 / (1536 * K + 1)) * T P) = T P := by
      field_simp [ne_of_gt hEpos]
    rw [hsimp] at hmul
    exact hmul
  have hbig : 1536 * K * L ^ 2 ≤ T P := by
    have hle : 1536 * K ≤ 1536 * K + 1 := by linarith
    nlinarith [hEL2, hle, sq_nonneg L]
  have hden : 0 < 1536 * K * L := by positivity
  have hLle : L ≤ T P / (1536 * K * L) := by
    rw [le_div_iff₀ hden]
    nlinarith [hbig]
  have hs_eq : T P / (4 * K * L) / 384 = T P / (1536 * K * L) := by
    field_simp [ne_of_gt hK, ne_of_gt hLpos]
    ring
  rw [hs_eq]
  have hlog_le : Real.log (L + 1) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L + 1 by linarith)
    linarith
  have hexp : L + 1 = Real.exp (Real.log (L + 1)) := by
    rw [Real.exp_log (by linarith)]
  calc L + 1 = Real.exp (Real.log (L + 1)) := hexp
    _ ≤ Real.exp L := Real.exp_le_exp.mpr hlog_le
    _ ≤ Real.exp (T P / (1536 * K * L)) := Real.exp_le_exp.mpr hLle

/-! ## Endpoint and term-by-term estimates -/

lemma floor_rpow_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (hm : 1 ≤ m) :
    (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ^ m ≤ a := by
  have hf : (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ≤ a ^ (1 / (m : ℝ)) :=
    Nat.floor_le (by positivity)
  have h : (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ^ m ≤ (a ^ (1 / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) hf m
  rwa [show (a ^ (1 / (m : ℝ)) : ℝ) ^ m = a from ?_] at h
  rw [← Real.rpow_natCast (a ^ (1 / (m : ℝ))) m]
  rw [← Real.rpow_mul (by positivity : 0 ≤ a)]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  field_simp
  exact Real.rpow_one a

lemma X_plus_pow_le_two_mul (P m : ℕ) (hm : 1 ≤ m) :
    (M4Core.X_plus P m : ℝ) ^ m ≤ 2 * (P : ℝ) := by
  have h := floor_rpow_pow_le (a := ((2 * P : ℕ) : ℝ)) (by positivity) m hm
  unfold M4Core.X_plus
  have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
  rw [hcast] at h ⊢
  exact h

lemma X_minus_pos_of_large (P m : ℕ) (hm : 2 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ)) :
    (0 : ℝ) < (M4Core.X_minus P m : ℝ) := by
  have hmpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  nlinarith [hq, hmpos]

lemma ratio_pow_le_sixteen (P m : ℕ) (hm : 2 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ)) :
    ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ m ≤ 16 := by
  have h16 := M4Core.ratio_bound_of_large_X_minus P m hm hq
  have hxmpos := X_minus_pos_of_large P m hm hq
  have hle : (M4Core.X_minus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
    exact_mod_cast X_minus_le_X_plus P m
  have h1 : (1 : ℝ) ≤ (M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ) :=
    (one_le_div hxmpos).2 hle
  have hmono : ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ m ≤
      ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ (2 * (m + 1)) :=
    pow_le_pow_right₀ h1 (by omega)
  exact hmono.trans h16

lemma term1_core_le (P m : ℕ) (hm : 2 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ)) :
    (M4Core.X_plus P m : ℝ) ^ ((m : ℝ) - 1 / 48) /
        (M4Core.X_minus P m : ℝ) ^ m ≤
      16 * (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) := by
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm hq
  have hle : (M4Core.X_minus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
    exact_mod_cast X_minus_le_X_plus P m
  have hr : ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ m ≤ 16 :=
    ratio_pow_le_sixteen P m hm hq
  have hxp0 : 0 ≤ (M4Core.X_plus P m : ℝ) := le_trans hxmpos.le hle
  have hxppos : 0 < (M4Core.X_plus P m : ℝ) := lt_of_lt_of_le hxmpos hle
  have hsplit : (M4Core.X_plus P m : ℝ) ^ ((m : ℝ) - 1 / 48) =
      (M4Core.X_plus P m : ℝ) ^ (m : ℝ) *
        (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) := by
    rw [← Real.rpow_add hxppos]
    ring_nf
  have hxpm : (M4Core.X_plus P m : ℝ) ^ (m : ℝ) = (M4Core.X_plus P m : ℝ) ^ m :=
    Real.rpow_natCast _ m
  have hstep : (M4Core.X_plus P m : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) /
      (M4Core.X_minus P m : ℝ) ^ m =
      ((M4Core.X_plus P m : ℝ) ^ m / (M4Core.X_minus P m : ℝ) ^ m) *
        (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) := by
    field_simp [ne_of_gt hxmpos]
  have hdiv : (M4Core.X_plus P m : ℝ) ^ m / (M4Core.X_minus P m : ℝ) ^ m =
      ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ m := by rw [div_pow]
  have hneg : (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤
      (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hxmpos hle (by norm_num)
  have hneg0 : 0 ≤ (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) := Real.rpow_nonneg hxp0 _
  rw [hsplit, hxpm, hstep, hdiv]
  calc ((M4Core.X_plus P m : ℝ) / (M4Core.X_minus P m : ℝ)) ^ m *
        (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤
        16 * (M4Core.X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_right hr hneg0
    _ ≤ 16 * (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_left hneg (by norm_num)

lemma card_Icc_floor_le (x : ℝ) :
    ((Finset.Icc 2 (Nat.floor x)).card : ℝ) ≤ max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [Nat.card_Icc]
    have hx1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
    have hsub : (Nat.floor x + 1 - 2 : ℕ) = Nat.floor x - 1 := by omega
    rw [hsub]
    have hle1 : ((Nat.floor x - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by
      exact_mod_cast Nat.sub_le (Nat.floor x) 1
    have hmax : x ≤ max 0 x := le_max_right _ _
    linarith
  · have hxneg : x < 0 := not_le.mp hx
    have h0 : Nat.floor x = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [h0]; simp

lemma card_admissibleTailSet_le (v : ℕ → ℝ) (K : ℝ) (k : ℕ) :
    ((admissibleTailSet v K k).card : ℝ) ≤
      max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) := by
  unfold admissibleTailSet tailSetP
  calc (((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).filter
        (fun m => v k * (64 : ℝ) ^ m * Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤
          (m.factorial : ℝ))).card : ℝ)
      ≤ ((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ ≤ max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        card_Icc_floor_le _

lemma CE_pow_le_exp (C_E' K : ℝ) (hCE : 1 ≤ C_E') (P m : ℕ)
    (hm : (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ)))) :
    C_E' ^ (2 * m) ≤
      Real.exp ((2 * K * Real.log C_E') *
        Real.log (Real.log (2 * (P : ℝ)))) := by
  have hCpos : 0 < C_E' := lt_of_lt_of_le zero_lt_one hCE
  have hlogC : 0 ≤ Real.log C_E' := Real.log_nonneg hCE
  have hexp_eq : C_E' ^ (2 * m) =
      Real.exp (Real.log C_E' * ((2 * m : ℕ) : ℝ)) := by
    rw [← Real.exp_log (pow_pos hCpos _), Real.log_pow]
    push_cast; ring_nf
  rw [hexp_eq]
  apply Real.exp_le_exp.mpr
  have h2 : Real.log C_E' * ((2 * m : ℕ) : ℝ) ≤
      Real.log C_E' * (2 * (K * Real.log (Real.log (2 * (P : ℝ))))) := by
    push_cast
    have : (2 : ℝ) * (m : ℝ) ≤ 2 * (K * Real.log (Real.log (2 * (P : ℝ)))) := by
      linarith
    exact mul_le_mul_of_nonneg_left this hlogC
  have he : Real.log C_E' * (2 * (K * Real.log (Real.log (2 * (P : ℝ))))) =
      (2 * K * Real.log C_E') * Real.log (Real.log (2 * (P : ℝ))) := by ring
  rwa [he] at h2

lemma eventually_term1_uniform (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀)
    (hCE : 1 ≤ C_E') (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      C₀ * rhs1P C_E' P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.exp (-(Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  filter_upwards [M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK,
    M4Core.eventually_two_mul_pow_mul_X_minus_rpow_le_exp_neg K hK,
    eventually_exp_const_mul_log_log_le_exp_s K (2 * K * Real.log C_E') hK
      (by have hlog : 0 ≤ Real.log C_E' := Real.log_nonneg hCE; positivity),
    hT.eventually (eventually_gt_atTop 0)] with P hq hdec hDL hTpos
  intro m hm hmK
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm (hq m hm hmK)
  have hcore := term1_core_le P m hm (hq m hm hmK)
  have hCEb := CE_pow_le_exp C_E' K hCE P m hmK
  have hfac : (1 : ℝ) / (m.factorial : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.factorial_pos m
  have hEq : C₀ * rhs1P C_E' P m /
        ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) =
      C₀ * ((M4Core.X_plus P m : ℝ) ^ ((m : ℝ) - 1 / 48) /
        (M4Core.X_minus P m : ℝ) ^ m) * C_E' ^ (2 * m) *
        (2 * m : ℝ) ^ (2 * m) * ((1 : ℝ) / (m.factorial : ℝ)) := by
    unfold rhs1P
    field_simp [ne_of_gt hxmpos]
  rw [hEq]
  have h1 : C₀ * ((M4Core.X_plus P m : ℝ) ^ ((m : ℝ) - 1 / 48) /
        (M4Core.X_minus P m : ℝ) ^ m) * C_E' ^ (2 * m) *
        (2 * m : ℝ) ^ (2 * m) * ((1 : ℝ) / (m.factorial : ℝ)) ≤
      C₀ * (16 * (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ))) *
        Real.exp ((2 * K * Real.log C_E') *
          Real.log (Real.log (2 * (P : ℝ)))) *
        (2 * m : ℝ) ^ (2 * m) * 1 := by
    gcongr
  have hdec' : (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) *
        (2 * m : ℝ) ^ (2 * m) ≤
      Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 96) := by
    have h := hdec m hm hmK
    rw [mul_comm] at h
    simpa [neg_div] using h
  have hprod : ((M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) *
        (2 * m : ℝ) ^ (2 * m)) *
        Real.exp ((2 * K * Real.log C_E') *
          Real.log (Real.log (2 * (P : ℝ)))) ≤
      Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 96) *
        Real.exp (Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 192) :=
    mul_le_mul hdec' hDL (Real.exp_pos _).le (Real.exp_pos _).le
  have hcombE : Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 96) *
        Real.exp (Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 192) =
      Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h1.trans ?_
  calc C₀ * (16 * (M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ))) *
        Real.exp ((2 * K * Real.log C_E') *
          Real.log (Real.log (2 * (P : ℝ)))) *
        (2 * m : ℝ) ^ (2 * m) * 1
      = C₀ * 16 * (((M4Core.X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) *
          (2 * m : ℝ) ^ (2 * m)) *
          Real.exp ((2 * K * Real.log C_E') *
            Real.log (Real.log (2 * (P : ℝ))))) := by ring
    _ ≤ C₀ * 16 * Real.exp (-(Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := by
        rw [hcombE] at hprod
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 16 * C₀ * Real.exp (-(Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := by ring

lemma term2_core_le (P m : ℕ) (hm : 2 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ))
    (hP1 : 1 ≤ P) :
    (M4Core.X_plus P m : ℝ) ^ (2 * m) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) ≤
      64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)) := by
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm hq
  have hxm1 : (1 : ℝ) ≤ (M4Core.X_minus P m : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [hq, hm2]
  have hle : (M4Core.X_minus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
    exact_mod_cast X_minus_le_X_plus P m
  have hxp1 : (1 : ℝ) ≤ (M4Core.X_plus P m : ℝ) := le_trans hxm1 hle
  have hxppos : 0 < (M4Core.X_plus P m : ℝ) := lt_of_lt_of_le zero_lt_one hxp1
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hP1)
  have hxpm : (M4Core.X_plus P m : ℝ) ^ m ≤ 2 * (P : ℝ) :=
    X_plus_pow_le_two_mul P m (by omega)
  have hXp_le : (M4Core.X_plus P m : ℝ) ≤ 2 * (P : ℝ) := by
    have hself : (M4Core.X_plus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) ^ m :=
      le_self_pow₀ hxp1 (by omega)
    linarith
  have hlogXp : 0 ≤ Real.log (2 * (M4Core.X_plus P m : ℝ)) := by
    apply Real.log_nonneg
    nlinarith
  have hlog2T : Real.log (2 * (M4Core.X_plus P m : ℝ)) ≤
      2 * Real.log (2 * (P : ℝ)) := by
    have hmono : Real.log (2 * (M4Core.X_plus P m : ℝ)) ≤ Real.log (4 * (P : ℝ)) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have hlog4 : Real.log (4 * (P : ℝ)) =
        Real.log 2 + Real.log (2 * (P : ℝ)) := by
      rw [show (4 : ℝ) * (P : ℝ) = 2 * (2 * (P : ℝ)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hlog2le : Real.log 2 ≤ Real.log (2 * (P : ℝ)) := by
      apply Real.log_le_log (by norm_num)
      nlinarith
    calc Real.log (2 * (M4Core.X_plus P m : ℝ)) ≤ Real.log (4 * (P : ℝ)) := hmono
      _ = Real.log 2 + Real.log (2 * (P : ℝ)) := hlog4
      _ ≤ Real.log (2 * (P : ℝ)) + Real.log (2 * (P : ℝ)) := by linarith
      _ = 2 * Real.log (2 * (P : ℝ)) := by ring
  have hdiv16 : (M4Core.X_plus P m : ℝ) ^ m /
        (M4Core.X_minus P m : ℝ) ^ m ≤ 16 := by
    rw [← div_pow]
    exact ratio_pow_le_sixteen P m hm hq
  have hdiv2 : (M4Core.X_plus P m : ℝ) ^ m / (P : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hPpos]
    linarith
  have hpow2 : (M4Core.X_plus P m : ℝ) ^ (2 * m) =
      (M4Core.X_plus P m : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ m := by
    rw [show 2 * m = m + m by ring, pow_add]
  have hquot : (M4Core.X_plus P m : ℝ) ^ (2 * m) /
        ((P : ℝ) * (M4Core.X_minus P m : ℝ) ^ m) ≤ 32 := by
    rw [hpow2]
    have heq : (M4Core.X_plus P m : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ m /
          ((P : ℝ) * (M4Core.X_minus P m : ℝ) ^ m) =
        ((M4Core.X_plus P m : ℝ) ^ m / (M4Core.X_minus P m : ℝ) ^ m) *
          ((M4Core.X_plus P m : ℝ) ^ m / (P : ℝ)) := by
      field_simp [ne_of_gt hxmpos, ne_of_gt hPpos]
    rw [heq]
    calc ((M4Core.X_plus P m : ℝ) ^ m / (M4Core.X_minus P m : ℝ) ^ m) *
          ((M4Core.X_plus P m : ℝ) ^ m / (P : ℝ))
        ≤ 16 * 2 := mul_le_mul hdiv16 hdiv2 (by positivity) (by norm_num)
      _ = 32 := by norm_num
  have hstep : (M4Core.X_plus P m : ℝ) ^ (2 * m) / (P : ℝ) ≤
      32 * (M4Core.X_minus P m : ℝ) ^ m := by
    have hxmnn : 0 ≤ (M4Core.X_minus P m : ℝ) ^ m := pow_nonneg hxmpos.le _
    have hmul := mul_le_mul_of_nonneg_right hquot hxmnn
    have heq : ((M4Core.X_plus P m : ℝ) ^ (2 * m) /
          ((P : ℝ) * (M4Core.X_minus P m : ℝ) ^ m)) *
          (M4Core.X_minus P m : ℝ) ^ m =
        (M4Core.X_plus P m : ℝ) ^ (2 * m) / (P : ℝ) := by
      field_simp [ne_of_gt hxmpos, ne_of_gt hPpos]
    rwa [heq] at hmul
  have hbr : (M4Core.X_plus P m : ℝ) ^ (2 * m) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) ≤
      64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)) := by
    have hA : (M4Core.X_plus P m : ℝ) ^ (2 * m) *
          Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) =
        ((M4Core.X_plus P m : ℝ) ^ (2 * m) / (P : ℝ)) *
          Real.log (2 * (M4Core.X_plus P m : ℝ)) := by
      field_simp [ne_of_gt hPpos]
    rw [hA]
    have h1 := mul_le_mul_of_nonneg_right hstep hlogXp
    have h2 := mul_le_mul_of_nonneg_left hlog2T
      (by positivity : 0 ≤ 32 * (M4Core.X_minus P m : ℝ) ^ m)
    have h3 : (32 * (M4Core.X_minus P m : ℝ) ^ m) *
          (2 * Real.log (2 * (P : ℝ))) =
        64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)) := by ring
    exact h1.trans (h2.trans h3.le)
  exact hbr

lemma eventually_term2_uniform (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ (w : ℝ), 0 < w → ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ)) ≤ (m.factorial : ℝ) →
      C₀ * rhs2P P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        64 * C₀ * (m : ℝ) / (w * (4 : ℝ) ^ m) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  filter_upwards [M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK,
      hT.eventually (eventually_gt_atTop 1), eventually_ge_atTop (1 : ℕ)]
    with P hq hT1 hP1
  intro w hw m hm hmK hthr
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm (hq m hm hmK)
  have hcore := term2_core_le P m hm (hq m hm hmK) hP1
  have hrhs : rhs2P P m = (m : ℝ) * (16 : ℝ) ^ m *
      ((M4Core.X_plus P m : ℝ) ^ (2 * m) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)) := by
    unfold rhs2P
    ring
  have hnum : C₀ * rhs2P P m ≤
      C₀ * ((m : ℝ) * (16 : ℝ) ^ m *
        (64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)))) := by
    rw [hrhs]
    apply mul_le_mul_of_nonneg_left _ hC₀
    apply mul_le_mul_of_nonneg_left hcore
    positivity
  have hdenpos : 0 < (M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ) := by
    positivity
  have hdiv := div_le_div_of_nonneg_right hnum hdenpos.le
  have hsimp : C₀ * ((m : ℝ) * (16 : ℝ) ^ m *
        (64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)))) /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) =
      64 * C₀ * (m : ℝ) * (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) /
        (m.factorial : ℝ) := by
    field_simp [ne_of_gt hxmpos]
  rw [hsimp] at hdiv
  have hfacpos : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hTTpos : 0 < Real.log (2 * (P : ℝ)) := by linarith
  have hden2pos : 0 < w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ)) := by positivity
  have hone : (1 : ℝ) / (m.factorial : ℝ) ≤
      1 / (w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ))) := by
    apply one_div_le_one_div_of_le hden2pos
    exact hthr
  have hle1 : (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) / (m.factorial : ℝ) ≤
      (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) /
        (w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ))) := by
    have hone' : ((m.factorial : ℝ))⁻¹ ≤
        (w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ)))⁻¹ := by
      simpa [div_eq_mul_inv] using hone
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hone' (by positivity)
  have hval : (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) /
        (w * (64 : ℝ) ^ m * Real.log (2 * (P : ℝ))) =
      1 / (w * (4 : ℝ) ^ m) := by
    field_simp
    rw [← mul_pow]
    norm_num
  have hle1' : (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) / (m.factorial : ℝ) ≤
      1 / (w * (4 : ℝ) ^ m) := hle1.trans hval.le
  have hchain : 64 * C₀ * (m : ℝ) * (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) /
        (m.factorial : ℝ) ≤ 64 * C₀ * (m : ℝ) / (w * (4 : ℝ) ^ m) := by
    have h64 : (0 : ℝ) ≤ 64 * C₀ * (m : ℝ) := by positivity
    have heq : 64 * C₀ * (m : ℝ) * (16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) /
          (m.factorial : ℝ) =
        (64 * C₀ * (m : ℝ)) *
          ((16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) / (m.factorial : ℝ)) := by ring
    rw [heq]
    calc (64 * C₀ * (m : ℝ)) *
          ((16 : ℝ) ^ m * Real.log (2 * (P : ℝ)) / (m.factorial : ℝ)) ≤
          (64 * C₀ * (m : ℝ)) * (1 / (w * (4 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left hle1' h64
      _ = 64 * C₀ * (m : ℝ) / (w * (4 : ℝ) ^ m) := by rw [mul_one_div]
  exact hdiv.trans hchain

lemma rhs1_nonneg (C_E' : ℝ) (k m : ℕ) (hCE : 0 ≤ C_E') : 0 ≤ rhs1 C_E' k m := by
  unfold rhs1 rhs1P
  positivity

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

lemma eventually_term2_sum_le (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        64 * C₀ / v k := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hsummable : Summable (fun m : ℕ => (m : ℝ) / (4 : ℝ) ^ m) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (1 / 4 : ℝ))
      (by norm_num)
    simpa [div_eq_mul_inv, inv_pow] using this
  have htsum_eq : (∑' m : ℕ, (m : ℝ) / (4 : ℝ) ^ m) = 4 / 9 := by
    have h := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    rw [show (∑' m : ℕ, (m : ℝ) / (4 : ℝ) ^ m) =
        (∑' m : ℕ, (m : ℝ) * (1 / 4 : ℝ) ^ m) by
      congr 1; ext m; rw [div_eq_mul_inv, one_div_pow, one_div]]
    rw [h]
    norm_num
  filter_upwards [h2k.eventually (eventually_term2_uniform C₀ K hC₀ hK),
    hv.eventually (eventually_gt_atTop (0 : ℝ)),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ)))] with k hunif hvpos hT1
  have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
    have : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
    positivity
  have hpoint : ∀ m ∈ admissibleTailSet v K k,
      C₀ * rhs2 k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        64 * C₀ * (m : ℝ) / (v k * (4 : ℝ) ^ m) := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hIcc).2
    have hthr : v k * (64 : ℝ) ^ m * Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤ (m.factorial : ℝ) :=
      (Finset.mem_filter.mp hm).2
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    have := hunif (v k) hvpos m hm2 hmK hthr
    simpa [rhs2, T] using this
  have hsum := Finset.sum_le_sum hpoint
  have hfactor : (∑ m ∈ admissibleTailSet v K k,
        (64 * C₀ * (m : ℝ) / (v k * (4 : ℝ) ^ m))) =
      64 * C₀ / v k * (∑ m ∈ admissibleTailSet v K k, (m : ℝ) / (4 : ℝ) ^ m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    field_simp [ne_of_gt hvpos, pow_ne_zero m (by norm_num : (4 : ℝ) ≠ 0)]
  rw [hfactor] at hsum
  have hsumle : (∑ m ∈ admissibleTailSet v K k, (m : ℝ) / (4 : ℝ) ^ m) ≤ 4 / 9 := by
    have := hsummable.sum_le_tsum (admissibleTailSet v K k)
      (fun m _ => div_nonneg (by positivity) (by positivity))
    rwa [htsum_eq] at this
  have hfacnonneg : 0 ≤ 64 * C₀ / v k := by positivity
  have := mul_le_mul_of_nonneg_left (hsumle.trans (by norm_num : (4 : ℝ) / 9 ≤ 1)) hfacnonneg
  have hone : 64 * C₀ / v k * 1 = 64 * C₀ / v k := by ring
  exact hsum.trans (by rwa [hone] at this)

lemma eventually_deltaTail_bound (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      deltaTail C₀ C_E' K v k ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 64 * C₀ / v k + 1 / (k + 1) := by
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
  have hinv : Tendsto (fun k : ℕ => 64 * C₀ / v k) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hv).const_mul (64 * C₀)
    simpa [div_eq_mul_inv, mul_comm] using this
  have hk1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : Tendsto (fun k : ℕ =>
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 64 * C₀ / v k + 1 / (k + 1))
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

/-! ## Comparing the actual endpoint with the sandwich endpoints -/

lemma xn_ge_X_minus {P p m : ℕ} (hp : P ≤ p) :
    M4Core.X_minus P m ≤ xn p m := by
  unfold M4Core.X_minus xn
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity)
  · exact_mod_cast hp
  · exact div_nonneg zero_le_one (by positivity)

lemma xn_le_X_plus {P p m : ℕ} (hp : p ≤ 2 * P) :
    xn p m ≤ M4Core.X_plus P m := by
  unfold M4Core.X_plus xn
  apply Nat.floor_mono
  have hcast : (p : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hp
  exact Real.rpow_le_rpow (by positivity) hcast
    (div_nonneg zero_le_one (by positivity))

lemma X_plus_mem_pos {P m : ℕ} (hP : 1 ≤ P) :
    (1 : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
  unfold M4Core.X_plus
  have h2P : (1 : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 2 * P := by omega
    exact_mod_cast this
  have hrpow : (1 : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
    Real.one_le_rpow h2P (div_nonneg zero_le_one (by positivity))
  have hpos : (1 : ℕ) ≤ Nat.floor (((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
    Nat.floor_pos.mpr hrpow
  exact_mod_cast hpos

/-- The normalised count at the true endpoint is bounded by the normalised count
at the upper sandwich endpoint, with the (smaller) `X_minus` in the
denominator. -/
lemma term_div_le_plus {A B : ℤ} {k p m : ℕ}
    (hp : p ∈ dyadicGoodPrimes A B k)
    (hxmp : (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ)) :
    (cnt A B k p m (xn p m) : ℝ) /
        ((xn p m : ℝ) ^ m * (m.factorial : ℝ)) ≤
      (cnt A B k p m (M4Core.X_plus (2 ^ k) m) : ℝ) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
  classical
  obtain ⟨hPp, hp2P, -, -⟩ := M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp hp).1
  have hxn_ge : M4Core.X_minus (2 ^ k) m ≤ xn p m := xn_ge_X_minus hPp
  have hxn_le : xn p m ≤ M4Core.X_plus (2 ^ k) m := xn_le_X_plus (le_of_lt hp2P)
  have hcnt : (cnt A B k p m (xn p m) : ℝ) ≤
      (cnt A B k p m (M4Core.X_plus (2 ^ k) m) : ℝ) := by
    exact_mod_cast cnt_mono hxn_le
  have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdpos : (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ) :=
    mul_pos (pow_pos hxmp m) hfacpos
  have hdle : (M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ) ≤
      (xn p m : ℝ) ^ m * (m.factorial : ℝ) := by
    have h : (M4Core.X_minus (2 ^ k) m : ℝ) ≤ (xn p m : ℝ) := by exact_mod_cast hxn_ge
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hxmp) h m)
      (le_of_lt hfacpos)
  exact div_le_div₀ (by positivity) hcnt hdpos hdle

/-- The `X_plus`-endpoint count is exactly the summand produced by
`prop_dyadic_oddMult_of_nonpaired`. -/
lemma cnt_plus_eq_summand {A B : ℤ} {k p m : ℕ}
    (hp : p ∈ dyadicGoodPrimes A B k) :
    cnt A B k p m (M4Core.X_plus (2 ^ k) m) =
      (letI : Fact p.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp hp).1).2.2.1⟩
       (M1CleanTransfer.oddMultZeroSumTuples
          (M4Core.dilatedIntervalPoints A B p 1 (M4Core.X_plus (2 ^ k) m))
          (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
            (X := M4Core.X_plus (2 ^ k) m)) m).card) := by
  classical
  rw [cnt_of_mem hp]
  rfl

lemma X_plus_lt_two_pow (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    M4Core.X_plus (2 ^ k) m < 2 ^ k := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have h1 : (1 : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) :=
    X_plus_mem_pos (P := 2 ^ k) Nat.one_le_two_pow
  have hXnonneg : (0 : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) := le_trans zero_le_one h1
  have h2 : (M4Core.X_plus (2 ^ k) m : ℝ) ^ 2 ≤ (M4Core.X_plus (2 ^ k) m : ℝ) ^ m :=
    pow_le_pow_right₀ h1 hm
  have h3 : (M4Core.X_plus (2 ^ k) m : ℝ) ^ m ≤ 2 * ((2 ^ k : ℕ) : ℝ) :=
    X_plus_pow_le_two_mul (2 ^ k) m hm1
  have hsq : (M4Core.X_plus (2 ^ k) m : ℝ) ^ 2 ≤ 2 * ((2 ^ k : ℕ) : ℝ) := le_trans h2 h3
  have hXle : (M4Core.X_plus (2 ^ k) m : ℝ) ≤ Real.sqrt (2 * ((2 ^ k : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq hXnonneg]
    exact Real.sqrt_le_sqrt hsq
  have hpowlt : 2 * ((2 ^ k : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ 2 := by
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rw [hcast]
    have hlt : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (2 * k) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    have e2 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
      rw [Nat.mul_comm, pow_mul]
    rwa [e1, e2] at hlt
  have hsqrt_lt : Real.sqrt (2 * ((2 ^ k : ℕ) : ℝ)) < ((2 ^ k : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hpowlt
  have hlt : (M4Core.X_plus (2 ^ k) m : ℝ) < ((2 ^ k : ℕ) : ℝ) :=
    lt_of_le_of_lt hXle hsqrt_lt
  exact_mod_cast hlt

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

/-- The averaged odd-multiplicity bound produced by
`prop_dyadic_oddMult_of_nonpaired`, packaged as a predicate on the constants. -/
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
        (r : ℝ) * (16 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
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

/-- **Averaged Markov input.**  Eventually in `k`, the average over the good
primes of the block of the sum (over admissible orders `m`) of the normalised
collision counts at the true endpoint `X_p` is at most `deltaTail`. -/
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

/-- The summed normalised collision count over all admissible orders at the
actual endpoint. -/
noncomputable def markovN (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k p : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
    (cnt A B k p m (xn p m) : ℝ) /
      ((xn p m : ℝ) ^ m * (m.factorial : ℝ))

/-- The average of `markovN` over the good primes of the `k`-th dyadic block. -/
noncomputable def markovAvg (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
    ∑ p ∈ (dyadicGoodPrimes A B k).attach, markovN A B K v k p.1

/-- The Markov threshold: the larger of the true average and the explicit tail
`deltaTail` (so that the average bound holds for *every* `k`, while the sequence
still tends to zero). -/
noncomputable def markovDelta (A B : ℤ) (C₀ C_E' K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (markovAvg A B K v k) (deltaTail C₀ C_E' K v k)

/-- **Factorial-tail bad fraction.**  Under `hNonpaired` and for any slowly
growing `v → ∞`, the fraction of good primes in the `k`-th dyadic block having
some admissible order with normalised collision count exceeding `√(δ_k)` tends
to zero. -/
theorem dyadic_factorial_tail_bad_fraction_of_nonpaired
    (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧
      Tendsto (fun k =>
          ((badTailSet A B K v (markovDelta A B C₀ C_E' K v) k).card : ℝ) /
            ((dyadicGoodPrimes A B k).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    M4Energy.prop_dyadic_oddMult_of_nonpaired A B hΔ C_E hC_E hNonpaired
  refine ⟨C₀, C_E', hC₀, hCE, ?_⟩
  have hN : ∀ k p, 0 ≤ markovN A B K v k p := by
    intro k p
    unfold markovN
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (cnt_nonneg A B k p m (xn p m))
      (mul_nonneg (by positivity) (show (0 : ℝ) < (m.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos m).le)
  have hδpos : ∀ k, 0 < markovDelta A B C₀ C_E' K v k := by
    intro k
    exact lt_of_lt_of_le (deltaTail_pos C₀ C_E' K v hC₀ hCE k)
      (le_max_right _ _)
  have havg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        markovN A B K v k p ≤ markovDelta A B C₀ C_E' K v k := by
    intro k
    exact le_max_left _ _
  have hbase : Tendsto (fun k => Real.sqrt (deltaTail C₀ C_E' K v k)) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK v hv)
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (markovDelta A B C₀ C_E' K v k)) =ᶠ[atTop]
      (fun k => Real.sqrt (deltaTail C₀ C_E' K v k)) := by
    filter_upwards [eventually_avg_le_deltaTail hprop hK v] with k hk
    congr 1
    unfold markovDelta
    exact max_eq_right hk
  have hδ0 : Tendsto (fun k => Real.sqrt (markovDelta A B C₀ C_E' K v k))
      atTop (𝓝 0) := Filter.Tendsto.congr' heq.symm hbase
  have hmarkov := tendsto_real_bad_fraction_of_markov
    (fun k => dyadicGoodPrimes A B k) (fun k p => markovN A B K v k p)
    (markovDelta A B C₀ C_E' K v) hN hδpos havg hδ0
  have hcardle : ∀ k, (badTailSet A B K v (markovDelta A B C₀ C_E' K v) k).card ≤
      (((dyadicGoodPrimes A B k).filter
        (fun p => Real.sqrt (markovDelta A B C₀ C_E' K v k) <
          markovN A B K v k p))).card := by
    intro k
    have hbs : badTailSet A B K v (markovDelta A B C₀ C_E' K v) k =
        (dyadicGoodPrimes A B k).filter
          (fun p => ∃ m ∈ admissibleTailSet v K k,
            Real.sqrt (markovDelta A B C₀ C_E' K v k) <
              (cnt A B k p m (xn p m) : ℝ) /
                ((xn p m : ℝ) ^ m * (m.factorial : ℝ))) := rfl
    rw [hbs]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpG, m, hmA, hgt⟩ := hp
    refine ⟨hpG, ?_⟩
    have hnonneg : ∀ i ∈ admissibleTailSet v K k,
        0 ≤ (cnt A B k p i (xn p i) : ℝ) /
            ((xn p i : ℝ) ^ i * (i.factorial : ℝ)) := by
      intro i hi
      exact div_nonneg (cnt_nonneg A B k p i (xn p i))
        (mul_nonneg (by positivity) (show (0 : ℝ) < (i.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos i).le)
    exact lt_of_lt_of_le hgt
      (by simpa [markovN] using Finset.single_le_sum hnonneg hmA)
  have hbad_nonneg : ∀ k,
      (0 : ℝ) ≤ (badTailSet A B K v (markovDelta A B C₀ C_E' K v) k).card /
        ((dyadicGoodPrimes A B k).card : ℝ) := fun k => by positivity
  have hbad_le : ∀ᶠ k : ℕ in atTop,
      (badTailSet A B K v (markovDelta A B C₀ C_E' K v) k).card /
          ((dyadicGoodPrimes A B k).card : ℝ) ≤
        (((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (markovDelta A B C₀ C_E' K v k) <
            markovN A B K v k p))).card /
          ((dyadicGoodPrimes A B k).card : ℝ) :=
    Filter.Eventually.of_forall (fun k =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle k) (by positivity))
  exact squeeze_zero' (Filter.Eventually.of_forall hbad_nonneg) hbad_le
    (by simpa using hmarkov)

/-! ## Previous-order (`m - 1`) factorial-tail case

The same construction as above, but the tuple order is `m - 1` while the
normalisation endpoint stays at order `m` (so that `X_plus^(m-1)/X_minus^(m-1)`
still decays).  There is no factorial lower bound in this case. -/

/-- Odd-multiplicity collision count for the interval `1 ≤ x ≤ X` at prime `p`
and tuple order `m - 1`, with the point abscissa taken at order `m`. -/
noncomputable def cntPrevOf (A B : ℤ) (k p m X : ℕ)
    (h : p ∈ dyadicGoodPrimes A B k) : ℕ := by
  classical
  exact
    (letI : Fact p.Prime :=
       ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp h).1).2.2.1⟩
     (M1CleanTransfer.oddMultZeroSumTuples
       (M4Core.dilatedIntervalPoints A B p 1 X)
       (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
         (X := M4Core.X_plus (2 ^ k) m)) (m - 1)).card)

/-- Total version of `cntPrevOf`, equal to `0` off the dyadic good-prime set. -/
noncomputable def cntPrev (A B : ℤ) (k p m X : ℕ) : ℕ := by
  classical
  exact if h : p ∈ dyadicGoodPrimes A B k then cntPrevOf A B k p m X h else 0

lemma cntPrev_of_mem {A B : ℤ} {k p m X : ℕ}
    (h : p ∈ dyadicGoodPrimes A B k) :
    cntPrev A B k p m X = cntPrevOf A B k p m X h := by
  unfold cntPrev
  rw [dite_eq_left h]

lemma cntPrev_nonneg (A B : ℤ) (k p m X : ℕ) : (0 : ℝ) ≤ (cntPrev A B k p m X : ℝ) := by
  exact Nat.cast_nonneg _

lemma cntPrev_mono {A B : ℤ} {k p m : ℕ} {X X' : ℕ} (hXX : X ≤ X') :
    cntPrev A B k p m X ≤ cntPrev A B k p m X' := by
  classical
  by_cases h : p ∈ dyadicGoodPrimes A B k
  · rw [cntPrev_of_mem h, cntPrev_of_mem h]
    unfold cntPrevOf
    letI : Fact p.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp h).1).2.2.1⟩
    refine Finset.card_le_card ?_
    have hsub : M4Core.dilatedIntervalPoints A B p 1 X ⊆
        M4Core.dilatedIntervalPoints A B p 1 X' := by
      intro y hy
      unfold M4Core.dilatedIntervalPoints at hy ⊢
      exact M4Core.intervalPoints_mono p (A * ((1 : ℕ) : ℤ) ^ 4)
        (B * ((1 : ℕ) : ℤ) ^ 6) hXX hy
    exact oddMultZeroSumTuples_mono hsub
      (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
        (X := M4Core.X_plus (2 ^ k) m)) (m - 1)
  · rw [show cntPrev A B k p m X = 0 from by unfold cntPrev; rw [dite_eq_right h],
      show cntPrev A B k p m X' = 0 from by unfold cntPrev; rw [dite_eq_right h]]

/-- Admissible orders (no factorial threshold) at scale `k`, starting at `3`. -/
noncomputable def admissiblePrevSet (K : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.Icc 3 (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))

/-- First summand at the upper endpoint, order `m - 1`, matching the syntactic
form of the non-paired average bound. -/
noncomputable def rhs1PPrev (C_E' : ℝ) (P m : ℕ) : ℝ :=
  (M4Core.X_plus P m : ℝ) ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) *
    C_E' ^ (2 * (m - 1)) * (2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1))

/-- Second summand at the upper endpoint, order `m - 1`. -/
noncomputable def rhs2PPrev (P m : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) * (16 : ℝ) ^ (m - 1) *
    (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) *
    Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)

noncomputable def rhs1Prev (C_E' : ℝ) (k m : ℕ) : ℝ := rhs1PPrev C_E' (2 ^ k) m

noncomputable def rhs2Prev (k m : ℕ) : ℝ := rhs2PPrev (2 ^ k) m

/-- Markov threshold for the previous-order case (no factorial weight). -/
noncomputable def deltaTailPrev (C₀ C_E' : ℝ) (K : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ admissiblePrevSet K k,
      C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
    + 1 / (k + 1)

lemma card_admissiblePrevSet_le (K : ℝ) (k : ℕ) :
    ((admissiblePrevSet K k).card : ℝ) ≤
      max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) := by
  unfold admissiblePrevSet
  calc ((Finset.Icc 3
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).card : ℝ)
      ≤ ((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).card : ℝ) := by
        have hsub : Finset.Icc 3
            (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) ⊆
            Finset.Icc 2
              (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
          intro m hm
          rw [Finset.mem_Icc] at hm ⊢
          exact ⟨by omega, hm.2⟩
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        card_Icc_floor_le _

/-- Core inequality: the first summand of order `m - 1`, multiplied by the
`X_minus · m` normalisation factor, is bounded by the order-`m` first summand. -/
lemma term1Prev_core_le (C_E' : ℝ) (P m : ℕ) (hm : 3 ≤ m) (hCE : 1 ≤ C_E')
    (hxmpos : 0 < (M4Core.X_minus P m : ℝ)) :
    rhs1PPrev C_E' P m * (M4Core.X_minus P m : ℝ) * (m : ℝ) ≤ rhs1P C_E' P m := by
  unfold rhs1PPrev rhs1P
  generalize hXm : (M4Core.X_minus P m : ℝ) = Xm
  generalize hXp : (M4Core.X_plus P m : ℝ) = Xp
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  have hXmpos : 0 < Xm := by rw [← hXm]; exact hxmpos
  have hle : Xm ≤ Xp := by
    rw [← hXm, ← hXp]
    exact_mod_cast X_minus_le_X_plus P m
  have hXppos : 0 < Xp := lt_of_lt_of_le hXmpos hle
  have hXpnonneg : 0 ≤ Xp := hXppos.le
  have hA1 : (((m - 1 : ℕ) : ℝ) - 1 / 48) + 1 = (m : ℝ) - 1 / 48 := by
    rw [hm1]; ring
  have hA : Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xp = Xp ^ ((m : ℝ) - 1 / 48) := by
    calc Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xp
        = Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xp ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Xp ^ ((((m - 1 : ℕ) : ℝ) - 1 / 48) + 1) := by rw [Real.rpow_add hXppos]
      _ = Xp ^ ((m : ℝ) - 1 / 48) := by rw [hA1]
  have hAX : Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xm ≤ Xp ^ ((m : ℝ) - 1 / 48) := by
    calc Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xm
        ≤ Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xp :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hXpnonneg _)
      _ = Xp ^ ((m : ℝ) - 1 / 48) := hA
  have hB : C_E' ^ (2 * (m - 1)) ≤ C_E' ^ (2 * m) :=
    pow_le_pow_right₀ hCE (by omega)
  have hC : (2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1)) * (m : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    have hb_nonneg : (0 : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by positivity
    have hbase : 2 * ((m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      nlinarith
    have hmono : (2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1)) ≤ (2 * (m : ℝ)) ^ (2 * (m - 1)) :=
      pow_le_pow_left₀ hb_nonneg hbase _
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmle : (m : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ)), hm3]
    have hsplit : (2 * (m : ℝ)) ^ (2 * m) =
        (2 * (m : ℝ)) ^ (2 * (m - 1)) * (2 * (m : ℝ)) ^ 2 := by
      rw [show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
    rw [hsplit]
    exact mul_le_mul hmono hmle (by positivity) (by positivity)
  have hBC : C_E' ^ (2 * (m - 1)) *
        ((2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1)) * (m : ℝ)) ≤
      C_E' ^ (2 * m) * (2 * (m : ℝ)) ^ (2 * m) :=
    mul_le_mul hB hC (by positivity) (by positivity)
  calc Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * C_E' ^ (2 * (m - 1)) *
        (2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1)) * Xm * (m : ℝ)
      = (Xp ^ (((m - 1 : ℕ) : ℝ) - 1 / 48) * Xm) *
          (C_E' ^ (2 * (m - 1)) *
            ((2 * ((m - 1 : ℕ) : ℝ)) ^ (2 * (m - 1)) * (m : ℝ))) := by ring
    _ ≤ Xp ^ ((m : ℝ) - 1 / 48) * (C_E' ^ (2 * m) * (2 * (m : ℝ)) ^ (2 * m)) :=
        mul_le_mul hAX hBC (by positivity) (Real.rpow_nonneg hXpnonneg _)
    _ = Xp ^ ((m : ℝ) - 1 / 48) * C_E' ^ (2 * m) * (2 * (m : ℝ)) ^ (2 * m) := by ring

/-- The order-`m - 1` first summand divided by `X_minus^(m-1) · (m-1)!` is
bounded by the order-`m` one divided by `X_minus^m · m!`. -/
lemma term1Prev_le_term1main (C_E' : ℝ) (P m : ℕ) (hm : 3 ≤ m) (hCE : 1 ≤ C_E')
    (hxmpos : 0 < (M4Core.X_minus P m : ℝ)) :
    rhs1PPrev C_E' P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      ≤ rhs1P C_E' P m /
        ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) := by
  have hcore := term1Prev_core_le C_E' P m hm hCE hxmpos
  have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    have h := Nat.factorial_succ (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at h
    exact_mod_cast h
  have hpow : (M4Core.X_minus P m : ℝ) ^ m =
      (M4Core.X_minus P m : ℝ) ^ (m - 1) * (M4Core.X_minus P m : ℝ) := by
    have h := pow_succ (M4Core.X_minus P m : ℝ) (m - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  rw [div_le_div_iff₀
    (by exact mul_pos (pow_pos hxmpos _) (by exact_mod_cast Nat.factorial_pos (m - 1)))
    (by exact mul_pos (pow_pos hxmpos _) (by exact_mod_cast Nat.factorial_pos m)),
    hfac, hpow]
  have hnn : (0 : ℝ) ≤ (M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) :=
    mul_nonneg (pow_nonneg hxmpos.le _) (by exact_mod_cast (Nat.factorial_pos (m - 1)).le)
  have h := mul_le_mul_of_nonneg_right hcore hnn
  calc rhs1PPrev C_E' P m *
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * (M4Core.X_minus P m : ℝ) *
          ((m : ℝ) * ((m - 1).factorial : ℝ)))
      = (rhs1PPrev C_E' P m * (M4Core.X_minus P m : ℝ) * (m : ℝ)) *
          ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by ring
    _ ≤ rhs1P C_E' P m *
          ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := h

/-- Core inequality: the second summand of order `m - 1`, divided by
`P · X_minus^(m-1)`, is bounded by `64 · log(2P) / X_minus`. -/
lemma term2Prev_core_le (P m : ℕ) (hm : 3 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ))
    (hP1 : 1 ≤ P) :
    (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) /
        (M4Core.X_minus P m : ℝ) ^ (m - 1)
      ≤ 64 * Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ) := by
  have hm2 : 2 ≤ m := by omega
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm2 hq
  have hXmle : (M4Core.X_minus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
    exact_mod_cast X_minus_le_X_plus P m
  have hxppos : 0 < (M4Core.X_plus P m : ℝ) := lt_of_lt_of_le hxmpos hXmle
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hP1)
  have hlog_nonneg : 0 ≤ Real.log (2 * (P : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    nlinarith
  have hcore := term2_core_le P m hm2 hq hP1
  have hpow : (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) * (M4Core.X_plus P m : ℝ) ^ 2 =
      (M4Core.X_plus P m : ℝ) ^ (2 * m) := by
    rw [show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
  have hcore' : (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) * (M4Core.X_plus P m : ℝ) ^ 2 *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) ≤
      64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ)) := by
    rw [hpow]; exact hcore
  have hdpos : (0 : ℝ) < (M4Core.X_plus P m : ℝ) ^ 2 * (M4Core.X_minus P m : ℝ) ^ (m - 1) := by
    positivity
  have h1 := div_le_div_of_nonneg_right hcore' hdpos.le
  have e1 : ((M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) * (M4Core.X_plus P m : ℝ) ^ 2 *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)) /
        ((M4Core.X_plus P m : ℝ) ^ 2 * (M4Core.X_minus P m : ℝ) ^ (m - 1))
      = (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) /
        (M4Core.X_minus P m : ℝ) ^ (m - 1) := by
    field_simp [ne_of_gt hxppos, ne_of_gt hxmpos, ne_of_gt hPpos]
  have hpowXm : (M4Core.X_minus P m : ℝ) ^ m =
      (M4Core.X_minus P m : ℝ) ^ (m - 1) * (M4Core.X_minus P m : ℝ) := by
    have h := pow_succ (M4Core.X_minus P m : ℝ) (m - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have e2 : (64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ))) /
        ((M4Core.X_plus P m : ℝ) ^ 2 * (M4Core.X_minus P m : ℝ) ^ (m - 1))
      = 64 * (M4Core.X_minus P m : ℝ) * Real.log (2 * (P : ℝ)) /
        (M4Core.X_plus P m : ℝ) ^ 2 := by
    rw [hpowXm]
    field_simp [ne_of_gt hxppos, ne_of_gt hxmpos]
  have hlast : 64 * (M4Core.X_minus P m : ℝ) * Real.log (2 * (P : ℝ)) /
        (M4Core.X_plus P m : ℝ) ^ 2
      ≤ 64 * Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hxmpos]
    have hsq : (M4Core.X_minus P m : ℝ) ^ 2 ≤ (M4Core.X_plus P m : ℝ) ^ 2 :=
      pow_le_pow_left₀ hxmpos.le hXmle 2
    have hprod := mul_le_mul_of_nonneg_left hsq
      (by positivity : (0 : ℝ) ≤ 64 * Real.log (2 * (P : ℝ)))
    nlinarith [hprod]
  calc (M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) *
        Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) /
        (M4Core.X_minus P m : ℝ) ^ (m - 1)
      = ((M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) * (M4Core.X_plus P m : ℝ) ^ 2 *
          Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)) /
          ((M4Core.X_plus P m : ℝ) ^ 2 * (M4Core.X_minus P m : ℝ) ^ (m - 1)) := e1.symm
    _ ≤ (64 * (M4Core.X_minus P m : ℝ) ^ m * Real.log (2 * (P : ℝ))) /
          ((M4Core.X_plus P m : ℝ) ^ 2 * (M4Core.X_minus P m : ℝ) ^ (m - 1)) := h1
    _ = 64 * (M4Core.X_minus P m : ℝ) * Real.log (2 * (P : ℝ)) /
          (M4Core.X_plus P m : ℝ) ^ 2 := e2
    _ ≤ 64 * Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ) := hlast


/-- The first summand of order `m - 1` is nonnegative. -/
lemma rhs1Prev_nonneg (C_E' : ℝ) (k m : ℕ) (hCE : 0 ≤ C_E') :
    0 ≤ rhs1Prev C_E' k m := by
  unfold rhs1Prev rhs1PPrev
  positivity

/-- The second summand of order `m - 1` is nonnegative. -/
lemma rhs2Prev_nonneg (k m : ℕ)
    (hX : 1 ≤ (M4Core.X_plus (2 ^ k) m : ℝ)) : 0 ≤ rhs2Prev k m := by
  unfold rhs2Prev rhs2PPrev
  apply div_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · positivity
      · positivity
    · apply Real.log_nonneg
      nlinarith [hX]
  · positivity

/-- Uniform (in `m`) bound for the order-`m - 1` first summand, obtained by
comparison with the order-`m` first summand. -/
lemma eventually_term1Prev_uniform (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀)
    (hCE : 1 ≤ C_E') (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 3 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      C₀ * rhs1PPrev C_E' P m /
          ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) ≤
        16 * C₀ * Real.exp (-(Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := by
  filter_upwards [eventually_term1_uniform C₀ C_E' K hC₀ hCE hK,
    M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK] with P hunif hq
  intro m hm hmK
  have hxmpos := X_minus_pos_of_large P m (by omega) (hq m (by omega) hmK)
  have hprev := term1Prev_le_term1main C_E' P m hm hCE hxmpos
  have hmain := hunif m (by omega) hmK
  calc C₀ * rhs1PPrev C_E' P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      = C₀ * (rhs1PPrev C_E' P m /
          ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) := by
        ring
    _ ≤ C₀ * (rhs1P C_E' P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hprev hC₀
    _ = C₀ * rhs1P C_E' P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) := by ring
    _ ≤ 16 * C₀ * Real.exp (-(Real.log (2 * (P : ℝ)) /
          (4 * K * Real.log (Real.log (2 * (P : ℝ))))) / 192) := hmain

/-- Summed bound for the order-`m - 1` first summand. -/
lemma eventually_term1Prev_sum_le (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissiblePrevSet K k,
          C₀ * rhs1Prev C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [h2k.eventually (eventually_term1Prev_uniform C₀ C_E' K hC₀ hCE hK),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ))),
    h2k.eventually (eventually_log_succ_le_exp_s K hK)] with k hunif hT1 hlog
  have hLLpos : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
  have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by positivity
  have hpoint : ∀ m ∈ admissiblePrevSet K k,
      C₀ * rhs1Prev C_E' k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) ≤
        16 * C₀ * Real.exp (-(sTail K k) / 192) := by
    intro m hm
    have hmIcc : m ∈ Finset.Icc 3
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      simpa [admissiblePrevSet] using hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hmIcc).2
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    have := hunif m hm3 hmK
    simpa [rhs1Prev, T, sTail] using this
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((admissiblePrevSet K k).card : ℝ) ≤
      K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1) := by
    have hc := card_admissiblePrevSet_le K k
    rw [max_eq_right hKLnn] at hc
    nlinarith [hK, hc]
  have hcnonneg : 0 ≤ 16 * C₀ * Real.exp (-(sTail K k) / 192) := by positivity
  have step1 : ((admissiblePrevSet K k).card : ℝ) *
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

/-- Pointwise bound for the order-`m - 1` second summand after normalising by
`X_minus^(m-1) · (m-1)!`, reducing it to the geometric weight
`16^(m-2) / (m-2)!`. -/
lemma term2Prev_point (C₀ D : ℝ) (hC₀ : 0 ≤ C₀) (P m : ℕ) (hm : 3 ≤ m)
    (hP1 : 1 ≤ P)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (M4Core.X_minus P m : ℝ))
    (hTle : Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ) ≤ D) :
    C₀ * rhs2PPrev P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      ≤ C₀ * 1024 * D * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
  have hm2 : 2 ≤ m := by omega
  have hxmpos : 0 < (M4Core.X_minus P m : ℝ) := X_minus_pos_of_large P m hm2 hq
  have hXmle : (M4Core.X_minus P m : ℝ) ≤ (M4Core.X_plus P m : ℝ) := by
    exact_mod_cast X_minus_le_X_plus P m
  have hxppos : 0 < (M4Core.X_plus P m : ℝ) := lt_of_lt_of_le hxmpos hXmle
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hP1)
  have hfacpos2 : (0 : ℝ) < ((m - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 2)
  have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have h : (0 : ℕ) < m - 1 := by omega
    exact_mod_cast h
  have hfac2 : ((m - 1).factorial : ℝ) =
      ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
    have h := Nat.factorial_succ (m - 2)
    have hm2' : m - 2 + 1 = m - 1 := by omega
    rw [hm2'] at h
    exact_mod_cast h
  have h16 : (16 : ℝ) ^ (m - 1) = 16 * (16 : ℝ) ^ (m - 2) := by
    have hm2' : m - 1 = (m - 2) + 1 := by omega
    rw [hm2', pow_succ]; ring
  have hEq : rhs2PPrev P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      = (16 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ))) *
        ((M4Core.X_plus P m : ℝ) ^ (2 * (m - 1)) *
          Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ) /
          (M4Core.X_minus P m : ℝ) ^ (m - 1)) := by
    unfold rhs2PPrev
    rw [hfac2, h16]
    field_simp [ne_of_gt hxmpos, ne_of_gt hxppos, ne_of_gt hPpos,
      ne_of_gt hfacpos2, ne_of_gt hm1pos]
  have hRcore := term2Prev_core_le P m hm hq hP1
  have hg : 0 ≤ 16 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by positivity
  have hbound : rhs2PPrev P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      ≤ 16 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) *
        (64 * Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ)) :=
    hEq.le.trans (mul_le_mul_of_nonneg_left hRcore hg)
  have hgoal : 16 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) *
        (64 * Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ))
      = 1024 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) *
        (Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ)) := by ring
  rw [hgoal] at hbound
  have hg' : 0 ≤ 1024 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
    positivity
  have hTb := mul_le_mul_of_nonneg_left hTle hg'
  calc C₀ * rhs2PPrev P m /
        ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))
      = C₀ * (rhs2PPrev P m /
          ((M4Core.X_minus P m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) := by
        ring
    _ ≤ C₀ * (1024 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) *
          (Real.log (2 * (P : ℝ)) / (M4Core.X_minus P m : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound hC₀
    _ ≤ C₀ * (1024 * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) * D) :=
        mul_le_mul_of_nonneg_left hTb hC₀
    _ = C₀ * 1024 * D * ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
        ring

/-- Summed bound for the order-`m - 1` second summand, via the geometric series
`∑ 16^j / j! ≤ exp 16`. -/
lemma eventually_term2Prev_sum_le (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissiblePrevSet K k,
          C₀ * rhs2Prev k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) ≤
        C₀ * 1024 * Real.exp 16 * Real.exp (-(sTail K k) / 384) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [h2k.eventually (M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK),
    h2k.eventually (M4Core.eventually_exp_div_log_le_X_minus K hK),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ))),
    h2k.eventually (eventually_exp_const_mul_log_log_le_exp_s K 1 hK (by norm_num))] with
    k hq hdiv hT1 hDL
  have hLLpos : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
  have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by positivity
  have hsnn : 0 ≤ sTail K k := by
    unfold sTail
    have hTpos : 0 < Real.log (2 * ((2 ^ k : ℕ) : ℝ)) := lt_trans zero_lt_one hT1
    apply div_nonneg hTpos.le
    exact mul_pos (by positivity) hLLpos |>.le
  have hgeom : (∑ m ∈ admissiblePrevSet K k,
        (16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) ≤ Real.exp 16 := by
    have hinj : Set.InjOn (fun m : ℕ => m - 2) (admissiblePrevSet K k) := by
      intro x hx y hy hxy
      have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (by simpa [admissiblePrevSet] using hx)).1
      have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (by simpa [admissiblePrevSet] using hy)).1
      simp only at hxy
      omega
    have hsum_image : (∑ m ∈ admissiblePrevSet K k,
          (16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ))
        = ∑ j ∈ (admissiblePrevSet K k).image (fun m => m - 2),
            (16 : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_image (f := fun j => (16 : ℝ) ^ j / (j.factorial : ℝ)) hinj]
    rw [hsum_image]
    have hsub : (admissiblePrevSet K k).image (fun m => m - 2) ⊆
        Finset.range (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨m, hm, rfl⟩ := hj
      rw [Finset.mem_range]
      have hmIcc : m ∈ Finset.Icc 3
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
        simpa [admissiblePrevSet] using hm
      have hmle : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        (Finset.mem_Icc.mp hmIcc).2
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj hj2 => by
        show (0 : ℝ) ≤ (16 : ℝ) ^ j / (j.factorial : ℝ)
        positivity)
    refine hle.trans ?_
    simpa using Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)
      (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))
  have hpoint : ∀ m ∈ admissiblePrevSet K k,
      C₀ * rhs2Prev k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) ≤
        C₀ * 1024 * Real.exp (-(sTail K k) / 384) *
          ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
    intro m hm
    have hmIcc : m ∈ Finset.Icc 3
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      simpa [admissiblePrevSet] using hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hmIcc).2
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    have hq' := hq m (by omega) hmK
    have hdivm : Real.exp (sTail K k) ≤ (M4Core.X_minus (2 ^ k) m : ℝ) := by
      simpa [sTail] using hdiv m (by omega) hmK
    have hxmpos : 0 < (M4Core.X_minus (2 ^ k) m : ℝ) :=
      X_minus_pos_of_large (2 ^ k) m (by omega) hq'
    have hXminv : (M4Core.X_minus (2 ^ k) m : ℝ)⁻¹ ≤ Real.exp (-(sTail K k)) := by
      have h1 : 1 / (M4Core.X_minus (2 ^ k) m : ℝ) ≤ 1 / (Real.exp (sTail K k)) :=
        one_div_le_one_div_of_le (Real.exp_pos _) hdivm
      simpa [one_div, ← Real.exp_neg] using h1
    have hTpos : 0 < Real.log (2 * ((2 ^ k : ℕ) : ℝ)) := lt_trans zero_lt_one hT1
    have hTs : Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤ Real.exp (sTail K k / 192) := by
      have h := hDL
      rw [one_mul, Real.exp_log hTpos] at h
      simpa [sTail] using h
    have hprod : Real.log (2 * ((2 ^ k : ℕ) : ℝ)) *
          (M4Core.X_minus (2 ^ k) m : ℝ)⁻¹ ≤
        Real.exp (sTail K k / 192) * Real.exp (-(sTail K k)) :=
      mul_le_mul hTs hXminv (by positivity) (Real.exp_pos _).le
    have hcombE : Real.exp (sTail K k / 192) * Real.exp (-(sTail K k)) =
        Real.exp (sTail K k / 192 - sTail K k) := by
      rw [← Real.exp_add]
      congr 1
    have hle384 : Real.exp (sTail K k / 192 - sTail K k) ≤
        Real.exp (-(sTail K k) / 384) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hsnn]
    have hunif : Real.log (2 * ((2 ^ k : ℕ) : ℝ)) /
          (M4Core.X_minus (2 ^ k) m : ℝ) ≤ Real.exp (-(sTail K k) / 384) := by
      rw [div_eq_mul_inv]
      calc Real.log (2 * ((2 ^ k : ℕ) : ℝ)) * (M4Core.X_minus (2 ^ k) m : ℝ)⁻¹
          ≤ Real.exp (sTail K k / 192) * Real.exp (-(sTail K k)) := hprod
        _ = Real.exp (sTail K k / 192 - sTail K k) := hcombE
        _ ≤ Real.exp (-(sTail K k) / 384) := hle384
    simpa [rhs2Prev] using
      term2Prev_point C₀ (Real.exp (-(sTail K k) / 384)) hC₀ (2 ^ k) m hm3
        Nat.one_le_two_pow hq' hunif
  have hsum := Finset.sum_le_sum hpoint
  have hfactor : (∑ m ∈ admissiblePrevSet K k,
        C₀ * 1024 * Real.exp (-(sTail K k) / 384) *
          ((16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)))
      = C₀ * 1024 * Real.exp (-(sTail K k) / 384) *
        (∑ m ∈ admissiblePrevSet K k,
          (16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
    rw [Finset.mul_sum]
  rw [hfactor] at hsum
  calc (∑ m ∈ admissiblePrevSet K k,
        C₀ * rhs2Prev k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      ≤ C₀ * 1024 * Real.exp (-(sTail K k) / 384) *
          (∑ m ∈ admissiblePrevSet K k,
            (16 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ)) := hsum
    _ ≤ C₀ * 1024 * Real.exp (-(sTail K k) / 384) * Real.exp 16 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C₀ * 1024 * Real.exp 16 * Real.exp (-(sTail K k) / 384) := by ring

/-- Eventual upper bound for `deltaTailPrev`. -/
lemma eventually_deltaTailPrev_bound (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop,
      deltaTailPrev C₀ C_E' K k ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) +
          C₀ * 1024 * Real.exp 16 * Real.exp (-(sTail K k) / 384) + 1 / (k + 1) := by
  filter_upwards [eventually_term1Prev_sum_le C₀ C_E' K hC₀ hCE hK,
    eventually_term2Prev_sum_le C₀ K hC₀ hK] with k h1 h2
  unfold deltaTailPrev
  have hsplit : (∑ m ∈ admissiblePrevSet K k,
        C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) =
      (∑ m ∈ admissiblePrevSet K k,
          C₀ * rhs1Prev C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) +
      (∑ m ∈ admissiblePrevSet K k,
          C₀ * rhs2Prev k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_add, add_div]
  rw [hsplit]
  linarith

/-- `deltaTailPrev` tends to zero. -/
theorem tendsto_deltaTailPrev_zero (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) :
    Tendsto (deltaTailPrev C₀ C_E' K) atTop (𝓝 0) := by
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(sTail K k) / 384)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun P : ℕ => Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 384))) atTop (𝓝 0) :=
      M4Core.tendsto_exp_neg_s_zero_const K hK 384 (by norm_num)
    have hcomp := Filter.Tendsto.comp hbase h2k
    simpa [sTail, Function.comp_def, neg_div] using hcomp
  have hk1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hA16 : Tendsto (fun k : ℕ => 16 * C₀ * K * Real.exp (-(sTail K k) / 384))
      atTop (𝓝 0) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (16 * C₀ * K)
  have hA1024 : Tendsto (fun k : ℕ =>
      C₀ * 1024 * Real.exp 16 * Real.exp (-(sTail K k) / 384)) atTop (𝓝 0) := by
    have := hexp.const_mul (C₀ * 1024 * Real.exp 16)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hbound : Tendsto (fun k : ℕ =>
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) +
        C₀ * 1024 * Real.exp 16 * Real.exp (-(sTail K k) / 384) + 1 / (k + 1))
      atTop (𝓝 0) := by
    simpa using (hA16.add hA1024).add hk1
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
    unfold deltaTailPrev
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m hm
      have hmIcc : m ∈ Finset.Icc 3
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
        simpa [admissiblePrevSet] using hm
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
      have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        (Finset.mem_Icc.mp hmIcc).2
      have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
        have hfl : (m : ℝ) ≤
            (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
          exact_mod_cast hmfloor
        have hle := Nat.floor_le hKLnn
        linarith
      have hxp1 : (1 : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) :=
        X_plus_mem_pos (P := 2 ^ k) Nat.one_le_two_pow
      apply div_nonneg
      · exact mul_nonneg hC₀ (add_nonneg
          (rhs1Prev_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2Prev_nonneg k m hxp1))
      · positivity
    · positivity
  · filter_upwards [eventually_deltaTailPrev_bound C₀ C_E' K hC₀ hCE hK] with k hk
    exact hk

/-- `deltaTailPrev` is strictly positive at every scale. -/
lemma deltaTailPrev_pos (C₀ C_E' K : ℝ) (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E')
    (k : ℕ) : 0 < deltaTailPrev C₀ C_E' K k := by
  unfold deltaTailPrev
  have hsum : 0 ≤ ∑ m ∈ admissiblePrevSet K k,
      C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
    apply Finset.sum_nonneg
    intro m hm
    have hmIcc : m ∈ Finset.Icc 3
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      simpa [admissiblePrevSet] using hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    apply div_nonneg
    · exact mul_nonneg (le_of_lt hC₀)
        (add_nonneg (rhs1Prev_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2Prev_nonneg k m (X_plus_mem_pos (P := 2 ^ k) Nat.one_le_two_pow)))
    · exact mul_nonneg (pow_nonneg (by positivity) _) (by positivity)
  have hpos : 0 < (1 : ℝ) / (k + 1) := by positivity
  linarith

/-- Convert the abstract averaged bound into the `cntPrev`/`X_plus` language. -/
lemma prop_bound_cntPrev {A B : ℤ} {C₀ C_E' : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀)
    (k m : ℕ) (hP : P₀ ≤ 2 ^ k) (hm : 3 ≤ m)
    (hX1 : 1 ≤ M4Core.X_plus (2 ^ k) m) (hXP : M4Core.X_plus (2 ^ k) m < 2 ^ k) :
    (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        (cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)
      ≤ C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) := by
  classical
  obtain ⟨-, hb⟩ := hprop (2 ^ k) (m - 1) (M4Core.X_plus (2 ^ k) m) hP
    (by omega : 2 ≤ m - 1) hX1 hXP
  simpa [dyadicGoodPrimes, cntPrev, cntPrevOf, rhs1Prev, rhs2Prev, rhs1PPrev, rhs2PPrev]
    using hb

/-- The normalised `cntPrev` at the true endpoint is bounded by the one at the
upper sandwich endpoint with `X_minus` in the denominator. -/
lemma term_div_le_plus_prev {A B : ℤ} {k p m : ℕ}
    (hp : p ∈ dyadicGoodPrimes A B k)
    (hxmp : (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ)) :
    (cntPrev A B k p m (xn p m) : ℝ) /
        ((xn p m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) ≤
      (cntPrev A B k p m (M4Core.X_plus (2 ^ k) m) : ℝ) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
  classical
  obtain ⟨hPp, hp2P, -, -⟩ := M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp hp).1
  have hxn_ge : M4Core.X_minus (2 ^ k) m ≤ xn p m := xn_ge_X_minus hPp
  have hxn_le : xn p m ≤ M4Core.X_plus (2 ^ k) m := xn_le_X_plus (le_of_lt hp2P)
  have hcnt : (cntPrev A B k p m (xn p m) : ℝ) ≤
      (cntPrev A B k p m (M4Core.X_plus (2 ^ k) m) : ℝ) := by
    exact_mod_cast cntPrev_mono hxn_le
  have hfacpos : (0 : ℝ) < ((m - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  have hdpos : (0 : ℝ) <
      (M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) :=
    mul_pos (pow_pos hxmp (m - 1)) hfacpos
  have hdle : (M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) ≤
      (xn p m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
    have h : (M4Core.X_minus (2 ^ k) m : ℝ) ≤ (xn p m : ℝ) := by exact_mod_cast hxn_ge
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hxmp) h (m - 1))
      (le_of_lt hfacpos)
  exact div_le_div₀ (by positivity) hcnt hdpos hdle

/-- **Averaged Markov input (previous order).** -/
lemma eventually_avgPrev_le_deltaTailPrev {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀) (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop,
      (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissiblePrevSet K k,
            (cntPrev A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      ≤ deltaTailPrev C₀ C_E' K k := by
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
  have hxmpos_of : ∀ m ∈ admissiblePrevSet K k,
      (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ) := by
    intro m hm
    have hmIcc : m ∈ Finset.Icc 3
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      simpa [admissiblePrevSet] using hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hmIcc).2
    have hfloorpos : 0 < Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      lt_of_lt_of_le (by norm_num) (le_trans hm3 hmfloor)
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
    exact X_minus_pos_of_large (2 ^ k) m (by omega) (hq m (by omega) hmK)
  have hB : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissiblePrevSet K k,
            (cntPrev A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      ≤ (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissiblePrevSet K k,
            (cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro m hm
    exact term_div_le_plus_prev (A := A) (B := B) (k := k) (p := p.1) (m := m)
      p.2 (hxmpos_of m hm)
  have hC : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissiblePrevSet K k,
            (cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      ≤ ∑ m ∈ admissiblePrevSet K k,
          C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hmIcc : m ∈ Finset.Icc 3
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) := by
      simpa [admissiblePrevSet] using hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hDpos : (0 : ℝ) <
        (M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) :=
      mul_pos (pow_pos (hxmpos_of m hm) (m - 1))
        (by exact_mod_cast Nat.factorial_pos (m - 1))
    have hPb := prop_bound_cntPrev (A := A) (B := B) (C₀ := C₀) (C_E' := C_E')
      (P₀ := P₀) hprop k m hP0 hm3 (hXplus1 m)
      (X_plus_lt_two_pow k m hk2 (by omega : 2 ≤ m))
    have hfac : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))) =
        ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            (cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
      rw [← Finset.sum_div, mul_div_assoc]
    calc (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
        = ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
            ∑ p ∈ (dyadicGoodPrimes A B k).attach,
              (cntPrev A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := hfac
      _ ≤ (C₀ * (rhs1Prev C_E' k m + rhs2Prev k m)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hPb (le_of_lt hDpos)
  have hD : (∑ m ∈ admissiblePrevSet K k,
        C₀ * (rhs1Prev C_E' k m + rhs2Prev k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      ≤ deltaTailPrev C₀ C_E' K k := by
    unfold deltaTailPrev
    have h1 : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    linarith
  exact le_trans hB (le_trans hC hD)

/-- The summed normalised `cntPrev` over all admissible orders at the true
endpoint. -/
noncomputable def markovPrevN (A B : ℤ) (K : ℝ) (k p : ℕ) : ℝ :=
  ∑ m ∈ admissiblePrevSet K k,
    (cntPrev A B k p m (xn p m) : ℝ) /
      ((xn p m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ))

/-- Average of `markovPrevN` over the good primes of the `k`-th block. -/
noncomputable def markovPrevAvg (A B : ℤ) (K : ℝ) (k : ℕ) : ℝ :=
  (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
    ∑ p ∈ (dyadicGoodPrimes A B k).attach, markovPrevN A B K k p.1

/-- Markov threshold for the previous-order case. -/
noncomputable def markovDeltaPrev (A B : ℤ) (C₀ C_E' K : ℝ) (k : ℕ) : ℝ :=
  max (markovPrevAvg A B K k) (deltaTailPrev C₀ C_E' K k)

/-- Bad primes for the previous-order case. -/
noncomputable def badPrevSet (A B : ℤ) (K : ℝ) (δ : ℕ → ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (dyadicGoodPrimes A B k).filter
    (fun p => ∃ m ∈ admissiblePrevSet K k,
      Real.sqrt (δ k) <
        (cntPrev A B k p m (xn p m) : ℝ) /
          ((xn p m : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)))

/-- **Previous-order factorial-tail bad fraction.**  Under `hNonpaired`, the
fraction of good primes in the `k`-th dyadic block having some admissible
(order `m - 1`) collision count exceeding `√(δ_k)` tends to zero, with the same
explicit threshold construction as the main case. -/
theorem dyadic_factorial_prev_bad_fraction_of_nonpaired
    (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x : Fin (2 * r) → ℤ => ∃ a : ℤ,
          Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (K : ℝ) (hK : 0 < K) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧
      Tendsto (fun k =>
          ((badPrevSet A B K (markovDeltaPrev A B C₀ C_E' K) k).card : ℝ) /
            ((dyadicGoodPrimes A B k).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    M4Energy.prop_dyadic_oddMult_of_nonpaired A B hΔ C_E hC_E hNonpaired
  refine ⟨C₀, C_E', hC₀, hCE, ?_⟩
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
  have hbase : Tendsto (fun k => Real.sqrt (deltaTailPrev C₀ C_E' K k)) atTop (𝓝 0) := by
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
      atTop (𝓝 0) := Filter.Tendsto.congr' heq.symm hbase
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


end EllipticCoverage.M4Collisions
