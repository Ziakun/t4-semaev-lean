-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

# Factorial tail estimates and extra analytic lemmas

This file contains elementary real-analytic estimates used in the factorial
and obstruction assembly.  The headline result here is `geom_tail_sum_le`, the
geometric domination of the factorial tail
`∑_{m = m0}^{M} 16^m · log P / m!` by twice its first term, valid once
`m0 ≥ 32` (so that the term ratio `16 / (m+1)` is at most `1/2`).
-/
module

public import Mathlib

@[expose] public section

namespace EllipticCoverage.M3DensityAssembly

open Finset

/-- Pointwise geometric domination of `16^m / m!` by its value at `m0` times
`(1/2)^(m - m0)`, for `m ≥ m0 ≥ 32`. -/
private lemma pow_div_factorial_le (m0 m : ℕ) (hm0 : 32 ≤ m0) (h : m0 ≤ m) :
    (16 : ℝ) ^ m / (Nat.factorial m : ℝ)
      ≤ (1 / 2 : ℝ) ^ (m - m0) *
          ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) := by
  have hdm : m0 + (m - m0) = m := Nat.add_sub_of_le h
  have aux : ∀ d : ℕ,
      (16 : ℝ) ^ (m0 + d) / (Nat.factorial (m0 + d) : ℝ)
        ≤ (1 / 2 : ℝ) ^ d * ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc]
        have hfac : (Nat.factorial (m0 + d + 1) : ℝ)
            = (Nat.factorial (m0 + d) : ℝ) * ((m0 + d : ℕ) + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hpow : (16 : ℝ) ^ (m0 + d + 1) = (16 : ℝ) ^ (m0 + d) * 16 := by
          rw [pow_succ]
        rw [hpow, hfac]
        have hstep : (16 : ℝ) ^ (m0 + d) * 16 /
              ((Nat.factorial (m0 + d) : ℝ) * (((m0 + d : ℕ) : ℝ) + 1))
            = ((16 : ℝ) ^ (m0 + d) / (Nat.factorial (m0 + d) : ℝ)) *
                (16 / (((m0 + d : ℕ) : ℝ) + 1)) := by
          field_simp
        rw [hstep]
        have hden : (0 : ℝ) < ((m0 + d : ℕ) : ℝ) + 1 := by positivity
        have hfac_le : 16 / (((m0 + d : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ hden]
          have hm0R : (32 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0
          have : (32 : ℝ) ≤ ((m0 + d : ℕ) : ℝ) + 1 := by
            push_cast
            linarith
          linarith
        calc ((16 : ℝ) ^ (m0 + d) / (Nat.factorial (m0 + d) : ℝ)) *
                (16 / (((m0 + d : ℕ) : ℝ) + 1))
            ≤ ((1 / 2 : ℝ) ^ d *
                  ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ))) * (1 / 2) := by
              exact mul_le_mul ih hfac_le (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ (d + 1) *
                ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) := by ring
  calc
    (16 : ℝ) ^ m / (Nat.factorial m : ℝ)
        = (16 : ℝ) ^ (m0 + (m - m0)) /
            (Nat.factorial (m0 + (m - m0)) : ℝ) := by rw [hdm]
    _ ≤ (1 / 2 : ℝ) ^ (m - m0) *
          ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) := aux (m - m0)

/-- Partial sums of `(1/2)^j` are bounded by `2`. -/
private lemma sum_half_shift_le (m0 M : ℕ) (_h : m0 ≤ M) :
    (∑ m ∈ Finset.Icc m0 M, (1 / 2 : ℝ) ^ (m - m0)) ≤ 2 := by
  have hIcc : Finset.Icc m0 M = Finset.Ico m0 (M + 1) := by
    ext k
    simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hshift : ∀ k ∈ Finset.range (M + 1 - m0),
      (1 / 2 : ℝ) ^ (m0 + k - m0) = (1 / 2 : ℝ) ^ k := by
    intro k hk
    rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hshift]
  exact sum_geometric_two_le (M + 1 - m0)

/-- **Geometric domination of the factorial tail.**
For `m0 ≥ 32`, `M ≥ m0`, and `P ≥ 2`,
`∑_{m = m0}^{M} 16^m · log P / m! ≤ 2 · (16^{m0} · log P / m0!)`. -/
theorem geom_tail_sum_le (m0 M : ℕ) (P : ℝ) (hm0 : 32 ≤ m0) (hM : m0 ≤ M)
    (hP : 2 ≤ P) :
    (∑ m ∈ Finset.Icc m0 M, (16 : ℝ) ^ m * Real.log P / (Nat.factorial m : ℝ))
      ≤ 2 * ((16 : ℝ) ^ m0 * Real.log P / (Nat.factorial m0 : ℝ)) := by
  have hlog : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have ha0 : (0 : ℝ) ≤ (16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ) := by positivity
  have hpt : ∀ m ∈ Finset.Icc m0 M,
      (16 : ℝ) ^ m * Real.log P / (Nat.factorial m : ℝ)
        ≤ ((1 / 2 : ℝ) ^ (m - m0) * ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)))
            * Real.log P := by
    intro m hm
    obtain ⟨hm0m, -⟩ := Finset.mem_Icc.1 hm
    have h1 := pow_div_factorial_le m0 m hm0 hm0m
    calc (16 : ℝ) ^ m * Real.log P / (Nat.factorial m : ℝ)
        = ((16 : ℝ) ^ m / (Nat.factorial m : ℝ)) * Real.log P := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (m - m0) *
            ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ))) * Real.log P :=
          mul_le_mul_of_nonneg_right h1 hlog
  calc (∑ m ∈ Finset.Icc m0 M,
          (16 : ℝ) ^ m * Real.log P / (Nat.factorial m : ℝ))
      ≤ ∑ m ∈ Finset.Icc m0 M,
          ((1 / 2 : ℝ) ^ (m - m0) * ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)))
            * Real.log P := Finset.sum_le_sum hpt
    _ = ((∑ m ∈ Finset.Icc m0 M, (1 / 2 : ℝ) ^ (m - m0)) *
          ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ))) * Real.log P := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) * Real.log P *
          (∑ m ∈ Finset.Icc m0 M, (1 / 2 : ℝ) ^ (m - m0)) := by ring
    _ ≤ ((16 : ℝ) ^ m0 / (Nat.factorial m0 : ℝ)) * Real.log P * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_half_shift_le m0 M hM)
        positivity
    _ = 2 * ((16 : ℝ) ^ m0 * Real.log P / (Nat.factorial m0 : ℝ)) := by ring


/-- Stirling's lower bound in the convenient form `(m / e)^m ≤ m!`, for `m ≥ 1`. -/
private lemma factorial_ge_exp_inv (m : ℕ) (hm : 1 ≤ m) :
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

set_option maxHeartbeats 800000 in
/-- **Obstruction bound for multiset counts.**
For `1 ≤ m ≤ X_p`, `f ≤ 2 X_p`, `X_p^m ≤ p` and `Gcard ≥ p/2`,
`choose(f + m - 1, m) / Gcard ≤ 2 · (3e/m)^m`. -/
theorem prop_obstruction (m Xp f p : ℕ) (Gcard : ℝ)
    (hm1 : 1 ≤ m) (hmX : m ≤ Xp) (hf : f ≤ 2 * Xp)
    (hpX : Xp ^ m ≤ p) (hG : (p : ℝ) / 2 ≤ Gcard) :
    (Nat.choose (f + m - 1) m : ℝ) / Gcard
      ≤ 2 * ((3 * Real.exp 1 / (m : ℝ)) ^ m) := by
  have hfacpos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have h3nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hxpos : (0 : ℝ) < ((m : ℝ) / Real.exp 1) ^ m := by
    apply pow_pos
    positivity
  have hratio : (3 : ℝ) ^ m / (Nat.factorial m : ℝ)
      ≤ (3 * Real.exp 1 / (m : ℝ)) ^ m := by
    have htmp : (3 : ℝ) ^ m / (Nat.factorial m : ℝ)
        ≤ (3 : ℝ) ^ m / (((m : ℝ) / Real.exp 1) ^ m) := by
      rw [div_le_div_iff₀ hfacpos hxpos]
      exact mul_le_mul_of_nonneg_left (factorial_ge_exp_inv m hm1) h3nonneg
    have heq : (3 : ℝ) ^ m / (((m : ℝ) / Real.exp 1) ^ m)
        = (3 * Real.exp 1 / (m : ℝ)) ^ m := by
      rw [div_pow, div_pow, mul_pow]
      field_simp
    rwa [heq] at htmp
  by_cases hp0 : p = 0
  · subst hp0
    have hX0 : Xp = 0 := by
      by_contra h
      have hpos : 0 < Xp ^ m := pow_pos (Nat.pos_of_ne_zero h) m
      omega
    subst hX0
    have hf0 : f = 0 := by omega
    subst hf0
    have hch : Nat.choose (0 + m - 1) m = 0 := by
      rw [Nat.choose_eq_zero_of_lt]
      omega
    rw [hch, Nat.cast_zero, zero_div]
    positivity
  · have hpR : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hp0)
    have hGpos : (0 : ℝ) < Gcard := lt_of_lt_of_le (by positivity) hG
    have hchoose : (Nat.choose (f + m - 1) m : ℝ)
        ≤ ((f + m - 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) :=
      Nat.choose_le_pow_div m (f + m - 1)
    have hfm : f + m - 1 ≤ 3 * Xp := by omega
    have hpowm : ((f + m - 1 : ℕ) : ℝ) ^ m ≤ ((3 * Xp : ℕ) : ℝ) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hfm
    have h3Xp : ((3 * Xp : ℕ) : ℝ) ^ m ≤ (3 : ℝ) ^ m * (p : ℝ) := by
      have hcast : ((3 * Xp : ℕ) : ℝ) = (3 : ℝ) * (Xp : ℝ) := by
        push_cast
        ring
      rw [hcast, mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpX) (by positivity)
    have hchoose_le : (Nat.choose (f + m - 1) m : ℝ)
        ≤ (3 : ℝ) ^ m * (p : ℝ) / (Nat.factorial m : ℝ) := by
      refine le_trans hchoose ?_
      exact div_le_div_of_nonneg_right (le_trans hpowm h3Xp) hfacpos.le
    have hstep1 : (Nat.choose (f + m - 1) m : ℝ) / Gcard
        ≤ ((3 : ℝ) ^ m * (p : ℝ) / (Nat.factorial m : ℝ)) / Gcard :=
      div_le_div_of_nonneg_right hchoose_le hGpos.le
    have hstep2 : ((3 : ℝ) ^ m * (p : ℝ) / (Nat.factorial m : ℝ)) / Gcard
        ≤ 2 * (3 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
      rw [div_le_iff₀ hGpos]
      have h2G : (p : ℝ) ≤ 2 * Gcard := by linarith
      calc (3 : ℝ) ^ m * (p : ℝ) / (Nat.factorial m : ℝ)
          = ((3 : ℝ) ^ m / (Nat.factorial m : ℝ)) * (p : ℝ) := by ring
        _ ≤ ((3 : ℝ) ^ m / (Nat.factorial m : ℝ)) * (2 * Gcard) := by
            apply mul_le_mul_of_nonneg_left h2G
            positivity
        _ = 2 * (3 : ℝ) ^ m / (Nat.factorial m : ℝ) * Gcard := by ring
    have hstep3 : 2 * (3 : ℝ) ^ m / (Nat.factorial m : ℝ)
        ≤ 2 * ((3 * Real.exp 1 / (m : ℝ)) ^ m) := by
      have h2 := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * (3 : ℝ) ^ m / (Nat.factorial m : ℝ)
          = 2 * ((3 : ℝ) ^ m / (Nat.factorial m : ℝ)) := by ring
        _ ≤ 2 * ((3 * Real.exp 1 / (m : ℝ)) ^ m) := h2
    exact le_trans hstep1 (le_trans hstep2 hstep3)

set_option maxHeartbeats 800000 in
/-- Lambert-`W` threshold: with `W * exp W = Λ / (16 * exp 1)` and
`m = ⌈Λ / W⌉`, Stirling's lower bound yields
`√(2πm) ≤ m! / (16^m * exp Λ)`. -/
theorem lambert_W_sufficient_threshold
    (Λ W : ℝ) (hΛ : 0 < Λ) (hW : 0 < W)
    (hWdef : W * Real.exp W = Λ / (16 * Real.exp 1))
    (m : ℕ) (hm : m = Nat.ceil (Λ / W)) :
    Real.sqrt (2 * Real.pi * m) ≤
      (Nat.factorial m : ℝ) / ((16 : ℝ) ^ m * Real.exp Λ) := by
  have hWne : W ≠ 0 := ne_of_gt hW
  have hΛeq : Λ = W * Real.exp W * (16 * Real.exp 1) := by
    rw [hWdef]
    field_simp
  have hratio : Λ / W = 16 * Real.exp 1 * Real.exp W := by
    rw [hΛeq]
    field_simp
  have hmge : Λ / W ≤ (m : ℝ) := by
    rw [hm]
    exact Nat.le_ceil _
  have hmposR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hΛ hW) hmge
  have hbasege : 16 * Real.exp 1 * Real.exp W ≤ (m : ℝ) := by
    rw [← hratio]
    exact hmge
  have hWm : Λ ≤ W * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmge hW.le
    rwa [mul_div_cancel₀ Λ hWne] at h
  have hWm' : Λ ≤ (m : ℝ) * W := by simpa [mul_comm] using hWm
  have hpow_ge : (16 * Real.exp 1 * Real.exp W) ^ m ≤ (m : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hbasege m
  have hpow_eq :
      (16 * Real.exp 1 * Real.exp W) ^ m
        = (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]
  have hcore : (16 : ℝ) ^ m * Real.exp Λ
      ≤ ((m : ℝ) / Real.exp 1) ^ m := by
    have h1 : (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W)
        ≤ (m : ℝ) ^ m := by
      rw [← hpow_eq]
      exact hpow_ge
    have h2 : (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ
        ≤ (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.exp_le_exp.mpr hWm'
      · positivity
    have h3 : (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ
        ≤ (m : ℝ) ^ m := le_trans h2 h1
    have h3' : (16 : ℝ) ^ m * Real.exp Λ * Real.exp (m : ℝ)
        ≤ (m : ℝ) ^ m := by
      calc (16 : ℝ) ^ m * Real.exp Λ * Real.exp (m : ℝ)
          = (16 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ := by ring
        _ ≤ (m : ℝ) ^ m := h3
    have h4 : (16 : ℝ) ^ m * Real.exp Λ
        ≤ (m : ℝ) ^ m / Real.exp (m : ℝ) := by
      rw [le_div_iff₀ (Real.exp_pos (m : ℝ))]
      exact h3'
    have hdiv : (m : ℝ) ^ m / Real.exp (m : ℝ)
        = ((m : ℝ) / Real.exp 1) ^ m := by
      rw [div_pow]
      congr 1
      rw [← Real.exp_nat_mul, mul_one]
    rwa [hdiv] at h4
  have hst := Stirling.le_factorial_stirling m
  have hstep : Real.sqrt (2 * Real.pi * (m : ℝ)) * ((16 : ℝ) ^ m * Real.exp Λ)
      ≤ (Nat.factorial m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcore
      (Real.sqrt_nonneg (2 * Real.pi * (m : ℝ)))
    exact le_trans hmul hst
  have hpos : (0 : ℝ) < (16 : ℝ) ^ m * Real.exp Λ := by positivity
  rw [le_div_iff₀ hpos]
  exact hstep

end EllipticCoverage.M3DensityAssembly
