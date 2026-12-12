-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.

# Multiquadratic Galois block decomposition

This file formalizes the character-orthogonality part of Lemma `lem:zero`
in the elliptic-coverage paper: blocks indexed by quadratic characters are
killed by the group order, hence are 2-primary torsion.
-/
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace EllipticCoverage.M2GoodRedTorsion

variable {G : Type*} [Group G] [Fintype G]

/-- A nontrivial character of a finite group has zero sum over the group. -/
lemma char_sum_eq_zero (χ : G →* ℤˣ) (hχ : χ ≠ 1) :
    (∑ g : G, (χ g : ℤ)) = 0 := by
  have hex : ∃ h, χ h ≠ 1 := by
    by_contra h
    apply hχ
    ext g
    by_contra hg
    exact h ⟨g, by simpa using hg⟩
  obtain ⟨h, hh⟩ := hex
  have hh_int : ((χ h : ℤ) - 1) ≠ 0 := by
    intro h0
    apply hh
    apply Units.ext
    have : (χ h : ℤ) = 1 := by omega
    simpa using this
  have hmul : ((χ h : ℤ) - 1) * (∑ g : G, (χ g : ℤ)) = 0 := by
    have h1 : (χ h : ℤ) * (∑ g : G, (χ g : ℤ)) = ∑ g : G, (χ g : ℤ) := by
      calc
        (χ h : ℤ) * (∑ g, (χ g : ℤ)) = ∑ g, (χ h : ℤ) * (χ g : ℤ) := by
          rw [Finset.mul_sum]
        _ = ∑ g, (χ (h * g) : ℤ) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [map_mul, Units.val_mul]
        _ = ∑ g : G, (χ g : ℤ) := by
          exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (by intro x; simp)
    rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hh_int

/-- Orthogonality of distinct quadratic characters. -/
lemma quadratic_sum_orthogonal
    {χ ψ : G →* ℤˣ} (hψ : ∀ g, ψ g * ψ g = 1) (hne : χ ≠ ψ) :
    (∑ g : G, ((χ g : ℤ) * (ψ g : ℤ))) = 0 := by
  have hψψ : ψ * ψ = 1 := by
    ext g
    have := congrArg (fun u : ℤˣ => (u : ℤ)) (hψ g)
    simpa only [MonoidHom.mul_apply, MonoidHom.one_apply, Units.val_mul,
      Units.val_one] using this
  have hprod : χ * ψ ≠ 1 := by
    intro h
    apply hne
    calc
      χ = χ * 1 := by rw [mul_one]
      _ = χ * (ψ * ψ) := by rw [hψψ]
      _ = (χ * ψ) * ψ := by rw [mul_assoc]
      _ = 1 * ψ := by rw [h]
      _ = ψ := by rw [one_mul]
  simpa [MonoidHom.mul_apply, Units.val_mul] using char_sum_eq_zero (χ * ψ) hprod

variable {A ι : Type*} [AddCommGroup A]
  [DistribMulAction G A] [Fintype ι] [DecidableEq ι]

/-- Applying the character projector to the zero-sum relation kills every
other block and multiplies the selected block by the group order. -/
theorem block_sum_smul_zero
    (T : ι → A) (χ : ι → G →* ℤˣ)
    (hT : ∀ j g, g • T j = (χ j g : ℤ) • T j)
    (hsum : ∑ j, T j = 0)
    (horth : ∀ i j, i ≠ j →
      (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) = 0)
    (hquad : ∀ i g, ((χ i g : ℤ) * (χ i g : ℤ)) = 1)
    (i : ι) : (Fintype.card G : ℤ) • T i = 0 := by
  have hmain : (∑ g : G, (χ i g : ℤ) • (g • (∑ j, T j))) = 0 := by
    rw [hsum]
    simp
  have hsplit :
      (∑ g : G, (χ i g : ℤ) • (g • (∑ j, T j)))
        = ∑ j : ι, (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) • T j := by
    calc
      (∑ g : G, (χ i g : ℤ) • (g • (∑ j, T j)))
          = ∑ g : G, (χ i g : ℤ) • (∑ j, g • T j) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [Finset.smul_sum]
      _ = ∑ g : G, ∑ j : ι, (χ i g : ℤ) • (g • T j) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [Finset.smul_sum]
      _ = ∑ j : ι, ∑ g : G, (χ i g : ℤ) • (g • T j) := by
            rw [Finset.sum_comm]
      _ = ∑ j : ι, ∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ)) • T j := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro g _
            rw [hT j g, smul_smul]
      _ = ∑ j : ι, (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) • T j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_smul]
  have hterm : ∀ j : ι,
      (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) • T j
        = if j = i then (Fintype.card G : ℤ) • T i else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      congr 1
      calc
        (∑ g : G, ((χ j g : ℤ) * (χ j g : ℤ))) = ∑ g : G, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [hquad]
        _ = (Fintype.card G : ℤ) := by simp
    · simp only [hji, ↓reduceIte]
      rw [horth i j (by exact fun h => hji h.symm)]
      simp
  have hcalc :
      (∑ j : ι, (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) • T j)
        = (Fintype.card G : ℤ) • T i := by
    calc
      (∑ j : ι, (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) • T j)
          = ∑ j : ι, if j = i then (Fintype.card G : ℤ) • T i else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hterm]
      _ = (Fintype.card G : ℤ) • T i := by simp
  rw [← hcalc, ← hsplit]
  exact hmain

/-- The order of every block sum divides the group order. -/
theorem block_sum_addOrderOf_dvd_card
    (T : ι → A) (χ : ι → G →* ℤˣ)
    (hT : ∀ j g, g • T j = (χ j g : ℤ) • T j)
    (hsum : ∑ j, T j = 0)
    (horth : ∀ i j, i ≠ j →
      (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) = 0)
    (hquad : ∀ i g, ((χ i g : ℤ) * (χ i g : ℤ)) = 1)
    (i : ι) : addOrderOf (T i) ∣ Fintype.card G := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [← natCast_zsmul]
  exact block_sum_smul_zero T χ hT hsum horth hquad i

/-- If the Galois group has order `2^r`, every block sum has order a power
of two dividing `2^r`; hence it is 2-primary torsion. -/
theorem block_sum_two_power_order
    (T : ι → A) (χ : ι → G →* ℤˣ)
    (hT : ∀ j g, g • T j = (χ j g : ℤ) • T j)
    (hsum : ∑ j, T j = 0)
    (horth : ∀ i j, i ≠ j →
      (∑ g : G, ((χ i g : ℤ) * (χ j g : ℤ))) = 0)
    (hquad : ∀ i g, ((χ i g : ℤ) * (χ i g : ℤ)) = 1)
    {r : ℕ} (hcard : Fintype.card G = 2 ^ r) (i : ι) :
    ∃ k ≤ r, addOrderOf (T i) = 2 ^ k := by
  have hdvd := block_sum_addOrderOf_dvd_card T χ hT hsum horth hquad i
  rw [hcard] at hdvd
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

/-- The sharpened bucket estimate used after grouping by quadratic classes:
the large-class bound is at most the uniform square-root bound. -/
theorem bucket_bound_uniform
    {N : ℤ → ℝ} {C X δ : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X) (hδ : 0 < δ)
    (hsmall : ∀ d : ℤ, |(d : ℝ)| ≤ X ^ (1 / 4 : ℝ) → N d ≤ C * Real.sqrt X)
    (hlarge : ∀ d : ℤ, X ^ (1 / 4 : ℝ) < |(d : ℝ)| →
      N d ≤ C * X ^ (1 / 2 - δ))
    (d : ℤ) : N d ≤ C * Real.sqrt X := by
  by_cases hd : |(d : ℝ)| ≤ X ^ (1 / 4 : ℝ)
  · exact hsmall d hd
  · have hd' : X ^ (1 / 4 : ℝ) < |(d : ℝ)| := lt_of_not_ge hd
    refine le_trans (hlarge d hd') ?_
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

end EllipticCoverage.M2GoodRedTorsion
