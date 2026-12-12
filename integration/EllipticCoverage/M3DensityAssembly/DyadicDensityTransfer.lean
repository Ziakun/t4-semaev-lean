-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

# Dyadic-to-natural prime-density transfer

This file formalizes dyadic-to-natural prime-density transfer.  The main result
`dyadic_exception_to_density_one` upgrades a bound on the exceptional fraction
at dyadic endpoints `2 ^ k` to the natural (non-dyadic) prime density, using a
Chebyshev-type comparison between `π (2 ^ k)` and `π (2 ^ (k + 1))` to absorb
the trailing partial block `[2 ^ k, N]`.

The Chebyshev input is isolated in the explicit hypothesis `hCheb`; it is the
standard estimate supplied by the arithmetic sibling module.  The remaining
argument is elementary and fully formalized here.
-/
module

public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity

@[expose] public section

namespace EllipticCoverage.M3DensityAssembly

open Finset Filter
open scoped Topology

lemma primeUpTo_mono {N M : ℕ} (h : N ≤ M) : primeUpTo N ⊆ primeUpTo M := by
  intro p hp
  rw [mem_primeUpTo] at hp ⊢
  exact ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hp.1).1, le_trans (Finset.mem_Icc.1 hp.1).2 h⟩,
    hp.2⟩

lemma card_primeUpTo_mono {N M : ℕ} (h : N ≤ M) :
    (primeUpTo N).card ≤ (primeUpTo M).card :=
  Finset.card_le_card (primeUpTo_mono h)

lemma primesInUpTo_mono (S : Set ℕ) {N M : ℕ} (h : N ≤ M) :
    primesInUpTo S N ⊆ primesInUpTo S M := by
  intro p hp
  rw [mem_primesInUpTo] at hp ⊢
  exact ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hp.1).1, le_trans (Finset.mem_Icc.1 hp.1).2 h⟩,
    hp.2⟩

lemma badUpTo_mono (S : Set ℕ) {N M : ℕ} (h : N ≤ M) :
    badUpTo S N ≤ badUpTo S M := by
  rw [badUpTo_eq_card_sdiff, badUpTo_eq_card_sdiff]
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_sdiff] at hp ⊢
  refine ⟨primeUpTo_mono h hp.1, ?_⟩
  intro hpin
  rw [mem_primesInUpTo] at hpin
  have hpI : p ∈ Finset.Icc 1 N := (mem_primeUpTo.1 hp.1).1
  exact hp.2 (by rw [mem_primesInUpTo]; exact ⟨hpI, hpin.2.1, hpin.2.2⟩)

lemma le_two_pow : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega

lemma tendsto_log2_atTop : Tendsto (fun N : ℕ => Nat.log2 N) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone ?_ ?_
  · intro a b hab
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right hab
  · intro b
    refine ⟨2 ^ b, ?_⟩
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (b := 2) (by norm_num) le_rfl

lemma eventually_primeUpTo_pow_two_card_pos :
    ∀ᶠ k : ℕ in atTop, 0 < (primeUpTo (2 ^ k)).card := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 eventually_primeUpTo_card_pos
  filter_upwards [eventually_ge_atTop N₀] with k hk
  exact hN₀ (2 ^ k) (le_trans hk (le_two_pow k))

/-- **Dyadic-to-natural transfer.**  Let `E` be a set of exceptional primes.
Suppose that at the dyadic endpoints the relative frequency of `E` tends to
zero, and suppose the Chebyshev comparison
`π (2 ^ (k+1)) ≤ C * π (2 ^ k)` holds eventually with `C > 0`.  Then the
complement of `E` has natural prime density one.

The hypothesis `hd` is the cumulative form of the per-dyadic-block condition:
`badUpTo Eᶜ (2 ^ k) / π (2 ^ k) → 0`.  The trailing partial block
`[2 ^ k, N]` with `2 ^ k ≤ N < 2 ^ (k+1)` is handled by monotonicity of
`badUpTo` together with `hCheb`. -/
theorem dyadic_exception_to_density_one (E : Set ℕ) (C : ℝ) (hC : 0 < C)
    (hCheb : ∀ᶠ k : ℕ in atTop,
      ((primeUpTo (2 ^ (k + 1))).card : ℝ) ≤ C * ((primeUpTo (2 ^ k)).card : ℝ))
    (hd : Tendsto
      (fun k : ℕ => (badUpTo Eᶜ (2 ^ k) : ℝ) / ((primeUpTo (2 ^ k)).card : ℝ))
      atTop (nhds 0)) :
    HasPrimeDensityOne Eᶜ := by
  rw [hasPrimeDensityOne_iff_badUpTo_tendsto_zero]
  set r : ℕ → ℝ := fun k =>
    (badUpTo Eᶜ (2 ^ k) : ℝ) / ((primeUpTo (2 ^ k)).card : ℝ) with hr
  have hd' : Tendsto r atTop (nhds 0) := hd
  have hrshift : Tendsto (fun N : ℕ => r (Nat.log2 N + 1)) atTop (nhds 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hd').comp tendsto_log2_atTop
  have hupper : Tendsto (fun N : ℕ => C * r (Nat.log2 N + 1)) atTop (nhds 0) := by
    simpa using hrshift.const_mul C
  have hChebN : ∀ᶠ N : ℕ in atTop,
      ((primeUpTo (2 ^ (Nat.log2 N + 1))).card : ℝ)
        ≤ C * ((primeUpTo (2 ^ (Nat.log2 N))).card : ℝ) :=
    tendsto_log2_atTop.eventually hCheb
  have hposN : ∀ᶠ N : ℕ in atTop, 0 < (primeUpTo (2 ^ (Nat.log2 N))).card :=
    tendsto_log2_atTop.eventually eventually_primeUpTo_pow_two_card_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun N => (badUpTo Eᶜ N : ℝ) / ((primeUpTo N).card : ℝ))
    (g := fun _ => (0 : ℝ))
    (h := fun N => C * r (Nat.log2 N + 1)) tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 2, hChebN, hposN] with N hN hcheb hposK
    set K := Nat.log2 N with hKdef
    have hKlog : K = Nat.log 2 N := by rw [hKdef, Nat.log2_eq_log_two]
    have hpowK : 2 ^ K ≤ N := by
      rw [hKlog]
      exact (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (by omega)).1 le_rfl
    have hNlt : N < 2 ^ (K + 1) := by
      rw [hKlog]
      simpa [Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    have hbad : badUpTo Eᶜ N ≤ badUpTo Eᶜ (2 ^ (K + 1)) :=
      badUpTo_mono Eᶜ (le_of_lt hNlt)
    have hbad0 : (0 : ℝ) ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) := by positivity
    have hCpos : (0 : ℝ) ≤ C := le_of_lt hC
    have hchebK : ((primeUpTo (2 ^ (K + 1))).card : ℝ)
        ≤ C * ((primeUpTo (2 ^ K)).card : ℝ) := by
      simpa [hKdef] using hcheb
    have hposK1 : (0 : ℝ) < (primeUpTo (2 ^ (K + 1))).card := by
      have hcard : 0 < (primeUpTo (2 ^ (K + 1))).card := by
        obtain ⟨p, hp⟩ := Finset.card_pos.1 hposK
        refine Finset.card_pos.2 ⟨p, ?_⟩
        exact primeUpTo_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) hp
      exact_mod_cast hcard
    have hnum : (badUpTo Eᶜ N : ℝ) ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) := by
      exact_mod_cast hbad
    have hstep1 : (badUpTo Eᶜ N : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo N).card : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hden : ((primeUpTo (2 ^ K)).card : ℝ) ≤ ((primeUpTo N).card : ℝ) := by
      exact_mod_cast card_primeUpTo_mono hpowK
    have hstep2 : (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo (2 ^ K)).card : ℝ) :=
      div_le_div_of_nonneg_left hbad0 (by positivity) hden
    have hstep3 : (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo (2 ^ K)).card : ℝ)
        ≤ C * r (K + 1) := by
      rw [hr]
      simp only
      rw [← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) hposK1]
      nlinarith [hchebK, hbad0, hCpos]
    calc (badUpTo Eᶜ N : ℝ) / ((primeUpTo N).card : ℝ)
        ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo N).card : ℝ) := hstep1
      _ ≤ (badUpTo Eᶜ (2 ^ (K + 1)) : ℝ) / ((primeUpTo (2 ^ K)).card : ℝ) := hstep2
      _ ≤ C * r (K + 1) := hstep3

/-- **Diagonalization.**  For an increasing family of sets each of prime density
one, the first member already has density one and is contained in every later
member.  (For a *decreasing* family, strict containment is false in general
since the intersection can have density zero; see
`diagonalize_decreasing_density_one` for eventual containment.) -/
theorem diagonalize_density_one (S : ℕ → Set ℕ) (hmono : Monotone S)
    (hdens : ∀ n, HasPrimeDensityOne (S n)) :
    ∃ S' : Set ℕ, HasPrimeDensityOne S' ∧ ∀ n, S' ⊆ S n :=
  ⟨S 0, hdens 0, fun n => hmono (Nat.zero_le n)⟩

end EllipticCoverage.M3DensityAssembly
