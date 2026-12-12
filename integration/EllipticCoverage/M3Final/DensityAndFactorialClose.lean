-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

# Density transfer and factorial-tail wiring

This file wires the density-transfer and factorial-tail components:

* wires the already-proved density engine
  (`dyadic_block_fractions_to_density_one`,
  `diagonalize_decreasing_density_one`,
  `hasPrimeDensityOne_inter`, `hasPrimeDensityOne_of_eventually_subset`) into a
  single assembly interface, and
* records the factorial-tail and obstruction estimates
  (`geom_tail_sum_le`, `prop_obstruction`, `lambert_W_sufficient_threshold`)
  under stable names, together with one genuinely new lemma,
  `exists_factorial_dominates_exp`, which supplies the *eventual* factorial
  domination `16^m · e^Λ ≤ m!` used by the obstruction argument.

The remaining gap of the paper's `prop:size` — replacing the crude
Pólya–Vinogradov off-diagonal bound in `curve_bucket_second_moment_le` by a
Burgess-type input — is **not** bridged here; see `README.md`.
-/
module

public import EllipticCoverage.M3Final.SizeChebyshevClose
public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity
public import EllipticCoverage.M3DensityAssembly.DyadicDensityTransfer
public import EllipticCoverage.M3DensityAssembly.DyadicBlockSum
public import EllipticCoverage.M3DensityAssembly.FactorialAndExtraTheorems
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

namespace EllipticCoverage.M3Final

open Filter
open scoped Topology

/-! ## Density-transfer wiring -/

/-- **Dyadic block transfer (wired).**  If the exceptional fraction in every
dyadic block tends to zero and `π (2^(k+1)) ≤ C · π (2^k)` eventually, then the
good set `Eᶜ` has natural prime density one. -/
theorem density_one_from_dyadic_energy (E : Set ℕ) (C : ℝ) (hC : 0 < C)
    (hCheb : ∀ᶠ k : ℕ in atTop,
      ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ (k + 1))).card : ℝ)
        ≤ C * ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ k)).card : ℝ))
    (hfreq : Tendsto (fun k : ℕ =>
      (EllipticCoverage.M3DensityAssembly.blockBadCount E k : ℝ) /
      (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0)) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne Eᶜ :=
    EllipticCoverage.M3DensityAssembly.dyadic_block_fractions_to_density_one
    E C hC hCheb hfreq

/-- **Diagonalization (wired).**  A decreasing family of prime-density-one sets
has a single prime-density-one set that is eventually contained in each
member. -/
theorem density_one_diagonalize (S : ℕ → Set ℕ)
    (hmono : ∀ n, S (n + 1) ⊆ S n)
    (hdens : ∀ n, EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne (S n)) :
    ∃ S_diag : Set ℕ,
      EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne S_diag ∧
        ∀ n, ∃ N_n : ℕ, ∀ p : ℕ, N_n ≤ p → p ∈ S_diag → p ∈ S n :=
  EllipticCoverage.M3DensityAssembly.diagonalize_decreasing_density_one
    S hmono hdens

/-- **Finite intersections (wired).**  A finite intersection of prime-density-one
sets has prime density one. -/
theorem density_one_finset_inter {ι : Type*} (s : Finset ι) (S : ι → Set ℕ)
    (hS : ∀ i ∈ s, EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne (S i)) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne (⋂ i ∈ s, S i) :=
  EllipticCoverage.M3DensityAssembly.hasPrimeDensityOne_finset_inter s S hS

/-- **Eventual containment (wired).**  If `S` has prime density one and is
eventually contained in `T`, then `T` has prime density one. -/
theorem density_one_of_eventually_subset {S T : Set ℕ}
    (hST : ∀ᶠ p : ℕ in atTop, p ∈ S → p ∈ T)
    (hS : EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne S) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne T :=
  EllipticCoverage.M3DensityAssembly.hasPrimeDensityOne_of_eventually_subset hST hS

/-! ## Chebyshev control of the dyadic prime ratio -/

/-- Upper bound for `π (N)` from Chebyshev's bound `θ (N) ≤ C · N`.

Split the primes at `√N`: `θ` charges at least `(1/2) log N` to each prime
above `√N`, while the primes at or below `√N` number at most `√N`. -/
theorem primeUpTo_card_le_theta (C : ℝ)
    (hθ : ∀ x : ℕ,
      ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) ≤ C * (x : ℝ))
    (N : ℕ) (hN : 2 ≤ N) :
    ((EllipticCoverage.M3DensityAssembly.primeUpTo N).card : ℝ)
      ≤ 2 * C * (N : ℝ) / Real.log (N : ℝ) + Real.sqrt (N : ℝ) + 1 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set s : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime with hs
  set t : Finset ℕ := s.filter (fun p => Real.sqrt (N : ℝ) < (p : ℝ)) with ht
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hsdef : EllipticCoverage.M3DensityAssembly.primeUpTo N = s := by
    rw [hs, EllipticCoverage.M3DensityAssembly.primeUpTo]
  have hlow1 : ∑ p ∈ t, Real.log (p : ℝ) ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hts ?_
    intro p hpS _
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hpS).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
  have hlow2 : ∑ p ∈ t, (Real.log (N : ℝ) / 2) ≤ ∑ p ∈ t, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpgt : Real.sqrt (N : ℝ) < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hpgt.le
    rwa [Real.log_sqrt (le_of_lt hNpos)] at hlog
  have hconst : ∑ p ∈ t, (Real.log (N : ℝ) / 2)
      = (t.card : ℝ) * (Real.log (N : ℝ) / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have htcard : (t.card : ℝ) ≤ 2 * C * (N : ℝ) / Real.log (N : ℝ) := by
    have hmul : (t.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ C * (N : ℝ) := by
      rw [← hconst]
      exact le_trans hlow2 (le_trans hlow1 (hθ N))
    rw [le_div_iff₀ hlogN]
    nlinarith [hmul]
  have hsmall_sub : s \ t ⊆ Finset.range (Nat.sqrt N + 1) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hps, hpt⟩ := hp
    rw [Finset.mem_range]
    have hpnot : ¬ Real.sqrt (N : ℝ) < (p : ℝ) := by
      intro h
      exact hpt (by rw [ht]; exact Finset.mem_filter.mpr ⟨hps, h⟩)
    have hple : (p : ℝ) ≤ Real.sqrt (N : ℝ) := le_of_not_gt hpnot
    have hp2 : (p : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hple 2
    rw [Real.sq_sqrt (le_of_lt hNpos)] at hp2
    have hp2' : p * p ≤ N := by
      have h : p ^ 2 ≤ N := by exact_mod_cast hp2
      simpa [pow_two] using h
    have : p ≤ Nat.sqrt N := (Nat.le_sqrt).2 hp2'
    omega
  have hsmall : ((s \ t).card : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
    have h1 : (s \ t).card ≤ Nat.sqrt N + 1 := by
      have := Finset.card_le_card hsmall_sub
      rwa [Finset.card_range] at this
    have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
        have h := Nat.sqrt_le N
        have h' : ((Nat.sqrt N : ℝ)) * ((Nat.sqrt N : ℝ)) ≤ (N : ℝ) := by
          exact_mod_cast h
        simpa [pow_two] using h'
      have hmono := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt N : ℝ))] at hmono
    have h1' : ((s \ t).card : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hcard_s : s.card = t.card + (s \ t).card := by
    have hdiff : (s \ t).card = s.card - t.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hts]
    have hle := Finset.card_le_card hts
    omega
  have hsum : (s.card : ℝ) = (t.card : ℝ) + ((s \ t).card : ℝ) := by
    rw [hcard_s]; push_cast; ring
  calc ((EllipticCoverage.M3DensityAssembly.primeUpTo N).card : ℝ)
      = (s.card : ℝ) := by rw [hsdef]
    _ = (t.card : ℝ) + ((s \ t).card : ℝ) := hsum
    _ ≤ 2 * C * (N : ℝ) / Real.log (N : ℝ) + (Real.sqrt (N : ℝ) + 1) :=
        add_le_add htcard hsmall
    _ = 2 * C * (N : ℝ) / Real.log (N : ℝ) + Real.sqrt (N : ℝ) + 1 := by ring

/-- The dyadic prime-count ratio `π (2^(k+1)) / π (2^k)` is eventually bounded.

Upper bound `π (2P) ≤ 2C·(2P)/log(2P) + √(2P) + 1` comes from Chebyshev's `θ`.
Lower bound `π (P) ≥ P/(16 log P)` comes from `dyadic_prime_count_lower` at
`P/2`.  The `√(2P)` term, divided by `P/log P`, is `O (log P / √P) = O (1)`. -/
theorem dyadic_pi_ratio_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ (k + 1))).card : ℝ)
        ≤ C * ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ k)).card : ℝ) := by
  obtain ⟨Cθ, hCθ, hθ⟩ := EllipticCoverage.M3HasseChebyshev.chebyshev_theta_le
  refine ⟨128 * Cθ + 128, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 20] with k hk
  set P : ℕ := 2 ^ k with hPk
  have hP2 : 2 ≤ P := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP2r : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hlogP : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hP_ge : 400000 ≤ P / 2 := by
    have hk20 : 2 ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 400000 ≤ 2 ^ 20 / 2 := by norm_num
    exact le_trans h2 (Nat.div_le_div_right hk20)
  -- lower bound on `π P`
  have hlower : (1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)
      ≤ ((EllipticCoverage.M3DensityAssembly.primeUpTo P).card : ℝ) := by
    set Q : ℕ := P / 2 with hQ
    have hinc := IEANTN.Chebyshev.dyadic_prime_count_lower Q hP_ge
    have hsub : (Finset.filter Nat.Prime (Finset.Ioc Q (2 * Q)))
        ⊆ (Finset.filter Nat.Prime (Finset.Ioc Q P)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      have : 2 * Q ≤ P := by
        rw [hQ]
        have := Nat.div_add_mod P 2
        have hmod : P % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
      omega
    have hcard_le : (Finset.filter Nat.Prime (Finset.Ioc Q (2 * Q))).card
        ≤ ((EllipticCoverage.M3DensityAssembly.primeUpTo P).card) := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [EllipticCoverage.M3DensityAssembly.primeUpTo]
      refine Finset.card_le_card ?_
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hinc' : (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)
        ≤ ((EllipticCoverage.M3DensityAssembly.primeUpTo P).card : ℝ) :=
      le_trans hinc (by exact_mod_cast hcard_le)
    have hQpos : (0 : ℝ) < (Q : ℝ) := by
      have : 0 < Q := by omega
      exact_mod_cast this
    have hlogQ : 0 < Real.log (Q : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
    have hQle : (Q : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.div_le_self P 2)
    have hlogQP : Real.log (Q : ℝ) ≤ Real.log (P : ℝ) := Real.log_le_log hQpos hQle
    have hP4Q : (P : ℝ) ≤ 4 * (Q : ℝ) := by
      have hnat : P ≤ 4 * Q := by
        have h1 : P ≤ 2 * Q + 1 := by
          have := Nat.div_add_mod P 2
          have hmod : P % 2 < 2 := Nat.mod_lt _ (by norm_num)
          omega
        have hQ1 : 1 ≤ Q := by omega
        omega
      exact_mod_cast hnat
    have hstep : (1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)
        ≤ (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) := by
      have hA : (1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)
          ≤ (1 / 16 : ℝ) * (P : ℝ) / Real.log (Q : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogQ hlogQP
      have hB : (1 / 16 : ℝ) * (P : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) := by
        nlinarith [hP4Q]
      have hC : (1 / 16 : ℝ) * (P : ℝ) / Real.log (Q : ℝ)
          ≤ (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) :=
        div_le_div_of_nonneg_right hB (le_of_lt hlogQ)
      exact le_trans hA hC
    exact le_trans hstep hinc'
  -- upper bound on `π (2P)`
  have h2P : 2 * P = 2 ^ (k + 1) := by rw [hPk, pow_succ]; ring
  have hlog_le_sqrt : Real.log (P : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
    have hsqrtpos : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr hPpos
    have hlog := Real.log_le_sub_one_of_pos hsqrtpos
    calc Real.log (P : ℝ) = 2 * Real.log (Real.sqrt (P : ℝ)) := by
          rw [Real.log_sqrt (le_of_lt hPpos)]; ring
      _ ≤ 2 * (Real.sqrt (P : ℝ) - 1) := by linarith
      _ ≤ 2 * Real.sqrt (P : ℝ) := by linarith
  have hlog2P : Real.log (P : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
    refine Real.log_le_log hPpos ?_
    nlinarith [hPpos]
  have hupper : ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 * P)).card : ℝ)
      ≤ 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) + 2 * Real.sqrt (2 * (P : ℝ)) := by
    have hb := primeUpTo_card_le_theta Cθ hθ (2 * P) (by omega)
    have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
    rw [hcast] at hb
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (2 * (P : ℝ)) := by
      rw [Real.one_le_sqrt]; linarith [hP2r]
    have this : 2 * Cθ * (2 * (P : ℝ)) / Real.log (2 * (P : ℝ))
        = 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) := by ring
    rw [this] at hb
    have htwo_sqrt : Real.sqrt (2 * (P : ℝ)) + 1 ≤ 2 * Real.sqrt (2 * (P : ℝ)) := by
      linarith [hsqrt1]
    linarith [hb, htwo_sqrt]
  -- assemble
  have hE : (0 : ℝ) < (1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by positivity
  have hterm1 : 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ))
      ≤ 64 * Cθ * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := by
    have heq : 64 * Cθ * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ))
        = 4 * Cθ * (P : ℝ) / Real.log (P : ℝ) := by field_simp; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hlogP hlog2P
  have hterm2 : 2 * Real.sqrt (2 * (P : ℝ))
      ≤ 64 * Real.sqrt 2 * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := by
    have heq : 64 * Real.sqrt 2 * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ))
        = 4 * Real.sqrt 2 * (P : ℝ) / Real.log (P : ℝ) := by field_simp; ring
    rw [heq, le_div_iff₀ hlogP]
    have hsq : 2 * Real.sqrt (2 * (P : ℝ)) * Real.log (P : ℝ)
        ≤ 2 * Real.sqrt (2 * (P : ℝ)) * (2 * Real.sqrt (P : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity)
    have hprod : 2 * Real.sqrt (2 * (P : ℝ)) * (2 * Real.sqrt (P : ℝ))
        = 4 * Real.sqrt 2 * (P : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
      rw [Real.sq_sqrt (le_of_lt hPpos)]
    linarith
  have hkey : 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) + 2 * Real.sqrt (2 * (P : ℝ))
      ≤ (128 * Cθ + 128) * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := by
    have hE' : 0 ≤ (1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := le_of_lt hE
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg 2, h]
    have hcoef : 64 * Cθ + 64 * Real.sqrt 2 ≤ 128 * Cθ + 128 := by
      nlinarith [hCθ, hsqrt2]
    have hmul := mul_le_mul_of_nonneg_right hcoef hE'
    have hsum : 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) + 2 * Real.sqrt (2 * (P : ℝ))
        ≤ 64 * Cθ * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ))
          + 64 * Real.sqrt 2 * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := by
      linarith [hterm1, hterm2]
    calc 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) + 2 * Real.sqrt (2 * (P : ℝ))
        ≤ 64 * Cθ * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ))
          + 64 * Real.sqrt 2 * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := hsum
      _ = (64 * Cθ + 64 * Real.sqrt 2)
          * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := by ring
      _ ≤ (128 * Cθ + 128) * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := hmul
  calc ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ (k + 1))).card : ℝ)
      = ((EllipticCoverage.M3DensityAssembly.primeUpTo (2 * P)).card : ℝ) := by rw [h2P]
    _ ≤ 4 * Cθ * (P : ℝ) / Real.log (2 * (P : ℝ)) + 2 * Real.sqrt (2 * (P : ℝ)) := hupper
    _ ≤ (128 * Cθ + 128) * ((1 / 16 : ℝ) * (P : ℝ) / Real.log (P : ℝ)) := hkey
    _ ≤ (128 * Cθ + 128)
          * ((EllipticCoverage.M3DensityAssembly.primeUpTo P).card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlower (by positivity)

/-- **Dyadic block transfer, unconditional Chebyshev input.**  The dyadic
prime-count ratio hypothesis is discharged by `dyadic_pi_ratio_bounded`, so only
the per-block exceptional-fraction limit remains as input. -/
theorem density_one_from_dyadic_energy_unconditional (E : Set ℕ)
    (hfreq : Tendsto (fun k : ℕ =>
      (EllipticCoverage.M3DensityAssembly.blockBadCount E k : ℝ) /
      (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0)) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne Eᶜ := by
  obtain ⟨C, hC, hCheb⟩ := dyadic_pi_ratio_bounded
  exact density_one_from_dyadic_energy E C hC hCheb hfreq

/-! ## Factorial tail and obstruction estimates -/

/-- **Geometric domination of the factorial tail (wired).** -/
theorem geometric_tail_bound (m0 M : ℕ) (P : ℝ) (hm0 : 32 ≤ m0) (hM : m0 ≤ M)
    (hP : 2 ≤ P) :
    (∑ m ∈ Finset.Icc m0 M,
        (16 : ℝ) ^ m * Real.log P / (Nat.factorial m : ℝ))
      ≤ 2 * ((16 : ℝ) ^ m0 * Real.log P / (Nat.factorial m0 : ℝ)) :=
  EllipticCoverage.M3DensityAssembly.geom_tail_sum_le m0 M P hm0 hM hP

/-- **Obstruction bound for multiset counts (wired).** -/
theorem obstruction_multiset_bound (m Xp f p : ℕ) (Gcard : ℝ)
    (hm1 : 1 ≤ m) (hmX : m ≤ Xp) (hf : f ≤ 2 * Xp)
    (hpX : Xp ^ m ≤ p) (hG : (p : ℝ) / 2 ≤ Gcard) :
    (Nat.choose (f + m - 1) m : ℝ) / Gcard
      ≤ 2 * ((3 * Real.exp 1 / (m : ℝ)) ^ m) :=
  EllipticCoverage.M3DensityAssembly.prop_obstruction m Xp f p Gcard
    hm1 hmX hf hpX hG

/-- **Lambert-`W` factorial threshold (wired).** -/
theorem lambert_w_factorial_threshold (Λ W : ℝ) (hΛ : 0 < Λ) (hW : 0 < W)
    (hWdef : W * Real.exp W = Λ / (16 * Real.exp 1))
    (m : ℕ) (hm : m = Nat.ceil (Λ / W)) :
    Real.sqrt (2 * Real.pi * m) ≤
      (Nat.factorial m : ℝ) / ((16 : ℝ) ^ m * Real.exp Λ) :=
  EllipticCoverage.M3DensityAssembly.lambert_W_sufficient_threshold
    Λ W hΛ hW hWdef m hm

/-- **Eventual factorial domination of any fixed exponential.**
For every `Λ : ℝ` there is `m0` such that `16^m · e^Λ ≤ m!` for all `m ≥ m0`.

This is the "for `m ≥ 42` the factorial beats `16^m log p`" step of the
obstruction argument, isolated from the explicit constant.  The proof uses
Stirling's lower bound `√(2πm)·(m/e)^m ≤ m!`; for `m` large enough the base
`m/(16e)` exceeds `2`, so `(m/e)^m ≥ 16^m · 2^m`, and `2^m` eventually exceeds
`e^Λ`. -/
theorem exists_factorial_dominates_exp (Λ : ℝ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      (16 : ℝ) ^ m * Real.exp Λ ≤ (Nat.factorial m : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (max (32 * Real.exp 1) (Λ / Real.log 2))
  refine ⟨max n 1, ?_⟩
  intro m hm
  have hnle : n ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hTle : max (32 * Real.exp 1) (Λ / Real.log 2) ≤ (m : ℝ) :=
    le_trans hn (by exact_mod_cast hnle)
  have h32 : 32 * Real.exp 1 ≤ (m : ℝ) := le_trans (le_max_left _ _) hTle
  have hΛ : Λ / Real.log 2 ≤ (m : ℝ) := le_trans (le_max_right _ _) hTle
  have hexp1pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbase : (2 : ℝ) ≤ (m : ℝ) / (16 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h32]
  have h2m : (2 : ℝ) ^ m ≤ ((m : ℝ) / (16 * Real.exp 1)) ^ m :=
    pow_le_pow_left₀ (by norm_num) hbase m
  have hdecomp : ((m : ℝ) / Real.exp 1) ^ m
      = (16 : ℝ) ^ m * ((m : ℝ) / (16 * Real.exp 1)) ^ m := by
    rw [show (m : ℝ) / Real.exp 1 = 16 * ((m : ℝ) / (16 * Real.exp 1)) by
      field_simp]
    rw [mul_pow]
  have hexp_le : Real.exp Λ ≤ (2 : ℝ) ^ m := by
    have hmul : Λ ≤ (m : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hΛ
    have hlogpow : (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]
    calc Real.exp Λ ≤ Real.exp (Real.log ((2 : ℝ) ^ m)) :=
          Real.exp_le_exp.mpr (by rw [← hlogpow]; exact hmul)
      _ = (2 : ℝ) ^ m := Real.exp_log (by positivity)
  have h16nonneg : (0 : ℝ) ≤ (16 : ℝ) ^ m := by positivity
  have hchain : (16 : ℝ) ^ m * Real.exp Λ ≤ (16 : ℝ) ^ m * (2 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left hexp_le h16nonneg
  have hmul2 : (16 : ℝ) ^ m * (2 : ℝ) ^ m ≤ ((m : ℝ) / Real.exp 1) ^ m := by
    rw [hdecomp]
    exact mul_le_mul_of_nonneg_left h2m h16nonneg
  have hst := Stirling.le_factorial_stirling m
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith [Real.pi_pos]
  have hnn : (0 : ℝ) ≤ ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hle_fact : ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) :=
    le_trans (by simpa using mul_le_mul_of_nonneg_right hsqrt1 hnn) hst
  exact le_trans (le_trans hchain hmul2) hle_fact

end EllipticCoverage.M3Final
