-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic
public import IEANTN.Chebyshev
public import EllipticCoverage.M3HasseChebyshev.HasseWrapper
public import EllipticCoverage.M3HasseChebyshev.ChebyshevMertens
public import EllipticCoverage.M2PVClose.SizeVariance
public import EllipticCoverage.M2SizeVarianceModel.SecondMoment

@[expose] public section

/-!
# Dyadic good-prime size concentration via Chebyshev's inequality

This file isolates the *Chebyshev/Markov* half of the paper's `prop:size`
("Dyadic point-count variance").  It does **not** invent any analytic input: the
second moment is taken verbatim from
`EllipticCoverage.M2SizeVarianceModel.curve_bucket_second_moment_le`, the prime
block cardinality lower bound comes from
`IEANTN.Chebyshev.dyadic_prime_count_lower`, and the Hasse error is the one from
`EllipticCoverage.M3HasseChebyshev.hasse_bound_affPts`.

The main outputs are

* `dyadicBlock_card_lower` — the number of primes in `[P, 2P)` is at least
  `(1/4) P / log P` for `P ≥ 400000`;
* `card_filter_mul_le_sum` — the abstract finite Markov/Chebyshev inequality for
  a nonnegative weight;
* `bucketMoment_le` — the exact available second-moment bound, restated for the
  dyadic block;
* `prop_size_unconditional` — the Chebyshev concentration bound for the bucket
  character sum, in cross-multiplied (division-free) form;
* `bucket_variance_mean_unconditional` — the same statement divided by the block
  size, i.e. a mean-variance bound.

The passage from the bucket character sum to the actual point count
`intervalPointCount` involves the square-root correction term of
`elliptic_interval_card_eq_bucket_sum`; that bridge and the sharper Burgess
exponent are *not* proved here and are recorded as open in `README.md`.
-/

namespace EllipticCoverage.M3Final

open scoped BigOperators
open Finset
open EllipticCoverage.M2SizeVarianceModel

/-! ## The dyadic prime block -/

/-- The primes `p` with `P ≤ p < 2P` and `p ≠ 2`, i.e. exactly the index set of
`curve_bucket_second_moment_le`. -/
def dyadicBlock (P : ℕ) : Finset ℕ :=
  (Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ p ≠ 2)

lemma mem_dyadicBlock {P p : ℕ} :
    p ∈ dyadicBlock P ↔ P ≤ p ∧ p < 2 * P ∧ Nat.Prime p ∧ p ≠ 2 := by
  simp [dyadicBlock, and_assoc]

/-- The block of primes in `(P, 2P]` is contained in `dyadicBlock P`. -/
lemma primes_Ioc_subset_dyadicBlock (P : ℕ) (hP : 400000 ≤ P) :
    (Finset.Ioc P (2 * P)).filter Nat.Prime ⊆ dyadicBlock P := by
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hIoc, hprime⟩ := hp
  rw [Finset.mem_Ioc] at hIoc
  obtain ⟨hpP, hp2P⟩ := hIoc
  rw [mem_dyadicBlock]
  have hp_lt : p < 2 * P := by
    rcases lt_or_eq_of_le hp2P with h | h
    · exact h
    · exfalso
      have h2p : 2 ∣ p := by rw [h]; exact dvd_mul_right 2 P
      have hone : 2 = 1 ∨ 2 = p := hprime.eq_one_or_self_of_dvd 2 h2p
      omega
  exact ⟨le_of_lt hpP, hp_lt, hprime, by omega⟩

/-- Chebyshev's dyadic lower bound for the number of primes in `[P, 2P)`. -/
theorem dyadicBlock_card_lower (P : ℕ) (hP : 400000 ≤ P) :
    (1 / 4 : ℝ) * ↑P / Real.log ↑P ≤ ↑(dyadicBlock P).card := by
  calc (1 / 4 : ℝ) * ↑P / Real.log ↑P
      ≤ ↑((Finset.Ioc P (2 * P)).filter Nat.Prime).card :=
        IEANTN.Chebyshev.dyadic_prime_count_lower P hP
    _ ≤ ↑(dyadicBlock P).card := by
        exact_mod_cast Finset.card_le_card (primes_Ioc_subset_dyadicBlock P hP)

lemma dyadicBlock_card_pos (P : ℕ) (hP : 400000 ≤ P) : 0 < (dyadicBlock P).card := by
  have hlog : 0 < Real.log (↑P : ℝ) :=
    Real.log_pos (by exact_mod_cast (show (1 : ℕ) < P by omega))
  have hQ : (0 : ℝ) < (1 / 4 : ℝ) * ↑P / Real.log ↑P := by
    have hPpos : (0 : ℝ) < ↑P := by exact_mod_cast (by omega : 0 < P)
    exact div_pos (by positivity) hlog
  have hle := dyadicBlock_card_lower P hP
  have hpos : (0 : ℝ) < ↑(dyadicBlock P).card := lt_of_lt_of_le hQ hle
  exact_mod_cast hpos

/-! ## Abstract finite Markov / Chebyshev inequality -/

/-- Finite Chebyshev inequality: for a nonnegative weight `f` on a finite set,
the number of points where `t ≤ f p` times `t` is at most the total mass. -/
theorem card_filter_mul_le_sum {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ∈ s, 0 ≤ f p) {t : ℝ} :
    ((s.filter (fun p => t ≤ f p)).card : ℝ) * t ≤ ∑ p ∈ s, f p := by
  have h₁ : ((s.filter (fun p => t ≤ f p)).card : ℝ) * t
      = ∑ p ∈ s.filter (fun p => t ≤ f p), t := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have step1 : ∑ p ∈ s.filter (fun p => t ≤ f p), t
      ≤ ∑ p ∈ s.filter (fun p => t ≤ f p), f p :=
    Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
  have step2 : ∑ p ∈ s.filter (fun p => t ≤ f p), f p ≤ ∑ p ∈ s, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => hf p hp)
  rw [h₁]
  exact le_trans step1 step2

/-! ## Bucket character sums and their second moment -/

/-- The bucket character sum `∑_d w_d (d/p)` attached to the curve `y² = x³+ax+b`
on the abscissa interval `[1, X]`. -/
noncomputable def bucketCharSum (a b : ℤ) (X : ℕ) (p : ℕ) : ℂ :=
  ∑ d ∈ bucketSupport a b X, (bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ)

/-- Squared `L²` mass of the bucket character sums over the dyadic block. -/
noncomputable def bucketMoment (a b : ℤ) (X P : ℕ) : ℝ :=
  ∑ p ∈ dyadicBlock P, ‖bucketCharSum a b X p‖ ^ 2

/-- The explicit right-hand side supplied by `curve_bucket_second_moment_le`. -/
noncomputable def bucketMomentBound (a b : ℤ) (X P : ℕ) : ℝ :=
  (32 : ℝ) * ((((2 * P : ℕ) : ℝ) *
        ∑ d ∈ bucketSupport a b X, ‖(bucketWeight a b X d : ℂ)‖ ^ 2)
    + ∑ d ∈ bucketSupport a b X, ∑ d' ∈ bucketSupport a b X,
        if d = d' then 0
        else ‖(bucketWeight a b X d : ℂ)‖ * ‖(bucketWeight a b X d' : ℂ)‖ *
          ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
          (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
              (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
            (1 + Real.log (((oddPartOf d * oddPartOf d') /
              (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))))

/-- The available second-moment bound, restated for `dyadicBlock`/`bucketCharSum`. -/
theorem bucketMoment_le (a b : ℤ) (X P : ℕ) :
    bucketMoment a b X P ≤ bucketMomentBound a b X P := by
  have h := curve_bucket_second_moment_le a b X P
  simpa [bucketMoment, bucketMomentBound, bucketCharSum, dyadicBlock] using h

lemma bucketMoment_nonneg (a b : ℤ) (X P : ℕ) : 0 ≤ bucketMoment a b X P := by
  unfold bucketMoment
  exact Finset.sum_nonneg fun p _ => by positivity

lemma bucketMomentBound_nonneg (a b : ℤ) (X P : ℕ) : 0 ≤ bucketMomentBound a b X P :=
  le_trans (bucketMoment_nonneg a b X P) (bucketMoment_le a b X P)

/-! ## Chebyshev concentration for the bucket sums -/

/-- **`prop:size` (Chebyshev half), unconditional.**

For every real threshold `t`, the number of primes `p ∈ [P, 2P)` at which the
bucket character sum has squared modulus at least `t`, weighted by `t` and by
Chebyshev's lower bound `(1/4) P / log P` for the block size, is bounded by the
explicit second-moment right-hand side times the block size.  Dividing by the
block size recovers the usual statement `bad/card ≤ B/(t · (1/4)P/log P)`. -/
theorem prop_size_unconditional (a b : ℤ) (X P : ℕ) (hP : 400000 ≤ P)
    {t : ℝ} :
    ((dyadicBlock P).filter (fun p => t ≤ ‖bucketCharSum a b X p‖ ^ 2)).card * t *
        ((1 / 4 : ℝ) * ↑P / Real.log ↑P)
      ≤ bucketMomentBound a b X P * ↑(dyadicBlock P).card := by
  have hmarkov :
      ((dyadicBlock P).filter (fun p => t ≤ ‖bucketCharSum a b X p‖ ^ 2)).card * t
        ≤ bucketMoment a b X P :=
    card_filter_mul_le_sum (fun p _ => by positivity)
  have hbadt :
      ((dyadicBlock P).filter (fun p => t ≤ ‖bucketCharSum a b X p‖ ^ 2)).card * t
        ≤ bucketMomentBound a b X P :=
    le_trans hmarkov (bucketMoment_le a b X P)
  have hQ_le := dyadicBlock_card_lower P hP
  have hlog : 0 < Real.log (↑P : ℝ) :=
    Real.log_pos (by exact_mod_cast (show (1 : ℕ) < P by omega))
  have hQ_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) * ↑P / Real.log ↑P :=
    le_of_lt (div_pos (by positivity) hlog)
  calc
    ((dyadicBlock P).filter (fun p => t ≤ ‖bucketCharSum a b X p‖ ^ 2)).card * t *
        ((1 / 4 : ℝ) * ↑P / Real.log ↑P)
        = (((dyadicBlock P).filter (fun p => t ≤ ‖bucketCharSum a b X p‖ ^ 2)).card * t) *
            ((1 / 4 : ℝ) * ↑P / Real.log ↑P) := by ring
    _ ≤ bucketMomentBound a b X P * ((1 / 4 : ℝ) * ↑P / Real.log ↑P) :=
        mul_le_mul_of_nonneg_right hbadt hQ_nonneg
    _ ≤ bucketMomentBound a b X P * ↑(dyadicBlock P).card :=
        mul_le_mul_of_nonneg_left hQ_le (bucketMomentBound_nonneg a b X P)

/-- The mean squared bucket error over the dyadic block is at most the explicit
second-moment right-hand side times `8 log P / P`. -/
theorem bucket_variance_mean_unconditional (a b : ℤ) (X P : ℕ) (hP : 400000 ≤ P) :
    bucketMoment a b X P / ↑(dyadicBlock P).card
      ≤ bucketMomentBound a b X P * (8 * Real.log ↑P / ↑P) := by
  have hcard := dyadicBlock_card_lower P hP
  have hlog : 0 < Real.log (↑P : ℝ) :=
    Real.log_pos (by exact_mod_cast (show (1 : ℕ) < P by omega))
  have hPpos : (0 : ℝ) < ↑P := by exact_mod_cast (by omega : 0 < P)
  have hcardpos : (0 : ℝ) < ↑(dyadicBlock P).card := by
    have hQ : (0 : ℝ) < (1 / 4 : ℝ) * ↑P / Real.log ↑P := div_pos (by positivity) hlog
    exact lt_of_lt_of_le hQ hcard
  have hinv : (1 : ℝ) / ↑(dyadicBlock P).card ≤ 8 * Real.log ↑P / ↑P := by
    have h1 : (1 / 4 : ℝ) * ↑P ≤ ↑(dyadicBlock P).card * Real.log ↑P := by
      have := (div_le_iff₀ hlog).mp hcard
      linarith
    rw [div_le_iff₀ hcardpos]
    have h2 : (8 * Real.log ↑P / ↑P) * ↑(dyadicBlock P).card
        = 8 * Real.log ↑P * ↑(dyadicBlock P).card / ↑P := by ring
    rw [h2, le_div_iff₀ hPpos]
    nlinarith [h1]
  calc
    bucketMoment a b X P / ↑(dyadicBlock P).card
        ≤ bucketMomentBound a b X P / ↑(dyadicBlock P).card :=
        div_le_div_of_nonneg_right (bucketMoment_le a b X P) (le_of_lt hcardpos)
    _ = bucketMomentBound a b X P * ((1 : ℝ) / ↑(dyadicBlock P).card) := by
        rw [div_eq_mul_one_div]
    _ ≤ bucketMomentBound a b X P * (8 * Real.log ↑P / ↑P) :=
        mul_le_mul_of_nonneg_left hinv (bucketMomentBound_nonneg a b X P)

/-! ## Hasse error as supplied by the prebuilt module -/

/-- Hasse bound in the form `|#affPts - p| ≤ 2√p`, re-exported for the size
analysis; `h : -16 * (4a³ + 27b²) ≠ 0` is the non-singularity condition used by
the prebuilt `hasse_bound_affPts`. -/
theorem hasse_affPts_card_error (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p)
    (h : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0) :
    |((EllipticCoverage.M3HasseChebyshev.affPts p a b).card : ℝ) - (p : ℝ)|
      ≤ 2 * Real.sqrt (p : ℝ) :=
  EllipticCoverage.M3HasseChebyshev.hasse_bound_affPts p a b h

/-- Hasse bound in the `4a³ + 27b² ≠ 0` form, for odd primes. -/
theorem hasse_affPts_card_error_of_disc (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (a b : ZMod p) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    |((EllipticCoverage.M3HasseChebyshev.affPts p a b).card : ℝ) - (p : ℝ)|
      ≤ 2 * Real.sqrt (p : ℝ) :=
  EllipticCoverage.M3HasseChebyshev.hasse_bound_affPts_of_disc p hp2 a b h

/-- Upper bound `#affPts ≤ p + 2√p` obtained from the Hasse error. -/
theorem affPts_card_le (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (a b : ZMod p) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ((EllipticCoverage.M3HasseChebyshev.affPts p a b).card : ℝ)
      ≤ (p : ℝ) + 2 * Real.sqrt (p : ℝ) := by
  have hh := hasse_affPts_card_error_of_disc p hp2 a b h
  have h2 := (abs_le.mp hh).2
  linarith

end EllipticCoverage.M3Final
