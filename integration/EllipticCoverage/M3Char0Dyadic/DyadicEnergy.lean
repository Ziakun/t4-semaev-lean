-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.

# Dyadic average energy

This file formalises the counting input for Proposition `prop:dyadic` of
`elliptic_interval_sums.tex`.

The main number-theoretic statement is

* `primes_dividing_nonzero_int_card_le`: for a nonzero integer `N`, the number
  of primes in a dyadic window `[P, 2P)` dividing `N` is at most
  `log |N| / log P`.

This is exactly the estimate "at most `log|N|/log P` block primes divide `N`"
used in the proof of `prop:dyadic`.  The remaining two declarations record the
elementary averaging steps: the `(1-ε)` proportion of good primes, and the
algebraic combination that produces the second (non-paired) term
`m 16^m X^{2m} log(2X)/P`.

-/
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Data.Int.NatPrime
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section

open Finset
open scoped BigOperators

namespace EllipticCoverage.M3Char0Dyadic

/-- **Distinct block primes divide `N` at most `log|N|/log P` times.**
Let `P ≥ 2` and let `N` be a nonzero integer.  The number of primes
`p ∈ [P, 2P)` dividing `N` is at most `log |N| / log P`.

This is the counting estimate used in the proof of Proposition `prop:dyadic`:
the product of the distinct primes `p ∈ [P,2P)` dividing `N` divides `N`, hence
is at most `|N|`, hence there can be at most `log|N|/log P` of them. -/
theorem primes_dividing_nonzero_int_card_le (N : ℤ) (hN : N ≠ 0) (P : ℕ)
    (hP : 2 ≤ P) :
    ((Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N)).card ≤
      Real.log |(N : ℝ)| / Real.log (P : ℝ) := by
  set T : Finset ℕ := (Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N)
    with hT
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos hP1
  have hNabs : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  -- Every prime of `T` is a prime factor of `|N|`.
  have hTsub : T ⊆ N.natAbs.primeFactors := by
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    obtain ⟨hpIco, hpprime, hpdvd⟩ := hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpprime, ?_, hNabs⟩
    have hdvdZ : (p : ℤ) ∣ (N.natAbs : ℤ) := Int.dvd_natAbs.2 hpdvd
    exact Int.natCast_dvd_natCast.1 hdvdZ
  -- The product of the primes in `T` divides `|N|`.
  have hprod_dvd : (∏ p ∈ T, p) ∣ N.natAbs := by
    have h1 : (∏ p ∈ T, p) ∣ (∏ p ∈ N.natAbs.primeFactors, p) :=
      Finset.prod_dvd_prod_of_subset T N.natAbs.primeFactors id hTsub
    exact dvd_trans h1 (Nat.prod_primeFactors_dvd _)
  have hNpos : 0 < N.natAbs := Nat.pos_of_ne_zero hNabs
  have hprod_le : ∏ p ∈ T, p ≤ N.natAbs := Nat.le_of_dvd hNpos hprod_dvd
  -- Every prime of `T` is at least `P`, so `P ^ #T ≤ ∏ p ∈ T, p`.
  have hPpow_le : P ^ T.card ≤ ∏ p ∈ T, p := by
    have hconst : ∏ _p ∈ T, P = P ^ T.card := Finset.prod_const P
    rw [← hconst]
    apply Finset.prod_le_prod
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    exact (Finset.mem_Ico.mp hp.1).1
  have hPpow_le_N : P ^ T.card ≤ N.natAbs := le_trans hPpow_le hprod_le
  -- Cast the inequality to `ℝ`.
  have hcast : ((P : ℝ)) ^ T.card ≤ (N.natAbs : ℝ) := by
    have h1 : ((P ^ T.card : ℕ) : ℝ) ≤ ((N.natAbs : ℕ) : ℝ) := by
      exact_mod_cast hPpow_le_N
    simpa [Nat.cast_pow] using h1
  have hcastN : (N.natAbs : ℝ) = |(N : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ) N.natAbs, Int.natCast_natAbs, Int.cast_abs]
  rw [hcastN] at hcast
  -- Take logarithms.
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hP)
  have hPpow_pos : (0 : ℝ) < (P : ℝ) ^ T.card := pow_pos hPpos _
  have hlog := Real.log_le_log hPpow_pos hcast
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ hlogP]
  exact hlog

/-- **A `(1-ε)` proportion of good primes.**  Let `s` be a
finite set of primes and `bad ⊆ s` the primes failing the energy bound, with
`#bad ≤ ε #s` and `0 ≤ ε ≤ 1`.  Then at least a `(1-ε)` proportion of `s` is
good, i.e. `(1-ε) #s ≤ #(s \ bad)`.

This is the averaging statement underlying `prop:dyadic` once the
prime number theorem supplies `≫ P/log P` good primes. -/
theorem good_prime_proportion {ι : Type*} [DecidableEq ι] (s bad : Finset ι) (ε : ℝ)
    (hsub : bad ⊆ s)
    (hbad : (bad.card : ℝ) ≤ ε * (s.card : ℝ)) :
    (1 - ε) * (s.card : ℝ) ≤ ((s.card - bad.card : ℕ) : ℝ) := by
  have hle : bad.card ≤ s.card := Finset.card_le_card hsub
  have hcast : ((s.card - bad.card : ℕ) : ℝ) = (s.card : ℝ) - (bad.card : ℝ) := by
    rw [Nat.cast_sub hle]
  rw [hcast]
  have hrewrite : (1 - ε) * (s.card : ℝ) = (s.card : ℝ) - ε * (s.card : ℝ) := by ring
  rw [hrewrite]
  linarith [hbad]

/-- **Incidence count over the good primes: the `m 16^m X^{2m} log(2X)/P` term.**
Let `X ≥ 1`, `P > 1`, `c > 0`, and suppose the number `good` of good primes in
`[P,2P)` satisfies `c P / log P ≤ good` (the `hDyadicPrimes` hypothesis).  Let
`tuples ≤ X^{2m}` be the number of ordered abscissa tuples, `logN` a common
log-height bound with `logN ≤ 2m · 2^{2m} · log(2X)`, and `incidences` the total
number of `(tuple, prime)` incidences with `N ≠ 0`, satisfying
`incidences ≤ tuples · logN/logP` by `primes_dividing_nonzero_int_card_le`.
Then the average over the good primes is at most
`m · 16^m · X^{2m} · log(2X) / (c P)`.

This is the second term in Proposition `prop:dyadic`. -/
theorem incidences_over_good_primes_le (m : ℕ) (hm : 1 ≤ m)
    (X P c good tuples logN incidences : ℝ)
    (hX : 1 ≤ X) (hP : 1 < P) (hc : 0 < c)
    (hgood : c * P / Real.log P ≤ good)
    (htuples0 : 0 ≤ tuples) (htuples : tuples ≤ X ^ (2 * m))
    (hlogN0 : 0 ≤ logN)
    (hlogN : logN ≤ (2 * m : ℝ) * 2 ^ (2 * m) * Real.log (2 * X))
    (hinc : incidences ≤ tuples * (logN / Real.log P)) :
    incidences / good ≤ m * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / (c * P) := by
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hlogP : 0 < Real.log P := Real.log_pos hP
  have hP0 : 0 < P := lt_trans (by norm_num) hP
  -- Positivity of `c P / log P` and of `good`.
  have hcPlog : 0 < c * P / Real.log P :=
    div_pos (mul_pos hc hP0) hlogP
  have hgoodpos : 0 < good := lt_of_lt_of_le hcPlog hgood
  -- `1 / good ≤ log P / (c P)`.
  have hinv : 1 / good ≤ Real.log P / (c * P) := by
    have h1 : 1 / good ≤ 1 / (c * P / Real.log P) :=
      one_div_le_one_div_of_le hcPlog hgood
    have h2 : 1 / (c * P / Real.log P) = Real.log P / (c * P) := by
      rw [one_div_div]
    rwa [h2] at h1
  -- Step 1: divide by `good`.
  have hstep1 : incidences / good ≤ tuples * (logN / Real.log P) / good :=
    div_le_div_of_nonneg_right hinc (le_of_lt hgoodpos)
  -- Step 2: replace `1/good` by `logP/(cP)`.
  have hnonneg : 0 ≤ tuples * (logN / Real.log P) := by positivity
  have hstep2 : tuples * (logN / Real.log P) / good ≤ tuples * logN / (c * P) := by
    have heq : tuples * (logN / Real.log P) / good
        = tuples * (logN / Real.log P) * (1 / good) := by
            rw [div_eq_mul_inv, one_div]
    have heq2 : tuples * (logN / Real.log P) * (Real.log P / (c * P))
        = tuples * logN / (c * P) := by
      field_simp
    rw [heq, ← heq2]
    exact mul_le_mul_of_nonneg_left hinv hnonneg
  -- Step 3: use `tuples ≤ X^{2m}` and `logN ≤ 2m 2^{2m} log(2X)`.
  have hcP0 : 0 ≤ c * P := le_of_lt (mul_pos hc hP0)
  have hstep3 : tuples * logN / (c * P) ≤
      X ^ (2 * m) * ((2 * m : ℝ) * 2 ^ (2 * m) * Real.log (2 * X)) / (c * P) := by
    gcongr
  -- Step 4: `2m · 2^{2m} ≤ m · 16^m`.
  have hcoef : (2 * m : ℝ) * 2 ^ (2 * m) ≤ (m : ℝ) * 16 ^ m := by
    have h16 : (16 : ℝ) ^ m = 2 ^ (4 * m) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [h16]
    have hle : 2 * m + 1 ≤ 4 * m := by omega
    have hp : (2 : ℝ) ^ (2 * m + 1) ≤ 2 ^ (4 * m) :=
      pow_le_pow_right₀ (by norm_num) hle
    calc
      (2 * m : ℝ) * 2 ^ (2 * m) = (m : ℝ) * (2 * 2 ^ (2 * m)) := by ring
      _ = (m : ℝ) * 2 ^ (2 * m + 1) := by rw [pow_succ]; ring
      _ ≤ (m : ℝ) * 2 ^ (4 * m) := by
            exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)
  have hlog2X0 : 0 ≤ Real.log (2 * X) := by
    apply Real.log_nonneg
    linarith
  have hfac0 : 0 ≤ X ^ (2 * m) * Real.log (2 * X) / (c * P) := by positivity
  calc
    incidences / good ≤ tuples * (logN / Real.log P) / good := hstep1
    _ ≤ tuples * logN / (c * P) := hstep2
    _ ≤ X ^ (2 * m) * ((2 * m : ℝ) * 2 ^ (2 * m) * Real.log (2 * X)) / (c * P) := hstep3
    _ ≤ (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / (c * P) := by
          have hnum : ((2 * m : ℝ) * 2 ^ (2 * m)) *
              (X ^ (2 * m) * Real.log (2 * X)) ≤
              ((m : ℝ) * 16 ^ m) * (X ^ (2 * m) * Real.log (2 * X)) :=
            mul_le_mul_of_nonneg_right hcoef
              (mul_nonneg (pow_nonneg hX0 _) hlog2X0)
          have hdiv := div_le_div_of_nonneg_right hnum hcP0
          calc
            X ^ (2 * m) * ((2 * m : ℝ) * 2 ^ (2 * m) * Real.log (2 * X)) / (c * P)
                = ((2 * m : ℝ) * 2 ^ (2 * m)) *
                    (X ^ (2 * m) * Real.log (2 * X)) / (c * P) := by ring
            _ ≤ ((m : ℝ) * 16 ^ m) *
                    (X ^ (2 * m) * Real.log (2 * X)) / (c * P) := hdiv
            _ = (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / (c * P) := by ring

/-- **Dyadic average energy (paired/perfect-pairing term).**

Let `GoodPrimes` be the set of good primes `p ∈ [P,2P)` and, for each such
prime, let `E p` be the energy `E_m(F_p(X))` of the image set of abscissas.
Suppose every good prime satisfies the per-prime bound obtained from
`lem_zero_refined` and `Sn_eval_box_bound`,

`E p ≤ C_0 * (X^m D^{2m} ((2m-1)!! + (2m)^{2m} X^{-1/48})
        + m 16^m X^{2m} log(2X) / P)`.

Then the dyadic average over the good primes obeys the same bound.  The
per-prime estimate is the analytic input; this lemma performs the averaging. -/
theorem prop_dyadic_energy {ι : Type*} [DecidableEq ι]
    (m : ℕ) (C0 X D P : ℝ) (GoodPrimes : Finset ι) (E : ι → ℝ)
    (hcard : 0 < GoodPrimes.card)
    (hE : ∀ p ∈ GoodPrimes, E p ≤
      C0 * (X ^ m * D ^ (2 * m) *
        (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
          (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) +
        (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / P)) :
    (1 / (GoodPrimes.card : ℝ)) * ∑ p ∈ GoodPrimes, E p ≤
      C0 * (X ^ m * D ^ (2 * m) *
        (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
          (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) +
        (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / P) := by
  set B : ℝ := C0 * (X ^ m * D ^ (2 * m) *
        (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
          (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) +
        (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / P) with hB
  have hcardR : (0 : ℝ) < (GoodPrimes.card : ℝ) := by exact_mod_cast hcard
  have hsum : ∑ p ∈ GoodPrimes, E p ≤ (GoodPrimes.card : ℝ) * B := by
    calc ∑ p ∈ GoodPrimes, E p ≤ ∑ _p ∈ GoodPrimes, B := Finset.sum_le_sum hE
      _ = (GoodPrimes.card : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hcardR]
  calc ∑ p ∈ GoodPrimes, E p ≤ (GoodPrimes.card : ℝ) * B := hsum
    _ = B * (GoodPrimes.card : ℝ) := by ring

/-- **Dyadic average non-paired collisions (odd-multiplicity term).**

Let `Np p` be the number of ordered zero-sum `2r`-tuples of abscissas in
`[1,X]` with at least one odd-multiplicity abscissa, at the good prime `p`.
Suppose the per-prime bound of `lem_nonpaired` (including the `(r!)^2`
normalisation from `t:factorial`) holds for every good prime,
`Np p ≤ (X_+^{r-1/48} C_E^{2r} (2r)^{2r}
        + r 16^r X_+^{2r} log(2X_+)/P) / (r!)^2`.
Then the dyadic average over the good primes obeys the same bound. -/
theorem prop_dyadic_nonpaired_collisions {ι : Type*} [DecidableEq ι]
    (r : ℕ) (CE X P : ℝ) (GoodPrimes : Finset ι) (Np : ι → ℝ)
    (hcard : 0 < GoodPrimes.card)
    (hNp : ∀ p ∈ GoodPrimes, Np p ≤
      (X ^ ((r : ℝ) - 1 / 48) * CE ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (r : ℝ) * 16 ^ r * X ^ (2 * r) * Real.log (2 * X) / P) /
        (((Nat.factorial r : ℕ) : ℝ) ^ 2)) :
    (1 / (GoodPrimes.card : ℝ)) * ∑ p ∈ GoodPrimes, Np p ≤
      (X ^ ((r : ℝ) - 1 / 48) * CE ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (r : ℝ) * 16 ^ r * X ^ (2 * r) * Real.log (2 * X) / P) /
        (((Nat.factorial r : ℕ) : ℝ) ^ 2) := by
  set B : ℝ :=
      (X ^ ((r : ℝ) - 1 / 48) * CE ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (r : ℝ) * 16 ^ r * X ^ (2 * r) * Real.log (2 * X) / P) /
        (((Nat.factorial r : ℕ) : ℝ) ^ 2) with hB
  have hcardR : (0 : ℝ) < (GoodPrimes.card : ℝ) := by exact_mod_cast hcard
  have hsum : ∑ p ∈ GoodPrimes, Np p ≤ (GoodPrimes.card : ℝ) * B := by
    calc ∑ p ∈ GoodPrimes, Np p ≤ ∑ _p ∈ GoodPrimes, B := Finset.sum_le_sum hNp
      _ = (GoodPrimes.card : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hcardR]
  calc ∑ p ∈ GoodPrimes, Np p ≤ (GoodPrimes.card : ℝ) * B := hsum
    _ = B * (GoodPrimes.card : ℝ) := by ring

end EllipticCoverage.M3Char0Dyadic
