-- SPDX-License-Identifier: Apache-2.0
module

public import T4Complete

public section

set_option autoImplicit false

namespace T4.Palomar

open EllipticCoverage T4.Weighted Filter
open IntervalSums.SharpLambertThreshold4 (order)

/-- For prescribed integral abscissas at a good prime, count ordered tuples
of affine points over the prime field which sum to zero. If the integer
Semaev value is nonzero, twice its p-adic valuation bounds that count.
This is inequality (1) of Theorem 1. Sharpness is a separate statement. -/
theorem valuationBound (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hg : M4Core.IsGoodPrime A B p) (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℤ) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    N ≠ 0 → (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs := by
  exact T4.Geometric.semaev_V2 A B p hg n hn x

/-- One density-one set works uniformly for the base-four factorial criterion and
for order `m - 1` on the same interval across the entire range of `m`. -/
theorem factorialAsymptotic (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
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
  exact T4.Final.theorem_factorial_unconditional_good_primes4 A B hΔ K hK v hv

/-- On one density-one set of good primes, both orders use the same
interval. The order m is the explicit Lambert order with base 4.
The base-16 test at that order eventually fails for every diverging reserve. -/
theorem lambertSpecialization (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ v : ℕ → ℝ, Tendsto v atTop atTop → ∀ᶠ p : ℕ in atTop,
        ¬ v p * (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤ ((order p).factorial : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        let m := order p
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        let r := m - 1
        (|(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
         |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
         1 - η ≤ M4Core.uniqueWordFraction F m ∧
         1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (|(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
         1 - η ≤ M4Core.uniqueWordFraction F r ∧
         1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  exact T4.Final.theorem_lambert4_unconditional A B hΔ

end T4.Palomar
