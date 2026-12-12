-- SPDX-License-Identifier: Apache-2.0
module

public import T4.Factorial
public import T4.LambertComparison

@[expose] public section

/-! ## LambertFour -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Extends the T16 wrapper in Focus16LambertFinal.lean to the earlier Lambert order.


set_option autoImplicit false

namespace T4.Final

open EllipticCoverage IntervalSums
open IntervalSums.SharpLambertThreshold4
open Filter

/-- On one density-one set of good primes, both orders use the same
interval. The order m is the explicit Lambert order with base 4.
The base-16 test at that order eventually fails for every diverging reserve. -/
theorem theorem_lambert4_unconditional (A B : ℤ)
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
  obtain ⟨S, hDensity, hGood, hAll⟩ :=
    theorem_factorial_unconditional_good_primes4 A B hΔ 1 (by norm_num)
      FastLambertReserve4.reserve FastLambertReserve4.reserve_tendsto_atTop
  refine ⟨S, hDensity, hGood, Lambert4Numerical.eventually_not_base16, ?_⟩
  intro η hη
  obtain ⟨P₀, hP₀⟩ := hAll η hη
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.1
    (FastLambertReserve4.eventually_admissible 1 (by norm_num))
  refine ⟨max P₀ P₁, ?_⟩
  intro p hp hpLow hpPrime
  let _ : Fact p.Prime := hpPrime
  have hp₀ : P₀ ≤ p := (le_max_left P₀ P₁).trans hpLow
  have hp₁ : P₁ ≤ p := (le_max_right P₀ P₁).trans hpLow
  obtain ⟨hm, hRange, hFactorial⟩ := hP₁ p hp₁
  obtain ⟨_, hFull, hPrev⟩ := hP₀ p hp hp₀ hpPrime
  exact ⟨hFull (order p) hm hRange hFactorial, hPrev (order p) hm hRange⟩

end T4.Final
end
