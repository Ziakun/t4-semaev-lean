-- SPDX-License-Identifier: Apache-2.0
module

public import T4.LocalValuation
public import T4.FactorialAssembly
public import T4.WeightedIncidence
public import EllipticCoverage.M4Torsion.UniformBlockTorsion
public import EllipticCoverage.M4Char0.ConcreteCharZeroCounts

@[expose] public section

/-! ## FourFinal -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Focus16Final and the EllipticCoverage theorem statement.
-- This is the explicit good-prime variant, including the previous order.





set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace T4.Final

open EllipticCoverage

theorem theorem_factorial_unconditional_good_primes4 (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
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
  obtain ⟨C_E, hC_E, hNonpaired⟩ :=
    M4Char0.lem_nonpaired_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    T4.Weighted.prop_dyadic_oddMult_of_nonpaired A B (T4.Geometric.semaev_V2 A B)
      hΔ C_E hC_E hNonpaired
  exact M4Capstone4.theorem_factorial_of_propBound_good_primes
    A B hΔ C₀ C_E' hC₀ hCE P₀ hprop K hK v hv

end T4.Final
end
