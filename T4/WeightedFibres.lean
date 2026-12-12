-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.M1SemaevEval.Vanishing

@[expose] public section

/-! ## WeightedFibres -/
section
set_option autoImplicit false

namespace T4.Weighted

open EllipticCoverage
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Ordered affine zero sums over the given residue abscissas.
Neither point multiplicities nor ramified ordinates are discarded. -/
noncomputable def zeroLifts (A B : ℤ) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → ℤ) : Finset (Fin n → (M4Core.shortWeierstrassMod p A B).Point) :=
  Finset.univ.filter fun q =>
    (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
      (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
      q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h

/-- The geometric input, deliberately separate from the counting argument. -/
def V2 (A B : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], M4Core.IsGoodPrime A B p →
    ∀ (n : ℕ), 3 ≤ n → ∀ (x : Fin n → ℤ),
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    N ≠ 0 → (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs

end T4.Weighted
end
