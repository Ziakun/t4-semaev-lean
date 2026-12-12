-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

/-!
# Counting zero sums on elliptic curves by valuations of Semaev polynomials

The three statements are Theorem 1 (inequality (1)), Theorem 3 and the
specified part of Corollary 7 of the manuscript by Oleg Ziakun. Definitions
below use integral short Weierstrass models and the normalization of the
Semaev resultant used in the paper. All implementation-independent definitions
are in this file. Model, polynomial, and sumset definitions are adapted from
Diana Sulmone's EllipticCoverage. See NOTICE for attribution.
-/

@[expose] public section

set_option autoImplicit false

namespace EllipticCoverage.M3HasseChebyshev
/-- Short Weierstrass model `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrass (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

end EllipticCoverage.M3HasseChebyshev

namespace EllipticCoverage.M4Core

attribute [local instance] Classical.propDecidable

/-- The prime must exceed three and give good reduction. -/
def IsGoodPrime (A B : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2)

/-- The short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrassMod (p : ℕ) (a b : ℤ) : WeierstrassCurve.Affine (ZMod p) :=
  M3HasseChebyshev.shortWeierstrass p (a : ZMod p) (b : ZMod p)

/-- A prime modulus is a nonzero natural, as an instance. -/
instance factPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A `Fintype` instance for the affine points, transported from the standard
`WithZero`-of-equation-subtype equivalence.  Mathlib does not provide this instance. -/
noncomputable instance instFintypePoint (p : ℕ) [NeZero p] (a b : ℤ) :
    Fintype (shortWeierstrassMod p a b).Point :=
  letI : Fintype (WithZero {xy : ZMod p × ZMod p //
      (shortWeierstrassMod p a b).Nonsingular xy.1 xy.2}) :=
    show Fintype (Option _) from inferInstance
  Fintype.ofEquiv _ (WeierstrassCurve.Affine.nonsingularPointEquiv (shortWeierstrassMod p a b)).symm

end EllipticCoverage.M4Core

namespace EllipticCoverage.M1TwoTorsionSemaev

open MvPolynomial

/-- The first abscissa variable in the universal polynomial. -/
noncomputable def X0 : MvPolynomial (Fin 5) ℤ := X 0
/-- The second abscissa variable in the universal polynomial. -/
noncomputable def X1 : MvPolynomial (Fin 5) ℤ := X 1
/-- The third abscissa variable in the universal polynomial. -/
noncomputable def X2 : MvPolynomial (Fin 5) ℤ := X 2
/-- The variable for the coefficient `A`. -/
noncomputable def X3 : MvPolynomial (Fin 5) ℤ := X 3
/-- The variable for the coefficient `B`. -/
noncomputable def X4 : MvPolynomial (Fin 5) ℤ := X 4

/-- The universal integral Semaev polynomial `S_3`. -/
noncomputable def S3 : MvPolynomial (Fin 5) ℤ :=
  (X0 - X1)^2 * X2^2 - 2*((X0 + X1)*(X0*X1 + X3) + 2*X4)*X2
    + (X0*X1 - X3)^2 - 4*X4*(X0 + X1)

end EllipticCoverage.M1TwoTorsionSemaev

namespace EllipticCoverage.M1SemaevSn

open MvPolynomial
open EllipticCoverage.M1TwoTorsionSemaev (S3)

/-- Put the last abscissa of `S_(N-1)` in the variable to be eliminated. -/
noncomputable def embedPVar (N : ℕ) (i : Fin (N+1)) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  if h : (i : ℕ) < N - 2 then
    Polynomial.C (MvPolynomial.X (Fin.castLE (by omega) i))
  else if h2 : (i : ℕ) = N - 2 then
    Polynomial.X
  else if h3 : (i : ℕ) = N - 1 then
    Polynomial.C (MvPolynomial.X ⟨N, by omega⟩)
  else
    Polynomial.C (MvPolynomial.X ⟨N+1, by omega⟩)

/-- Place the last two abscissas and the eliminated variable into `S₃`. -/
noncomputable def embedQVar (N : ℕ) :
    Fin 5 → Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  ![
    Polynomial.C (MvPolynomial.X ⟨N-2, by omega⟩),
    Polynomial.C (MvPolynomial.X ⟨N-1, by omega⟩),
    Polynomial.X,
    Polynomial.C (MvPolynomial.X ⟨N, by omega⟩),
    Polynomial.C (MvPolynomial.X ⟨N+1, by omega⟩)
  ]

/-- View `S_(N-1)` as a polynomial in the abscissa to be eliminated. -/
noncomputable def embedP (N : ℕ) (p : MvPolynomial (Fin (N+1)) ℤ) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N+2)) ℤ))
    (embedPVar N) p

/-- View `S₃` as the second polynomial in the resultant. -/
noncomputable def embedQ (N : ℕ) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N+2)) ℤ))
    (embedQVar N) S3

/-- Integral summation polynomial with the resultant normalization. -/
noncomputable def Sn : (n : ℕ) → MvPolynomial (Fin (n+2)) ℤ
| 0 => 0
| 1 => 0
| 2 => 0
| 3 => S3
| n+4 =>
    Polynomial.resultant (embedP (n+4) (Sn (n+3))) (embedQ (n+4))
      (2 ^ ((n+4)-3)) 2
termination_by n => n
decreasing_by omega

/-- Initial values, including the three unused orders below the cubic. -/
theorem snInitialValues : Sn 0 = 0 ∧ Sn 1 = 0 ∧ Sn 2 = 0 ∧ Sn 3 = S3 :=
  ⟨by rw [Sn], by rw [Sn], by rw [Sn], by rw [Sn]⟩

/-- At order `n + 4`, eliminate the intermediate abscissa in a fixed-degree resultant. -/
theorem snResultant (n : ℕ) :
    Sn (n + 4) = Polynomial.resultant (embedP (n + 4) (Sn (n + 3))) (embedQ (n + 4))
      (2 ^ ((n + 4) - 3)) 2 := by
  rw [Sn]

end EllipticCoverage.M1SemaevSn

namespace EllipticCoverage.M1SemaevEval

/-- Substitute the specified abscissas and then the two curve coefficients. -/
noncomputable def pointEval {F : Type*} (N : ℕ) (x : Fin N → F) (a b : F) : Fin (N + 2) → F :=
  fun i => if h : (i : ℕ) < N then x ⟨i, h⟩ else if (i : ℕ) = N then a else b

end EllipticCoverage.M1SemaevEval

namespace T4.Weighted

open EllipticCoverage
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Ordered affine zero sums over the given residue abscissas.
Repeated abscissas occupy independent slots. At ordinate zero there is one point in that slot. -/
noncomputable def zeroLifts (A B : ℤ) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → ℤ) : Finset (Fin n → (M4Core.shortWeierstrassMod p A B).Point) :=
  Finset.univ.filter fun q =>
    (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
      (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
      q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h

end T4.Weighted

namespace EllipticCoverage.M4Core

attribute [local instance] Classical.propDecidable

/-- Affine nonsingular points whose abscissa is in the image of the integer interval `[1,Y]`. -/
noncomputable def intervalPoints (p : ℕ) [Fact p.Prime] (a b : ℤ) (Y : ℕ) :
    Finset (shortWeierstrassMod p a b).Point := by
  classical
  exact (Finset.Icc (1 : ℤ) (Y : ℤ)).biUnion fun x =>
    ((Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p a b).Nonsingular (x : ZMod p) y).attach).image
      fun y => WeierstrassCurve.Affine.Point.some (x : ZMod p) y.1
        (Finset.mem_filter.mp y.2).2

/-- The interval on the curve with coefficients `A u⁴` and `B u⁶`.
The statements below take `u = 1`, which fixes the original model. -/
noncomputable def dilatedIntervalPoints (A B : ℤ) (p : ℕ) [Fact p.Prime] (u Y : ℕ) :
    Finset (shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point :=
  intervalPoints p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y

/-- The fraction of size-`r` unordered multisets whose sum has a unique multiset representation. -/
noncomputable def uniqueWordFraction {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : ℝ :=
  (((F.sym r).filter fun s : Sym G r =>
      ((F.sym r).filter fun t : Sym G r => (t : Multiset G).sum = (s : Multiset G).sum).card = 1).card : ℝ) /
    ((F.sym r).card : ℝ)

end EllipticCoverage.M4Core

namespace EllipticCoverage.M3DensityAssembly

open Filter
open scoped Topology

/-- Primes up to and including `N`. -/
noncomputable def primeUpTo (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime

/-- Primes up to and including `N` that belong to `S`. -/
noncomputable def primesInUpTo (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (primeUpTo N).filter (fun p => p ∈ S)

/-- The proportion of primes up to `N` that lie in `S` tends to one as `N` grows. -/
noncomputable def HasPrimeDensityOne (S : Set ℕ) : Prop :=
  Tendsto (fun N => ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
    atTop (nhds 1)

end EllipticCoverage.M3DensityAssembly

namespace EllipticCoverage.Composition

open scoped BigOperators
variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- All length-`m` tuples of entries of `F`, allowing repetitions. -/
def words (F : Finset G) (m : ℕ) : Finset (Fin m → G) := Fintype.piFinset (fun _ => F)

/-- The `m`-fold sumset, formed by taking the sum of each such tuple. -/
def mF (F : Finset G) (m : ℕ) : Finset G := (words F m).image (fun t => ∑ i, t i)

end EllipticCoverage.Composition

namespace EllipticCoverage.M1FactorialWords

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The same sumset formed by summing size-`m` unordered multisets from `F`.
Permuting a tuple preserves its sum, and every such multiset admits an ordering. -/
def mSumset (F : Finset G) (m : ℕ) : Finset G :=
  (F.sym m).image (fun s : Sym G m => (s : Multiset G).sum)

end EllipticCoverage.M1FactorialWords

namespace EllipticCoverage.M4Collisions

attribute [local instance] Classical.propDecidable
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Multisets whose sum has a unique multiset representation among size-`r` multisets from `F`. -/
noncomputable def globallyUniqueMultisets (F : Finset G) (r : ℕ) : Finset (Sym G r) :=
  (F.sym r).filter fun s : Sym G r =>
    ((F.sym r).filter fun t : Sym G r =>
      (t : Multiset G).sum = (s : Multiset G).sum).card = 1

/-- The fraction of represented targets with a unique size-`r` multiset representation.
A uniquely represented target corresponds to exactly one globally unique multiset. -/
noncomputable def uniqueMultisetTargetFraction (F : Finset G) (r : ℕ) : ℝ :=
  ((globallyUniqueMultisets F r).card : ℝ) /
    ((M1FactorialWords.mSumset F r).card : ℝ)

end EllipticCoverage.M4Collisions

namespace IntervalSums.SharpLambertThreshold4

attribute [local instance] Classical.propDecidable

lemma exists_nonneg_mul_exp (z : ℝ) (hz : 0 ≤ z) :
    ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = z := by
  have hf : Continuous (fun w : ℝ => w * Real.exp w) :=
    continuous_id.mul Real.continuous_exp
  have hleft : (0 : ℝ) * Real.exp 0 ≤ z := by simpa using hz
  have hexp : 1 ≤ Real.exp z := by
    simpa using Real.exp_le_exp.mpr hz
  have hright : z ≤ z * Real.exp z := le_mul_of_one_le_right hz hexp
  obtain ⟨w, hw, heq⟩ :=
    intermediate_value_Icc hz hf.continuousOn ⟨hleft, hright⟩
  exact ⟨w, hw.1, heq⟩

/-- The nonnegative inverse of `w ↦ w exp w`, extended by zero for negative input. -/
noncomputable def positiveLambertW (z : ℝ) : ℝ :=
  if hz : 0 ≤ z then Classical.choose (exists_nonneg_mul_exp z hz) else 0

/-- The iterated natural logarithm of the prime modulus. -/
noncomputable def Lambda (p : ℕ) : ℝ := Real.log (Real.log (p : ℝ))

/-- The value of the inverse at `log log p / (4 e)`. -/
noncomputable def thresholdW (p : ℕ) : ℝ :=
  positiveLambertW (Lambda p / (4 * Real.exp 1))

/-- The unrounded order at the base-four threshold. -/
noncomputable def thresholdY (p : ℕ) : ℝ := Lambda p / thresholdW p

/-- The finite initial convention is exactly m(0)=m(1)=m(2)=2. -/
noncomputable def order (p : ℕ) : ℕ :=
  if 3 ≤ p then Nat.ceil (thresholdY p) else 2

end IntervalSums.SharpLambertThreshold4

end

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
  sorry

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
  sorry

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
  sorry

end T4.Palomar
