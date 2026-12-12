-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

Weighted (degree-2E) basis and the nonzero-minor / Bezout step for the
small-|d| squareclass bucket.

The `6E`-monomial family used here is the triangular weighted Basis B family
`BasisBIdx (2*E) = Σ i : Fin 3, Fin (2*E - i + 1)`, i.e. the monomials
`x^i w^j` with `i < 3` and `j ≤ 2*E - i`.  This is a `6E`-element subset of the
rectangle `Fin 3 × Fin (2*E)`, and the results below transfer verbatim
from `M2PlanarBucketB` by instantiating `E ↦ 2*E`.
-/
module

public import EllipticCoverage.M2PlanarBucketB.All

@[expose] public section

open scoped BigOperators
open Matrix Finset

namespace EllipticCoverage.M3SmallDBucket

open EllipticCoverage.M2PlanarBucketB

/-- The weighted `6E`-monomial Basis B index set for `M(3)`: the triangle
`{x^i w^j : i < 3, j ≤ 2E - i}`. -/
abbrev WBIdx (E : ℕ) : Type := BasisBIdx (2 * E)

/-- Cardinality of the weighted basis: `6E`. -/
theorem card_WBIdx (E : ℕ) (hE : 1 ≤ E) :
    Fintype.card (WBIdx E) = 6 * E := by
  change Fintype.card (BasisBIdx (2 * E)) = 6 * E
  have h2 : 2 ≤ 2 * E := by omega
  rw [card_basisBIdx (2 * E) h2]
  omega

/-- General Leibniz determinant bound with a per-column bound `B j`. -/
theorem leibniz_det_bound_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (B : ι → ℚ)
    (hM : ∀ i j, |M i j| ≤ B j) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℚ) * ∏ j, B j := by
  classical
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤˣ) : ℚ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι,
            |((Equiv.Perm.sign σ : ℤˣ) : ℚ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, |M (σ i) i| := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [abs_mul, Finset.abs_prod]
          have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℚ)| = 1 := by
            exact_mod_cast Equiv.Perm.sign_abs σ
          rw [hs, one_mul]
    _ ≤ ∑ σ : Equiv.Perm ι, ∏ i, B i := by
          apply Finset.sum_le_sum
          intro σ _
          exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
    _ = ∑ _σ : Equiv.Perm ι, ∏ j, B j := by
          apply Finset.sum_congr rfl
          intro σ _
          rfl
    _ = (Nat.factorial (Fintype.card ι) : ℚ) * ∏ j, B j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Weighted Hadamard / Leibniz box bound for the weighted basis: if the
coordinates of every sample point are bounded by `X`, `W` then the determinant
of the weighted matrix is at most `k! * X^{Σ bI} * W^{Σ bJ}`. -/
theorem abs_det_WBIdx_le (E : ℕ) (X W : ℚ) (hX : 0 ≤ X)
    (ps : WBIdx E → ℚ × ℚ)
    (hx : ∀ i, |(ps i).1| ≤ X) (hw : ∀ i, |(ps i).2| ≤ W) :
    |(Matrix.of (fun i j => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det| ≤
      (Nat.factorial (Fintype.card (WBIdx E)) : ℚ) *
        (X ^ (∑ j : WBIdx E, bI j) * W ^ (∑ j : WBIdx E, bJ j)) := by
  classical
  have hgen := leibniz_det_bound_gen
    (Matrix.of (fun i j => (ps i).1 ^ bI j * (ps i).2 ^ bJ j))
    (fun j => X ^ bI j * W ^ bJ j)
    (fun i j => by
      simp only [Matrix.of_apply]
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
        (pow_le_pow_left₀ (abs_nonneg _) (hw i) _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg hX _))
  calc
    |(Matrix.of (fun i j => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det|
        ≤ (Nat.factorial (Fintype.card (WBIdx E)) : ℚ) *
            ∏ j : WBIdx E, (X ^ bI j * W ^ bJ j) := hgen
    _ = (Nat.factorial (Fintype.card (WBIdx E)) : ℚ) *
          (X ^ (∑ j : WBIdx E, bI j) * W ^ (∑ j : WBIdx E, bJ j)) := by
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum]

/-- Resultant/Bezout replacement: a nonzero weighted basis form has at most
`24E + 14` zeros on the curve.  This is `card_basisB_zeros_le` at `E ↦ 2E`. -/
theorem card_WBIdx_zeros_le {K : Type*} [Field K] [DecidableEq K]
    (E : ℕ) (a b d : K) (v : WBIdx E → K)
    (hE : 1 ≤ E) (hd : d ≠ 0) (hv : ∃ t, v t ≠ 0)
    (S : Finset (K × K))
    (hF : ∀ p ∈ S, p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hG : ∀ p ∈ S, (∑ t, v t * p.1 ^ bI t * p.2 ^ bJ t) = 0) :
    S.card ≤ 2 * (2 * (3 * (2 * E) + 2) + 3) := by
  have h2 : 2 ≤ 2 * E := by omega
  exact card_basisB_zeros_le (2 * E) a b d v h2 hd hv S hF hG

/-- Nonzero-minor extraction: if the integral on-curve sample set is larger
than the Bezout bound `24E + 14`, some injective selection of `6E` points has
nonzero determinant.  This is the contrapositive of
`card_basisB_le_of_all_minors_zero` at `E ↦ 2E`. -/
theorem exists_nonzero_minor_of_card_gt
    (E : ℕ) (hE : 1 ≤ E) (a b d : ℤ) (hd : d ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ p : ℤ × ℤ, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hcard : 2 * (2 * (3 * (2 * E) + 2) + 3) < S.card) :
    ∃ r : WBIdx E → {p : ℤ × ℤ // p ∈ S}, Function.Injective r ∧
      (Matrix.of
        (fun i j => ((r i).1.1 : ℚ) ^ bI j * ((r i).1.2 : ℚ) ^ bJ j)).det ≠ 0 := by
  classical
  by_contra h
  rw [not_exists] at h
  have hminor : ∀ r : WBIdx E → {p : ℤ × ℤ // p ∈ S}, Function.Injective r →
      (Matrix.of
        (fun i j => ((r i).1.1 : ℚ) ^ bI j * ((r i).1.2 : ℚ) ^ bJ j)).det = 0 := by
    intro r hr
    by_contra hne
    exact h r ⟨hr, hne⟩
  have h2 : 2 ≤ 2 * E := by omega
  have hle := card_basisB_le_of_same_class (2 * E) a b d h2 hd S hF hminor
  exact absurd hle (not_le.mpr hcard)

end EllipticCoverage.M3SmallDBucket
