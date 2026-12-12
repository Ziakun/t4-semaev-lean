-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic
public import EllipticCoverage.M2PlanarBucketB.BasisBAndBezout

@[expose] public section

/-!
# Basis B: reduced forms and non-vanishing

On the curve `x^3 - d w^2 + a x + b = 0` one may substitute
`w^2 = (x^3 + a x + b)/d`.  For a Basis B coefficient vector `v` this reduces
the form `∑ v_b x^i w^j` to

`redEven(v)(x) + redOdd(v)(x) * w`,

where `redEven` collects the even `w`-powers and `redOdd` the odd ones.  Both
reduced polynomials are sums of terms `c * x^i * g(x)^m` with

`g(x) = x^3 + a x + b`.

The key point of this file is that the reduced pair cannot vanish identically
unless `v = 0`.  Indeed, `i + 3m` is the exact degree of `x^i g^m` because
`0 ≤ i < 3`; degrees are therefore distinct and the highest-degree term of a
nonzero coefficient combination cannot cancel.
-/

namespace EllipticCoverage.M2PlanarBucketB

open Polynomial Finset
open scoped BigOperators

noncomputable section

open EllipticCoverage.M2PlanarCubicDet

/-- The cubic `g(x) = x^3 + a x + b` is monic. -/
lemma cubic_monic {K : Type*} [Field K] (a b : K) : (cubic a b).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold cubic
    compute_degree!
  · unfold cubic
    simp

/-- `x^i g^m` has exact degree `i + 3m`. -/
lemma natDegree_term (K : Type*) [Field K] (g : K[X]) (hg : g.Monic) (hgdeg : g.natDegree = 3)
    (i m : ℕ) {c : K} (hc : c ≠ 0) :
    (C c * X ^ i * g ^ m).natDegree = i + 3 * m := by
  rw [mul_assoc, natDegree_C_mul hc]
  rw [Monic.natDegree_mul (monic_X_pow i) (hg.pow m)]
  have hgm : (g ^ m).natDegree = 3 * m := by
    rw [natDegree_pow, hgdeg]
    omega
  rw [hgm, natDegree_X_pow]

/-- The leading coefficient of `C c * x^i * g^m`. -/
lemma leadingCoeff_term (K : Type*) [Field K] (g : K[X]) (i m : ℕ) (c : K) :
    (C c * X ^ i * g ^ m).leadingCoeff = c * g.leadingCoeff ^ m := by
  rw [mul_assoc, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_X_pow, leadingCoeff_pow]
  ring

/-- **Monomial independence on a finset.**  A finite combination of terms
`c_b * x^{i_b} * g^{m_b}` with pairwise distinct degrees `i_b + 3m_b` on a
finset `s` is zero only when all its coefficients on `s` are zero. -/
lemma sum_monomials_eq_zero_on (K : Type*) [Field K] {ι : Type*}
    (g : K[X]) (hg : g.Monic) (hgdeg : g.natDegree = 3)
    (i : ι → ℕ) (m : ι → ℕ) (c : ι → K) (s : Finset ι)
    (hinj : ∀ b ∈ s, ∀ b' ∈ s, i b + 3 * m b = i b' + 3 * m b' → b = b')
    (h : (∑ b ∈ s, C (c b) * X ^ (i b) * g ^ (m b)) = 0) :
    ∀ b ∈ s, c b = 0 := by
  classical
  intro b0 hb0
  by_contra hc
  let t : Finset ι := s.filter (fun b => c b ≠ 0)
  have ht : t.Nonempty := ⟨b0, by simp [t, hb0, hc]⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image t (fun b => i b + 3 * m b) ht
  have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
  have hcb : c b ≠ 0 := (Finset.mem_filter.mp hb).2
  have hdeg : (C (c b) * X ^ (i b) * g ^ (m b)).natDegree = i b + 3 * m b :=
    natDegree_term K g hg hgdeg (i b) (m b) hcb
  have hcoeff : (∑ b ∈ s, C (c b) * X ^ (i b) * g ^ (m b)).coeff (i b + 3 * m b) = c b := by
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single b]
    · rw [← hdeg, coeff_natDegree]
      rw [leadingCoeff_term, hg.leadingCoeff]
      simp
    · intro b' hb's hb'ne
      by_cases hcb' : c b' = 0
      · simp [hcb']
      · have hb't : b' ∈ t := by simp [t, hb's, hcb']
        have hle : i b' + 3 * m b' ≤ i b + 3 * m b := hmax b' hb't
        have hlt : i b' + 3 * m b' < i b + 3 * m b := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exact absurd (hinj b' hb's b hbs heq) hb'ne
        exact coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_term K g hg hgdeg (i b') (m b') hcb']; exact hlt)
    · intro hmem
      exact absurd hbs hmem
  rw [h] at hcoeff
  exact hcb hcoeff.symm

/-- The reduced coefficient of the even powers of `w`. -/
def redEven {K : Type*} [Field K] (E : ℕ) (a b : K) (v : BasisBIdx E → K) : K[X] :=
  ∑ t ∈ Finset.univ.filter (fun t => Even (bJ t)),
    C (v t) * X ^ bI t * (cubic a b) ^ (bJ t / 2)

/-- The reduced coefficient of the odd powers of `w`. -/
def redOdd {K : Type*} [Field K] (E : ℕ) (a b : K) (v : BasisBIdx E → K) : K[X] :=
  ∑ t ∈ Finset.univ.filter (fun t => Odd (bJ t)),
    C (v t) * X ^ bI t * (cubic a b) ^ (bJ t / 2)

/-- If two Basis B indices have the same `i + 3⌊j/2⌋` and the same parity of
`j`, then they are equal. -/
lemma redDeg_inj {E : ℕ} {b b' : BasisBIdx E}
    (hpar : bJ b % 2 = bJ b' % 2)
    (h : bI b + 3 * (bJ b / 2) = bI b' + 3 * (bJ b' / 2)) : b = b' := by
  have hi_lt : bI b < 3 := bI_lt_three b
  have hi'_lt : bI b' < 3 := bI_lt_three b'
  have hi : bI b = bI b' := by omega
  have hm : bJ b / 2 = bJ b' / 2 := by omega
  have hj : bJ b = bJ b' := by
    have hb := Nat.div_add_mod (bJ b) 2
    have hb' := Nat.div_add_mod (bJ b') 2
    omega
  rcases b with ⟨i, j⟩
  rcases b' with ⟨i', j'⟩
  simp only [bI, bJ] at hi hj
  have hii : i = i' := Fin.ext hi
  subst i'
  have hjj : j = j' := Fin.ext hj
  subst j'
  rfl

/-- A nonzero even-`w` coefficient gives a nonzero even reduced polynomial. -/
theorem redEven_ne_zero_of_ne {K : Type*} [Field K] (E : ℕ) (a b : K)
    (v : BasisBIdx E → K) (t0 : BasisBIdx E) (hv : v t0 ≠ 0)
    (heven : Even (bJ t0)) : redEven E a b v ≠ 0 := by
  classical
  intro hzero
  have hsum : (∑ t ∈ Finset.univ.filter (fun t => Even (bJ t)),
      C (v t) * X ^ bI t * (cubic a b) ^ (bJ t / 2)) = 0 := by
    simpa [redEven] using hzero
  have hinj : ∀ x ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Even (bJ t)),
      ∀ y ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Even (bJ t)),
      bI x + 3 * (bJ x / 2) = bI y + 3 * (bJ y / 2) → x = y := by
    intro x hx y hy hxy
    apply redDeg_inj
    · rw [(Finset.mem_filter.mp hx).2 |> Nat.even_iff.mp,
          (Finset.mem_filter.mp hy).2 |> Nat.even_iff.mp]
    · exact hxy
  have hzero_all := sum_monomials_eq_zero_on K (cubic a b) (cubic_monic a b)
    (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) bI (fun t => bJ t / 2) v
    (Finset.univ.filter (fun t => Even (bJ t))) hinj hsum
  exact hv (hzero_all t0 (by simp [heven]))

/-- A nonzero odd-`w` coefficient gives a nonzero odd reduced polynomial. -/
theorem redOdd_ne_zero_of_ne {K : Type*} [Field K] (E : ℕ) (a b : K)
    (v : BasisBIdx E → K) (t0 : BasisBIdx E) (hv : v t0 ≠ 0)
    (hodd : Odd (bJ t0)) : redOdd E a b v ≠ 0 := by
  classical
  intro hzero
  have hsum : (∑ t ∈ Finset.univ.filter (fun t => Odd (bJ t)),
      C (v t) * X ^ bI t * (cubic a b) ^ (bJ t / 2)) = 0 := by
    simpa [redOdd] using hzero
  have hinj : ∀ x ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Odd (bJ t)),
      ∀ y ∈ (Finset.univ : Finset (BasisBIdx E)).filter (fun t => Odd (bJ t)),
      bI x + 3 * (bJ x / 2) = bI y + 3 * (bJ y / 2) → x = y := by
    intro x hx y hy hxy
    apply redDeg_inj
    · rw [(Finset.mem_filter.mp hx).2 |> Nat.odd_iff.mp,
          (Finset.mem_filter.mp hy).2 |> Nat.odd_iff.mp]
    · exact hxy
  have hzero_all := sum_monomials_eq_zero_on K (cubic a b) (cubic_monic a b)
    (EllipticCoverage.M2PlanarCubicDet.cubic_natDegree a b) bI (fun t => bJ t / 2) v
    (Finset.univ.filter (fun t => Odd (bJ t))) hinj hsum
  exact hv (hzero_all t0 (by simp [hodd]))

/-- A nonzero coefficient vector has a nonzero reduced even or odd part. -/
theorem redEven_ne_zero_or_redOdd_ne_zero {K : Type*} [Field K] (E : ℕ) (a b : K)
    (v : BasisBIdx E → K) (hv : ∃ t, v t ≠ 0) :
    redEven E a b v ≠ 0 ∨ redOdd E a b v ≠ 0 := by
  obtain ⟨t0, ht0⟩ := hv
  by_cases heven : Even (bJ t0)
  · exact Or.inl (redEven_ne_zero_of_ne E a b v t0 ht0 heven)
  · exact Or.inr (redOdd_ne_zero_of_ne E a b v t0 ht0 (Nat.not_even_iff_odd.mp heven))

end

end EllipticCoverage.M2PlanarBucketB
