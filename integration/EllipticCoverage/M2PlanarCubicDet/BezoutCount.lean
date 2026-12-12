-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

@[expose] public section

/-!
# Bezout count for the weighted planar cubic

Any auxiliary polynomial `G(x,w)` restricted to the curve
`F(x,w) = x^3 - d w^2 + a x + b = 0` (with `d ≠ 0`) can be reduced modulo
`d w^2 - (x^3 + a x + b)` to the normal form `P(x) + Q(x) w`.  Substituting
`w^2 = (x^3 + a x + b) / d` and eliminating `w` gives the single univariate
eliminant

`R(x) = d * P(x)^2 - Q(x)^2 * (x^3 + a x + b)`.

Because `x^3 + a x + b` is not a square (it is a monic cubic, hence has odd
degree), any nonzero reduced `P + Q w` produces a nonzero `R`; its degree is at
most `2D + 3` when `deg P, deg Q ≤ D`.  Hence the common zeros on the curve of
`P + Q w` have at most `2D + 3` distinct abscissae.  This provides an
elementary replacement for a general plane Bezout theorem.
-/

namespace EllipticCoverage.M2PlanarCubicDet

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The cubic `g(x) = x^3 + a x + b`. -/
def cubic (a b : K) : K[X] := X ^ 3 + C a * X + C b

/-- The univariate eliminant `R(x) = d P(x)^2 - Q(x)^2 g(x)`. -/
def auxPoly (d a b : K) (P Q : K[X]) : K[X] :=
  C d * P ^ 2 - Q ^ 2 * cubic a b

lemma cubic_ne_zero (a b : K) : cubic a b ≠ 0 := by
  intro h
  have hd : (cubic a b).natDegree = 3 := by
    unfold cubic
    compute_degree!
  rw [h, natDegree_zero] at hd
  omega

lemma cubic_natDegree (a b : K) : (cubic a b).natDegree = 3 := by
  unfold cubic
  compute_degree!

/-- On a point of the curve, a vanishing normal form produces a root of the
univariate eliminant. -/
lemma eval_auxPoly_eq_zero (d a b : K) (P Q : K[X]) (x w : K)
    (hF : x ^ 3 - d * w ^ 2 + a * x + b = 0)
    (hG : P.eval x + Q.eval x * w = 0) :
    (auxPoly d a b P Q).eval x = 0 := by
  unfold auxPoly cubic
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  have hg : x ^ 3 + a * x + b = d * w ^ 2 := by linear_combination hF
  have hp : P.eval x = -(Q.eval x * w) := by linear_combination hG
  rw [hg, hp]
  ring

/-- Degree of the eliminant is at most `2D + 3` when both parts have degree at
most `D`. -/
lemma natDegree_auxPoly_le (d a b : K) (P Q : K[X]) (D : ℕ)
    (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D) :
    (auxPoly d a b P Q).natDegree ≤ 2 * D + 3 := by
  unfold auxPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have hp2 : (P ^ 2).natDegree ≤ 2 * D := by
      rw [natDegree_pow]
      omega
    by_cases hd : d = 0
    · simp [hd]
    · rw [natDegree_C_mul hd]
      omega
  · have hq2 : (Q ^ 2).natDegree ≤ 2 * D := by
      rw [natDegree_pow]
      omega
    by_cases hQ : Q = 0
    · simp [hQ]
    · have hq2ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
      rw [natDegree_mul hq2ne (cubic_ne_zero a b), cubic_natDegree]
      omega

/-- A nonzero reduced normal form gives a nonzero eliminant.  The point is the
degree parity: the left side has even degree `2 deg P`, the right side has
degree `2 deg Q + 3`, which is odd. -/
lemma auxPoly_ne_zero_of_ne (d a b : K) (P Q : K[X]) (hd : d ≠ 0)
    (hPQ : P ≠ 0 ∨ Q ≠ 0) : auxPoly d a b P Q ≠ 0 := by
  intro hR
  unfold auxPoly at hR
  have heq : C d * P ^ 2 = Q ^ 2 * cubic a b := sub_eq_zero.mp hR
  have hPne : P ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at heq
    have hQ0 : Q = 0 := by
      rcases mul_eq_zero.mp heq.symm with h | h
      · exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
      · exact absurd h (cubic_ne_zero a b)
    rcases hPQ with h | h
    · exact h rfl
    · exact h hQ0
  have hQne : Q ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at heq
    have hP2 : P ^ 2 = 0 := by
      rcases mul_eq_zero.mp heq with h | h
      · exact absurd h (C_ne_zero.mpr hd)
      · exact h
    exact hPne ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hP2)
  have hnd := congrArg Polynomial.natDegree heq
  rw [natDegree_C_mul hd, natDegree_pow,
      natDegree_mul (pow_ne_zero 2 hQne) (cubic_ne_zero a b),
      natDegree_pow, cubic_natDegree] at hnd
  omega

/-- **Bezout abscissa count.**  A finite set of points on the curve, all lying
on a single nonzero reduced auxiliary form `P + Q w` of degree at most `D`,
projects to at most `2D + 3` distinct abscissae. -/
theorem card_abscissas_le (d a b : K) (P Q : K[X]) (D : ℕ)
    (hd : d ≠ 0) (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D)
    (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (S : Finset K)
    (hS : ∀ x ∈ S, ∃ w : K, x ^ 3 - d * w ^ 2 + a * x + b = 0 ∧
      P.eval x + Q.eval x * w = 0) :
    S.card ≤ 2 * D + 3 := by
  have hR : auxPoly d a b P Q ≠ 0 := auxPoly_ne_zero_of_ne d a b P Q hd hPQ
  have hsub : S.val ⊆ (auxPoly d a b P Q).roots := by
    intro x hx
    rw [Polynomial.mem_roots hR]
    obtain ⟨w, hF, hG⟩ := hS x (by simpa using hx)
    exact eval_auxPoly_eq_zero d a b P Q x w hF hG
  have h1 : S.card ≤ (auxPoly d a b P Q).natDegree :=
    Polynomial.card_le_degree_of_subset_roots hsub
  have h2 := natDegree_auxPoly_le d a b P Q D hP hQ
  omega

/-- A fibre of the first-coordinate projection over a curve point has at most
two points: its second coordinates are roots of a nonzero quadratic. -/
private lemma fiber_card_le_two (d a b : K) [DecidableEq K] (hd : d ≠ 0)
    (S : Finset (K × K))
    (hS : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (x0 : K) :
    (S.filter (fun p : K × K => p.1 = x0)).card ≤ 2 := by
  classical
  set c := x0 ^ 3 + a * x0 + b with hc
  set q : K[X] := C d * X ^ 2 - C c with hq
  have hqne : q ≠ 0 := by
    intro h0
    have := congrArg (fun r : K[X] => r.coeff 2) h0
    simp [hq, coeff_X_pow, hd] at this
  have himg : (S.filter (fun p : K × K => p.1 = x0)).card =
      ((S.filter (fun p : K × K => p.1 = x0)).image Prod.snd).card := by
    symm
    apply Finset.card_image_of_injOn
    intro p hp r hr hpr
    have hp1 : p.1 = x0 := (Finset.mem_filter.mp hp).2
    have hr1 : r.1 = x0 := (Finset.mem_filter.mp hr).2
    exact Prod.ext (hp1.trans hr1.symm) hpr
  rw [himg]
  have hroots : ((S.filter (fun p : K × K => p.1 = x0)).image Prod.snd).val ⊆
      q.roots := by
    intro w hw
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hw
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hp1 : p.1 = x0 := (Finset.mem_filter.mp hp).2
    rw [Polynomial.mem_roots hqne]
    rw [Polynomial.IsRoot, hq]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, hc]
    have hFp := hS p hpS
    rw [hp1, hpw] at hFp
    linear_combination -hFp
  have hle := Polynomial.card_le_degree_of_subset_roots hroots
  have hdeg : q.natDegree ≤ 2 := by
    rw [hq]
    refine (natDegree_sub_le _ _).trans ?_
    rw [max_le_iff]
    constructor
    · rw [natDegree_C_mul hd]; simp
    · simp
  omega

/-- **Two points per abscissa.**  A set of points of the curve projects to at
most two points over each abscissa. -/
theorem card_points_le_two_mul_card_image (d a b : K) [DecidableEq K] (hd : d ≠ 0)
    (S : Finset (K × K))
    (hS : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0) :
    S.card ≤ 2 * (S.image Prod.fst).card := by
  classical
  apply Finset.card_le_mul_card_image S 2
  intro x0 hx0
  exact fiber_card_le_two d a b hd S hS x0

/-- **Bezout point count.**  A finite set of points of the curve lying on a
single nonzero reduced auxiliary form of degree at most `D` has at most
`2 (2D + 3)` points. -/
theorem card_points_le (d a b : K) (P Q : K[X]) (D : ℕ) [DecidableEq K]
    (hd : d ≠ 0) (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D)
    (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (S : Finset (K × K))
    (hF : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hG : ∀ p : K × K, p ∈ S → P.eval p.1 + Q.eval p.1 * p.2 = 0) :
    S.card ≤ 2 * (2 * D + 3) := by
  have h1 := card_points_le_two_mul_card_image d a b hd S hF
  have h2 : (S.image Prod.fst).card ≤ 2 * D + 3 := by
    apply card_abscissas_le d a b P Q D hd hP hQ hPQ
    intro x hx
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.2, hF p hpS, hG p hpS⟩
  omega

end

end EllipticCoverage.M2PlanarCubicDet
