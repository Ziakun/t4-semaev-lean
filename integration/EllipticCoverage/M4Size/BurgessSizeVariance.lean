-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Roots

public import Submission.CubefreeBurgess
public import Submission.Commons.NumberTheory.DivisorBound.card_divisors_le_rpow
public import EllipticCoverage.M2PVClose.SizeVariance
public import EllipticCoverage.M2PolyaVinogradov.PolyaVinogradov
public import EllipticCoverage.M2SizeVarianceModel.SecondMoment
public import EllipticCoverage.M3Final.SizeChebyshevClose
public import EllipticCoverage.M4Bucket.ScaledBucket

@[expose] public section

set_option linter.style.haveILetI false

/-!
# Burgess interval bounds for Jacobi symbols and the size variance
-/

namespace EllipticCoverage.M4Size

open Finset
open scoped BigOperators
open EllipticCoverage.M2SizeVarianceModel

/-- Burgess bound for the Jacobi-symbol interval sum, with the exponent
`(k+1)/(4k^2)+ε` and saving `H^(1-1/k)`. -/
theorem jacobiSym_interval_burgess (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
        ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
          C * (s : ℝ) ^ (((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2) + ε) *
            (M : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hB⟩ := Submission.CubefreeBurgess.cubefree_charSum_all_k ε hε k hk
  refine ⟨C₀ + 1, by positivity, ?_⟩
  intro s M hs hodd hsq
  letI : NeZero s := ⟨by omega⟩
  set χ : DirichletCharacter ℂ s := EllipticCoverage.M2PVClose.jacobiChar s with hχ
  have hprim : χ.IsPrimitive := EllipticCoverage.M2PVClose.jacobiChar_isPrimitive s hodd hsq
  have hne : χ ≠ 1 := EllipticCoverage.M2PolyaVinogradov.IsPrimitive.ne_one (by omega) hprim
  set α : ℝ := ((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2) + ε with hαdef
  set b : ℝ := 1 - 1 / (k : ℝ) with hbdef
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hbpos : 0 < b := by
    have hle : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkR
    rw [hbdef]; linarith
  have hbnonneg : 0 ≤ b := le_of_lt hbpos
  have hαpos : 0 < α := by
    rw [hαdef]
    have hden : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by positivity
    have hnum : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hfrac : 0 < ((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2) := div_pos hnum hden
    linarith
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hpow1 : (1 : ℝ) ≤ (s : ℝ) ^ α := Real.one_le_rpow hs1 (le_of_lt hαpos)
  have hcongr : (∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ))
      = ∑ v ∈ Finset.Icc 1 M, χ (v : ZMod s) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [hχ, EllipticCoverage.M2PVClose.jacobiChar_apply_natCast]
  rw [hcongr]
  let P : ℕ → ℂ := fun N => ∑ n ∈ Finset.range N, χ (n : ZMod s)
  have hP : ∀ N, P N = ∑ n ∈ Finset.range N, χ (n : ZMod s) := fun N => rfl
  have hper : ∀ a r : ℕ, P (a * s + r) = P r := by
    intro a
    induction a with
    | zero =>
        intro r
        simp [hP]
    | succ a ih =>
        intro r
        have h1 : (a + 1) * s + r = (a * s + r) + s := by
          rw [Nat.succ_mul]; omega
        rw [h1]
        change (∑ n ∈ Finset.range ((a * s + r) + s), χ (n : ZMod s))
          = (∑ n ∈ Finset.range r, χ (n : ZMod s))
        rw [Commons.NumberTheory.DirichletCharacter.prefix_periodic χ hne (a * s + r)]
        exact ih r
  have hzero : χ ((0 : ℕ) : ZMod s) = 0 := by
    rw [hχ, EllipticCoverage.M2PVClose.jacobiChar_apply_natCast]
    have hjs : jacobiSym (0 : ℤ) s = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨by omega, ?_⟩
      simp [Int.gcd]
      omega
    simpa using hjs
  have hsplit : P (M + 1) = ∑ v ∈ Finset.Icc 1 M, χ (v : ZMod s) := by
    change (∑ n ∈ Finset.range (M + 1), χ (n : ZMod s))
      = ∑ v ∈ Finset.Icc 1 M, χ (v : ZMod s)
    have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp), hzero, zero_add]
  rw [← hsplit]
  let N : ℕ := M + 1
  have hN : N = M + 1 := rfl
  have hdecomp' : N = (N / s) * s + N % s := by
    rw [mul_comm]; exact (Nat.div_add_mod N s).symm
  have hmod : P N = P (N % s) := by
    conv_lhs => rw [hdecomp']
    rw [hper]
  rw [hmod]
  set r : ℕ := N % s with hrdef
  have hrlt : r < s := Nat.mod_lt _ (by omega)
  have hsmall : ∀ j : ℕ, j ≤ s →
      ‖∑ v ∈ Finset.Icc 1 j, χ (v : ZMod s)‖ ≤
        (C₀ + 1) * (s : ℝ) ^ α * (j : ℝ) ^ b := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, norm_zero]
      positivity
    · have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      have hjpow1 : (1 : ℝ) ≤ (j : ℝ) ^ b := Real.one_le_rpow hjR hbnonneg
      by_cases hj1 : j = 1
      · subst hj1
        have hsum1 : (∑ v ∈ (Finset.Icc 1 1 : Finset ℕ), χ (v : ZMod s)) = 1 := by simp [hχ]
        rw [hsum1, norm_one]
        have hC1 : (1 : ℝ) ≤ C₀ + 1 := by linarith
        have hone : (1 : ℝ) ≤ (s : ℝ) ^ α * ((1:ℕ) : ℝ) ^ b := by
          simpa using hpow1
        have hCnonneg : (0 : ℝ) ≤ C₀ + 1 := by positivity
        calc (1 : ℝ) ≤ (C₀ + 1) := hC1
          _ = (C₀ + 1) * 1 := by ring
          _ ≤ (C₀ + 1) * ((s : ℝ) ^ α * ((1:ℕ) : ℝ) ^ b) := by
              exact mul_le_mul_of_nonneg_left hone hCnonneg
          _ = (C₀ + 1) * (s : ℝ) ^ α * ((1:ℕ) : ℝ) ^ b := by ring
      · have hj2 : 2 ≤ j := by omega
        have hH : 1 ≤ j - 1 := by omega
        have hHle : j - 1 ≤ s := by omega
        have hcubefree : ∀ p : ℕ, Nat.Prime p → ¬ p ^ 3 ∣ s := by
          intro p hp hp3
          have hp2 : ¬ p ^ 2 ∣ s := by
            intro h
            exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (by simpa [pow_two] using h)
          exact hp2 (dvd_trans (pow_dvd_pow p (by norm_num : 2 ≤ 3)) hp3)
        have hBurg := hB (q := s) hcubefree χ hprim hne (N := 1) (H := j - 1)
          (by norm_num) hH hHle
        have hIoc : Finset.Ioc 1 (1 + (j - 1)) = Finset.Ioc 1 j := by congr 1; omega
        rw [hIoc] at hBurg
        have hrewrite : (∑ v ∈ Finset.Icc 1 j, χ (v : ZMod s))
            = χ (1 : ZMod s) + ∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s) := by
          have hset : Finset.Icc 1 j = insert 1 (Finset.Ioc 1 j) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
            omega
          rw [hset, Finset.sum_insert (by simp)]
          simp
        have hchi1 : χ (1 : ZMod s) = 1 := by simp [hχ]
        rw [hrewrite, hchi1]
        have htri : ‖(1 : ℂ) + ∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖
            ≤ 1 + ‖∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖ := by
          calc ‖(1 : ℂ) + (∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s))‖
              ≤ ‖(1 : ℂ)‖ + ‖∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖ := norm_add_le _ _
            _ = 1 + ‖∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖ := by rw [norm_one]
        have hstep : 1 + ‖∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖
            ≤ 1 + C₀ * (s : ℝ) ^ α * (((j - 1 : ℕ)) : ℝ) ^ b := by
          linarith [hBurg]
        have hjm1 : (((j - 1 : ℕ)) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
        have hpowmono : (((j - 1 : ℕ)) : ℝ) ^ b ≤ (j : ℝ) ^ b :=
          Real.rpow_le_rpow (by positivity) hjm1 hbnonneg
        have hC₀nonneg : 0 ≤ C₀ := le_of_lt hC₀
        have hsα : 0 ≤ (s : ℝ) ^ α := Real.rpow_nonneg (by positivity) _
        have hC₀le : C₀ * (s : ℝ) ^ α * (((j - 1 : ℕ)) : ℝ) ^ b
            ≤ C₀ * (s : ℝ) ^ α * (j : ℝ) ^ b := by
          have h1 : (s : ℝ) ^ α * (((j - 1 : ℕ)) : ℝ) ^ b
              ≤ (s : ℝ) ^ α * (j : ℝ) ^ b := mul_le_mul_of_nonneg_left hpowmono hsα
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 hC₀nonneg
        have hone : (1 : ℝ) ≤ (s : ℝ) ^ α * (j : ℝ) ^ b := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (s : ℝ) ^ α * (j : ℝ) ^ b :=
                mul_le_mul hpow1 hjpow1 zero_le_one (le_trans zero_le_one hpow1)
        calc ‖(1 : ℂ) + ∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖
            ≤ 1 + ‖∑ v ∈ Finset.Ioc 1 j, χ (v : ZMod s)‖ := htri
          _ ≤ 1 + C₀ * (s : ℝ) ^ α * (((j - 1 : ℕ)) : ℝ) ^ b := hstep
          _ ≤ (s : ℝ) ^ α * (j : ℝ) ^ b + C₀ * ((s : ℝ) ^ α * (j : ℝ) ^ b) := by
              refine add_le_add hone ?_
              rw [← mul_assoc]; exact hC₀le
          _ = (C₀ + 1) * (s : ℝ) ^ α * (j : ℝ) ^ b := by ring
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · rw [hr0, hP 0]
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · have hre : r - 1 ≤ s := by omega
    have hsum_eq : P r = ∑ v ∈ Finset.Icc 1 (r - 1), χ (v : ZMod s) := by
      change (∑ n ∈ Finset.range r, χ (n : ZMod s))
        = ∑ v ∈ Finset.Icc 1 (r - 1), χ (v : ZMod s)
      have hset : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert (by simp), hzero, zero_add]
    rw [hsum_eq]
    have hbnd := hsmall (r - 1) hre
    have hrle : (r - 1 : ℕ) ≤ M := by omega
    have hpowM : (((r - 1 : ℕ)) : ℝ) ^ b ≤ (M : ℝ) ^ b :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrle) hbnonneg
    have hC : 0 ≤ (C₀ + 1) * (s : ℝ) ^ α := by positivity
    exact le_trans hbnd (mul_le_mul_of_nonneg_left hpowM hC)

end EllipticCoverage.M4Size

/-! ## Burgess-strength second moment machinery

We mirror the Pólya--Vinogradov second-moment chain, replacing the
`2 sqrt s (1 + log s)` correlation bound by the Burgess bound proved above.
-/

/-- Off-diagonal correlation bound using the Burgess interval estimate. -/
theorem correlation_norm_le_burgess
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (_hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    {e f H : ℕ} (he : e ≠ 0) (hf : f ≠ 0)
    (h2 : 2 ≤ e*f / (Nat.gcd e f)^2)
    (hodd : Odd (e*f / (Nat.gcd e f)^2))
    (hsq : Squarefree (e*f / (Nat.gcd e f)^2)) :
    ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ)‖
      ≤ ((Nat.gcd e f).divisors.card : ℝ) *
          (C₀ * ((e*f / (Nat.gcd e f)^2 : ℕ) : ℝ) ^ α * (H : ℝ) ^ b) := by
  set s := e*f / (Nat.gcd e f)^2 with hsdef
  have hcorr := EllipticCoverage.M2PVClose.correlation_expansion (e:=e) (f:=f) (N:=H) he hf
  rw [← hsdef] at hcorr
  rw [hcorr]
  have hmu : ∀ k : ℕ, ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
    intro k
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
  have hjs : ∀ k : ℕ, ‖(jacobiSym (k:ℤ) s : ℂ)‖ ≤ 1 := by
    intro k
    rw [Complex.norm_intCast]
    rcases jacobiSym.trichotomy (k:ℤ) s with h | h | h <;> rw [h] <;> norm_num
  calc ‖∑ k ∈ (Nat.gcd e f).divisors,
          (ArithmeticFunction.moebius k : ℂ) * (jacobiSym (k:ℤ) s : ℂ) *
            (∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ))‖
      ≤ ∑ k ∈ (Nat.gcd e f).divisors,
          ‖(ArithmeticFunction.moebius k : ℂ) * (jacobiSym (k:ℤ) s : ℂ) *
            (∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Nat.gcd e f).divisors,
          (C₀ * (s:ℝ) ^ α * (H : ℝ) ^ b) := by
        apply Finset.sum_le_sum
        intro k _
        have hS : ‖∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ)‖
            ≤ C₀ * (s:ℝ) ^ α * ((H / k : ℕ) : ℝ) ^ b :=
          hBurg s (H / k) h2 hodd hsq
        have hdivle : ((H / k : ℕ) : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast Nat.div_le_self H k
        have hpow : ((H / k : ℕ) : ℝ) ^ b ≤ (H : ℝ) ^ b :=
          Real.rpow_le_rpow (by positivity) hdivle hbnonneg
        calc ‖(ArithmeticFunction.moebius k : ℂ) * (jacobiSym (k:ℤ) s : ℂ) *
              (∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ))‖
            = ‖(ArithmeticFunction.moebius k : ℂ)‖ * ‖(jacobiSym (k:ℤ) s : ℂ)‖ *
                ‖∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ 1 * 1 * (C₀ * (s:ℝ) ^ α * ((H / k : ℕ) : ℝ) ^ b) := by
              exact mul_le_mul
                (mul_le_mul (hmu k) (hjs k) (norm_nonneg _) (by norm_num))
                hS (norm_nonneg _) (by norm_num)
          _ ≤ 1 * 1 * (C₀ * (s:ℝ) ^ α * (H : ℝ) ^ b) := by
              apply mul_le_mul_of_nonneg_left
              · exact mul_le_mul_of_nonneg_left hpow
                  (mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) α))
              · norm_num
          _ = C₀ * (s:ℝ) ^ α * (H : ℝ) ^ b := by ring
    _ = ((Nat.gcd e f).divisors.card : ℝ) *
          (C₀ * (s:ℝ) ^ α * (H : ℝ) ^ b) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Integer second moment with a Burgess off-diagonal correlation bound. -/
lemma integer_moment_burgess_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (D : Finset ℤ) (w : ℤ → ℂ) (g : ℤ → ℕ) (H : ℕ)
    (hg0 : ∀ d ∈ D, g d ≠ 0)
    (hodd : ∀ d ∈ D, Odd (g d))
    (hsq : ∀ d ∈ D, Squarefree (g d))
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, g d = g d' → d = d') :
    (∑ t ∈ Finset.Icc 1 H,
        ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)‖ ^ 2)
      ≤ ∑ d ∈ D, ∑ d' ∈ D,
            if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
              (C₀ * (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) ^ α *
                (H : ℝ) ^ b) := by
  rw [EllipticCoverage.M2SizeVarianceModel.second_moment_expansion_gen]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum
  intro d' hd'
  calc (w d * (starRingEnd ℂ) (w d') *
          (∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))).re
      ≤ ‖w d * (starRingEnd ℂ) (w d') *
          (∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))‖ :=
        Complex.re_le_norm _
    _ = ‖w d‖ * ‖w d'‖ *
          ‖∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ)‖ := by
        rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj]
    _ ≤ if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
        else ‖w d‖ * ‖w d'‖ *
          ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
          (C₀ * (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) ^ α *
            (H : ℝ) ^ b) := by
        by_cases h : d = d'
        · subst h
          rw [ite_eq_left rfl]
          have hdiag := EllipticCoverage.M2PVClose.diagonal_bound (e := g d) (H := H) (hg0 d hd)
          have hC : (∑ t ∈ Finset.Icc 1 H,
              (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d) : ℂ))
              = ∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) (g d) : ℂ)^2 := by
            apply Finset.sum_congr rfl; intro t _; rw [pow_two]
          rw [hC]
          calc ‖w d‖ * ‖w d‖ *
                ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) (g d) : ℂ)^2‖
              ≤ ‖w d‖ * ‖w d‖ * (H : ℝ) := by
                apply mul_le_mul_of_nonneg_left hdiag
                positivity
            _ = ‖w d‖ ^ 2 * (H : ℝ) := by ring
        · rw [ite_eq_right h]
          have hgf : g d ≠ g d' := by
            intro heq; exact h (hinj d hd d' hd' heq)
          have hspec := EllipticCoverage.M2SizeVarianceModel.offDiagonal_spec (e := g d) (f := g d')
            (hg0 d hd) (hg0 d' hd') (hodd d hd) (hodd d' hd')
            (hsq d hd) (hsq d' hd') hgf
          have hcorr := correlation_norm_le_burgess hBurg hαpos hbnonneg hC₀
            (e := g d) (f := g d') (H := H) (hg0 d hd) (hg0 d' hd')
            hspec.1 hspec.2.1 hspec.2.2
          calc ‖w d‖ * ‖w d'‖ *
                ‖∑ t ∈ Finset.Icc 1 H,
                  (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ)‖
              ≤ ‖w d‖ * ‖w d'‖ *
                (((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
                  (C₀ * (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) ^ α *
                    (H : ℝ) ^ b)) := by
                apply mul_le_mul_of_nonneg_left hcorr
                positivity
            _ = ‖w d‖ * ‖w d'‖ *
                ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
                (C₀ * (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) ^ α *
                  (H : ℝ) ^ b) := by ring

/-- Sign-class second moment with a Burgess off-diagonal bound. -/
lemma class_moment_burgess_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (D : Finset ℤ) (w : ℤ → ℂ) (H : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, EllipticCoverage.M2SizeVarianceModel.oddPartOf d = EllipticCoverage.M2SizeVarianceModel.oddPartOf d' → d = d') :
    (∑ t ∈ Finset.Icc 1 H,
        ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2)
      ≤ ∑ d ∈ D, ∑ d' ∈ D,
          if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
          else ‖w d‖ * ‖w d'‖ *
            ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
            (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α *
              (H : ℝ) ^ b) := by
  exact integer_moment_burgess_le hBurg hαpos hbnonneg hC₀ D w (fun d => EllipticCoverage.M2SizeVarianceModel.oddPartOf d) H
    (fun d hd => EllipticCoverage.M2SizeVarianceModel.oddPartOf_ne_zero (hD d hd).1)
    (fun d hd => EllipticCoverage.M2SizeVarianceModel.oddPartOf_odd (hD d hd).2)
    (fun d hd => EllipticCoverage.M2SizeVarianceModel.oddPartOf_squarefree (hD d hd).2)
    hinj
set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_burgess_class_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (D : Finset ℤ) (w : ℤ → ℂ) (P : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
            if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
              (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') / (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α * ((2 * P : ℕ) : ℝ) ^ b) := by
  let S := (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2)
  have hper : ∀ p ∈ S,
      ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2
        ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
            ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (p:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.2
    exact EllipticCoverage.M2SizeVarianceModel.class_norm_sum_sq_le p hpp hp2 D w hD
  calc (∑ p ∈ S, ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ ∑ p ∈ S, (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (p:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum hper
    _ = (8 : ℝ) * ∑ p ∈ S, ∑ c : Fin 4 × Fin 2,
          ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (p:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (8 : ℝ) * ∑ c : Fin 4 × Fin 2, ∑ p ∈ S,
          ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (p:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
            if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
              (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') / (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α * ((2 * P : ℕ) : ℝ) ^ b) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro c _
        have hsub : S ⊆ Finset.Icc 1 (2 * P) := by
          intro p hp
          have hpI : P ≤ p ∧ p < 2 * P := by
            simpa [S, Finset.mem_Ico] using (Finset.mem_filter.mp hp).1
          have hpge : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
          rw [Finset.mem_Icc]
          constructor <;> omega
        have hDc : ∀ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, d ≠ 0 ∧ Squarefree d.natAbs := by
          intro d hd
          have hd' : d ∈ D ∧ EllipticCoverage.M2SizeVarianceModel.classIdx d = c := by simpa [EllipticCoverage.M2SizeVarianceModel.Dclass] using hd
          exact hD d hd'.1
        have hinj : ∀ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∀ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d = EllipticCoverage.M2SizeVarianceModel.oddPartOf d' → d = d' := by
          intro d hd d' hd' he
          have hdmem : d ∈ D ∧ EllipticCoverage.M2SizeVarianceModel.classIdx d = c := by simpa [EllipticCoverage.M2SizeVarianceModel.Dclass] using hd
          have hdmem' : d' ∈ D ∧ EllipticCoverage.M2SizeVarianceModel.classIdx d' = c := by simpa [EllipticCoverage.M2SizeVarianceModel.Dclass] using hd'
          have hcd : EllipticCoverage.M2SizeVarianceModel.classIdx d = c := hdmem.2
          have hcd' : EllipticCoverage.M2SizeVarianceModel.classIdx d' = c := hdmem'.2
          have hk : EllipticCoverage.M2SizeVarianceModel.kappaOf d = EllipticCoverage.M2SizeVarianceModel.kappaOf d' := EllipticCoverage.M2SizeVarianceModel.classIdx_eq_kappa (hcd.trans hcd'.symm)
          calc d = EllipticCoverage.M2SizeVarianceModel.kappaOf d * (EllipticCoverage.M2SizeVarianceModel.oddPartOf d : ℤ) := EllipticCoverage.M2SizeVarianceModel.eq_kappa_mul_oddPart d
            _ = EllipticCoverage.M2SizeVarianceModel.kappaOf d' * (EllipticCoverage.M2SizeVarianceModel.oddPartOf d' : ℤ) := by rw [hk, he]
            _ = d' := (EllipticCoverage.M2SizeVarianceModel.eq_kappa_mul_oddPart d').symm
        calc (∑ p ∈ S,
              ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (p:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2)
            ≤ ∑ t ∈ Finset.Icc 1 (2 * P),
                ‖∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, w d * (jacobiSym (t:ℤ) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) : ℂ)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (by
                intro t ht hnot
                positivity)
          _ ≤ ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
                if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
                else ‖w d‖ * ‖w d'‖ *
                  ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
                  (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') / (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α * ((2 * P : ℕ) : ℝ) ^ b) :=
              class_moment_burgess_le hBurg hαpos hbnonneg hC₀ (EllipticCoverage.M2SizeVarianceModel.Dclass D c) w (2 * P) hDc hinj


set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_burgess_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (D : Finset ℤ) (w : ℤ → ℂ) (P : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + ∑ d ∈ D, ∑ d' ∈ D,
            if d = d' then 0
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
              (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') / (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α * ((2 * P : ℕ) : ℝ) ^ b)) := by
  let H : ℝ := ((2 * P : ℕ) : ℝ)
  let A : ℤ → ℝ := fun d => ‖w d‖ ^ 2 * H
  let B : ℤ → ℤ → ℝ := fun d d' =>
    ‖w d‖ * ‖w d'‖ *
      ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
      (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d * EllipticCoverage.M2SizeVarianceModel.oddPartOf d') / (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d) (EllipticCoverage.M2SizeVarianceModel.oddPartOf d'))^2 : ℕ) : ℝ) ^ α * ((2 * P : ℕ) : ℝ) ^ b)
  let classTotal : ℝ := ∑ c : Fin 4 × Fin 2,
    ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
      if d = d' then A d else B d d'
  let diag : ℝ := H * ∑ d ∈ D, ‖w d‖ ^ 2
  let off : ℝ := ∑ d ∈ D, ∑ d' ∈ D, if d = d' then 0 else B d d'
  have hclass : (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2) ≤ (8 : ℝ) * classTotal := by
    simpa [classTotal, A, B, H, EllipticCoverage.M2SizeVarianceModel.Dclass]
      using prime_jacobi_second_moment_burgess_class_le hBurg hαpos hbnonneg hC₀ D w P hD
  have hsplit : classTotal =
      (∑ c : Fin 4 × Fin 2, ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
        if d = d' then A d else 0)
      + ∑ c : Fin 4 × Fin 2, ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
        if d = d' then 0 else B d d' := by
    dsimp [classTotal]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases h : d = d' <;> simp [h]
  have hdiag : (∑ c : Fin 4 × Fin 2, ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
        if d = d' then A d else 0) = diag := by
    have h1 : ∀ c : Fin 4 × Fin 2,
        (∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, if d = d' then A d else 0)
          = ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, A d := by
      intro c
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_ite_eq]
      simp [hd]
    simp_rw [h1]
    have h2 : (∑ c : Fin 4 × Fin 2, ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, A d) = ∑ d ∈ D, A d := by
      simpa [EllipticCoverage.M2SizeVarianceModel.Dclass] using (Finset.sum_fiberwise_of_maps_to
        (s := D) (t := Finset.univ) (g := EllipticCoverage.M2SizeVarianceModel.classIdx) (f := A)
        (fun d _ => Finset.mem_univ (EllipticCoverage.M2SizeVarianceModel.classIdx d)))
    rw [h2]
    dsimp [diag, A]
    rw [← Finset.sum_mul]
    ring
  have hclass_off :
      (∑ c : Fin 4 × Fin 2, ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c, ∑ d' ∈ EllipticCoverage.M2SizeVarianceModel.Dclass D c,
        if d = d' then 0 else B d d') ≤ off := by
    have hpairs := EllipticCoverage.M2SizeVarianceModel.sum_class_pairs_eq D EllipticCoverage.M2SizeVarianceModel.classIdx
      (fun d d' => if d = d' then 0 else B d d')
    simp only [EllipticCoverage.M2SizeVarianceModel.Dclass] at hpairs ⊢
    rw [hpairs]
    dsimp [off]
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro d' hd'
    by_cases h : d = d'
    · simp [h]
    · by_cases hc : EllipticCoverage.M2SizeVarianceModel.classIdx d = EllipticCoverage.M2SizeVarianceModel.classIdx d'
      · simp [h, hc]
      · simp [h, hc]
        dsimp [B]
        positivity
  have htotal : classTotal ≤ diag + off := by
    rw [hsplit, hdiag]
    linarith [hclass_off]
  calc (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (8 : ℝ) * classTotal := hclass
    _ ≤ (8 : ℝ) * (diag + off) := by
        apply mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ ≤ (32 : ℝ) * (diag + off) := by
        apply mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 32)
        have hB : ∀ d d' : ℤ, 0 ≤ B d d' := by
          intro d d'
          dsimp [B]
          positivity
        have hdiag_nonneg : 0 ≤ diag := by
          dsimp [diag]
          positivity
        have hoff_nonneg : 0 ≤ off := by
          dsimp [off]
          apply Finset.sum_nonneg
          intro d _
          apply Finset.sum_nonneg
          intro d' _
          by_cases h : d = d'
          · simp [h]
          · simp [h]
            exact hB d d'
        exact add_nonneg hdiag_nonneg hoff_nonneg




set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_burgess_max_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (D : Finset ℤ) (w : ℤ → ℂ) (P S T : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs)
    (hS : ∀ d ∈ D, ∀ d' ∈ D,
      1 ≤ (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ∧
      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ≤ S)
    (hT : ∀ d ∈ D, ∀ d' ∈ D,
      (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card ≤ T) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + (∑ d ∈ D, ‖w d‖) ^ 2 * (T : ℝ) *
            (C₀ * (S : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ b)) := by
  let H : ℝ := ((2 * P : ℕ) : ℝ)
  let diag : ℝ := ∑ d ∈ D, ‖w d‖ ^ 2
  let off : ℝ := ∑ d ∈ D, ∑ d' ∈ D,
    if d = d' then 0
    else ‖w d‖ * ‖w d'‖ *
      ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
          (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
      (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
          (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
            (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
        H ^ b)
  let M : ℝ := (T : ℝ) * (C₀ * (S : ℝ) ^ α * H ^ b)
  have hmain : (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2) ≤ (32 : ℝ) * (H * diag + off) := by
    simpa [H, diag, off] using
      prime_jacobi_second_moment_burgess_le hBurg hαpos hbnonneg hC₀ D w P hD
  have hoff : off ≤ (∑ d ∈ D, ‖w d‖) ^ 2 * M := by
    dsimp [off]
    calc (∑ d ∈ D, ∑ d' ∈ D,
          if d = d' then 0
          else ‖w d‖ * ‖w d'‖ *
            ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
            (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                  EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                  (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
              H ^ b))
        ≤ ∑ d ∈ D, ∑ d' ∈ D, ‖w d‖ * ‖w d'‖ * M := by
          apply Finset.sum_le_sum
          intro d hd
          apply Finset.sum_le_sum
          intro d' hd'
          by_cases h : d = d'
          · simp [h]
            positivity
          · simp only [h, ite_false]
            dsimp [M]
            have hs := hS d hd d' hd'
            have hs1 : 1 ≤ (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                  (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 := hs.1
            have hsS : (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                  (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ≤ S := hs.2
            have hpow : (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                  EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                  (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α
                ≤ (S : ℝ) ^ α :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsS) hαpos.le
            have hC0H : 0 ≤ C₀ * H ^ b := mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) b)
            have hfac : C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                  EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                  (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
                H ^ b
                ≤ C₀ * (S : ℝ) ^ α * H ^ b := by
              calc C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                    EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                  (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                    (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
                  H ^ b
                  = (C₀ * H ^ b) *
                    (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                      EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                      (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α := by
                    ring
                _ ≤ (C₀ * H ^ b) * (S : ℝ) ^ α :=
                    mul_le_mul_of_nonneg_left hpow hC0H
                _ = C₀ * (S : ℝ) ^ α * H ^ b := by ring
            have htau : ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ)
                ≤ (T : ℝ) := by
              exact_mod_cast hT d hd d' hd'
            have hfac2 : ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
                (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                  EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                    (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
                  H ^ b)
                ≤ (T : ℝ) * (C₀ * (S : ℝ) ^ α * H ^ b) := by
              apply mul_le_mul htau hfac
              · positivity
              · positivity
            calc ‖w d‖ * ‖w d'‖ *
                  ((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
                  (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                        EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                      (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
                    H ^ b)
                = (‖w d‖ * ‖w d'‖) *
                  (((Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card : ℝ) *
                    (C₀ * (((EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
                          EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
                        (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
                          (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 : ℕ) : ℝ) ^ α *
                      H ^ b)) := by ring
              _ ≤ (‖w d‖ * ‖w d'‖) *
                  ((T : ℝ) * (C₀ * (S : ℝ) ^ α * H ^ b)) := by
                  apply mul_le_mul_of_nonneg_left hfac2
                  positivity
      _ = (∑ d ∈ D, ‖w d‖) ^ 2 * M := by
          rw [pow_two, Finset.sum_mul_sum]
          simp_rw [Finset.sum_mul]
  calc (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * (H * diag + off) := hmain
    _ ≤ (32 : ℝ) * (H * diag + (∑ d ∈ D, ‖w d‖) ^ 2 * M) := by
        apply mul_le_mul_of_nonneg_left
        · linarith [hoff]
        · norm_num
    _ = (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + (∑ d ∈ D, ‖w d‖) ^ 2 * (T : ℝ) *
            (C₀ * (S : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ b)) := by
        dsimp [H, diag, M]
        ring

/-! ## Elementary bounds used to feed the Burgess second moment -/

lemma oddPartOf_le_natAbs (d : ℤ) :
    EllipticCoverage.M2SizeVarianceModel.oddPartOf d ≤ d.natAbs := by
  unfold EllipticCoverage.M2SizeVarianceModel.oddPartOf
    EllipticCoverage.M2SizeVarianceModel.oddPartNat
  split <;> omega

lemma natAbs_squarefreeCore_le_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    (EllipticCoverage.M2SizeVarianceModel.squarefreeCore z).natAbs ≤ z.natAbs := by
  have hspec := (EllipticCoverage.M2SizeVarianceModel.squareRoot_sq_mul_squarefreeCore z).1
  have hdvd : EllipticCoverage.M2SizeVarianceModel.squarefreeCore z ∣ z :=
    ⟨EllipticCoverage.M2SizeVarianceModel.squareRoot z ^ 2, by
      rw [mul_comm]
      exact hspec.symm⟩
  rcases hdvd with ⟨k, hk⟩
  have hdvdnat :
      (EllipticCoverage.M2SizeVarianceModel.squarefreeCore z).natAbs ∣ z.natAbs := by
    refine ⟨k.natAbs, ?_⟩
    calc z.natAbs = (EllipticCoverage.M2SizeVarianceModel.squarefreeCore z * k).natAbs := by
          conv_lhs => rw [hk]
      _ = (EllipticCoverage.M2SizeVarianceModel.squarefreeCore z).natAbs * k.natAbs :=
          Int.natAbs_mul _ _
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvdnat

lemma abs_curvePoly_le {a b x : ℤ} {X : ℕ} {H₀ : ℝ}
    (hx1 : (1 : ℤ) ≤ x) (hxX : x ≤ (X : ℤ))
    (ha : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2)
    (hb : |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3) (hH₀ : 0 ≤ H₀) :
    |(EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ℝ)|
      ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 := by
  have hxnn : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 0 ≤ x)
  have hxabs : |(x : ℝ)| ≤ (X : ℝ) := by
    rw [abs_of_nonneg hxnn]
    exact_mod_cast hxX
  have hx3 : |(x : ℝ) ^ 3| ≤ (X : ℝ) ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hxabs 3
  have hax : |(a : ℝ) * (x : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 := by
    calc |(a : ℝ) * (x : ℝ)| = |(a : ℝ)| * |(x : ℝ)| := abs_mul _ _
      _ ≤ (H₀ * (X : ℝ) ^ 2) * (X : ℝ) :=
          mul_le_mul ha hxabs (abs_nonneg _) (by positivity)
      _ = H₀ * (X : ℝ) ^ 3 := by ring
  rw [show (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ℝ)
      = (x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ) by
    simp only [EllipticCoverage.M2SizeVarianceModel.curvePoly]; push_cast; ring]
  calc |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ)|
      ≤ |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ (|(x : ℝ) ^ 3| + |(a : ℝ) * (x : ℝ)|) + |(b : ℝ)| := by
        linarith [abs_add_le ((x : ℝ) ^ 3) ((a : ℝ) * (x : ℝ))]
    _ ≤ ((X : ℝ) ^ 3 + H₀ * (X : ℝ) ^ 3) + H₀ * (X : ℝ) ^ 3 := by linarith
    _ = (1 + 2 * H₀) * (X : ℝ) ^ 3 := by ring

lemma bucketSupport_erase_one_natAbs_le
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀) {a bpoly : ℤ} {X : ℕ}
    (ha : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2)
    (hb : |(bpoly : ℝ)| ≤ H₀ * (X : ℝ) ^ 3) :
    ∀ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      (d.natAbs : ℝ)
        ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3
          + ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) := by
  intro d hd
  have hdmem : d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X :=
    Finset.mem_of_mem_erase hd
  simp only [EllipticCoverage.M2SizeVarianceModel.bucketSupport, Finset.mem_erase,
    Finset.mem_image] at hdmem
  obtain ⟨x, hxIcc, hxcore⟩ := hdmem.2
  have hx1 : (1 : ℤ) ≤ x := (Finset.mem_Icc.mp hxIcc).1
  have hxX : x ≤ (X : ℤ) := (Finset.mem_Icc.mp hxIcc).2
  set z : ℤ := EllipticCoverage.M2SizeVarianceModel.curvePoly a bpoly x
  have hd_eq : d = EllipticCoverage.M2SizeVarianceModel.squarefreeCore z := hxcore.symm
  have hzabs : |(z : ℝ)| ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 :=
    abs_curvePoly_le hx1 hxX ha hb hH₀
  by_cases hz : z = 0
  · have hd0 : d = EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0 := by
      rw [hd_eq, hz]
    have hconst : (d.natAbs : ℝ)
        = ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) := by
      rw [hd0]
    rw [hconst]
    have hnon : (0 : ℝ) ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 := by positivity
    linarith
  · have hle := natAbs_squarefreeCore_le_of_ne_zero hz
    have hle' : ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore z).natAbs : ℝ)
        ≤ (z.natAbs : ℝ) := by exact_mod_cast hle
    have hzn : (z.natAbs : ℝ) = |(z : ℝ)| := by
      have h1 : ((z.natAbs : ℤ) : ℝ) = (z.natAbs : ℝ) := by norm_num
      rw [← h1, Int.natCast_natAbs, Int.cast_abs]
    calc (d.natAbs : ℝ)
        = ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore z).natAbs : ℝ) := by
          rw [hd_eq]
      _ ≤ (z.natAbs : ℝ) := hle'
      _ = |(z : ℝ)| := hzn
      _ ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 := hzabs
      _ ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3
          + ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) :=
          le_add_of_nonneg_right (by positivity)

theorem curve_bucket_second_moment_burgess_le
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (a bpoly : ℤ) (X P S T : ℕ)
    (hS : ∀ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      ∀ d' ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      1 ≤ (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ∧
      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ≤ S)
    (hT : ∀ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      ∀ d' ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card ≤ T) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
            (EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ) *
              (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) *
            ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ)‖ ^ 2)
        + (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ)‖) ^ 2
            * (T : ℝ) *
            (C₀ * (S : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ b)) := by
  have hD : ∀ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
      d ≠ 0 ∧ Squarefree d.natAbs := by
    intro d hd
    exact EllipticCoverage.M2SizeVarianceModel.bucketSupport_spec a bpoly X d
      (Finset.mem_of_mem_erase hd)
  simpa using
    prime_jacobi_second_moment_burgess_max_le hBurg hαpos hbnonneg hC₀
      ((EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1)
      (fun d => (EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ))
      P S T hD hS hT

lemma oddPartOf_pos {d : ℤ} (hd : d ≠ 0) :
    0 < EllipticCoverage.M2SizeVarianceModel.oddPartOf d := by
  unfold EllipticCoverage.M2SizeVarianceModel.oddPartOf
    EllipticCoverage.M2SizeVarianceModel.oddPartNat
  have hn : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  by_cases h : Even d.natAbs
  · rw [ite_eq_left h]
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp h
    have hkpos : 0 < k := by omega
    omega
  · rw [ite_eq_right h]
    exact hn

noncomputable def burgessB (H₀ : ℝ) (X : ℕ) : ℝ :=
  (1 + 2 * H₀) * (X : ℝ) ^ 3
    + ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ)

noncomputable def burgessS (H₀ : ℝ) (X : ℕ) : ℕ :=
  Nat.ceil ((burgessB H₀ X) ^ 2) + 1

noncomputable def burgessT (η Cη H₀ : ℝ) (X : ℕ) : ℕ :=
  Nat.ceil (Cη * (burgessB H₀ X) ^ η) + 1

theorem curve_bucket_second_moment_burgess_bound
    {C₀ α b : ℝ}
    (hBurg : ∀ (s M : ℕ), 2 ≤ s → Odd s → Squarefree s →
      ‖∑ v ∈ Finset.Icc 1 M, (jacobiSym (v : ℤ) s : ℂ)‖ ≤
        C₀ * (s : ℝ) ^ α * (M : ℝ) ^ b)
    (hαpos : 0 < α) (hbnonneg : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    (η Cη : ℝ) (hη : 0 < η) (hCη : 0 ≤ Cη)
    (hdiv : ∀ n : ℕ, ((Nat.divisors n).card : ℝ) ≤ Cη * (n : ℝ) ^ η)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀) (a bpoly : ℤ) (X P : ℕ) (hX : 1 ≤ X)
    (ha : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2)
    (hb : |(bpoly : ℝ)| ≤ H₀ * (X : ℝ) ^ 3) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
            (EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ) *
              (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) *
            ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ)‖ ^ 2)
        + (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a bpoly X d : ℂ)‖) ^ 2
            * (burgessT η Cη H₀ X : ℝ) *
            (C₀ * (burgessS H₀ X : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ b)) := by
  set D := (EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X).erase 1 with hDdef
  set B : ℝ := burgessB H₀ X with hBdef
  have hXreal : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hBpos : 0 < B := by
    rw [hBdef, burgessB]
    have h1 : (1 : ℝ) ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 := by
      have hcoef : (1 : ℝ) ≤ 1 + 2 * H₀ := by linarith
      have hx3 : (1 : ℝ) ≤ (X : ℝ) ^ 3 := by
        nlinarith [hXreal, sq_nonneg ((X : ℝ) - 1)]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 :=
            mul_le_mul hcoef hx3 (by norm_num) (by linarith)
    have hc : (0 : ℝ) ≤ ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) :=
      by positivity
    linarith
  have hBle : ∀ d ∈ D, (d.natAbs : ℝ) ≤ B := by
    intro d hd
    rw [hBdef]
    exact bucketSupport_erase_one_natAbs_le hH₀ ha hb d hd
  have hS : ∀ d ∈ D, ∀ d' ∈ D,
      1 ≤ (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2 ∧
      (EllipticCoverage.M2SizeVarianceModel.oddPartOf d *
            EllipticCoverage.M2SizeVarianceModel.oddPartOf d') /
            (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
              (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')) ^ 2
        ≤ burgessS H₀ X := by
    intro d hd d' hd'
    have hdmem : d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X :=
      Finset.mem_of_mem_erase hd
    have hd'mem : d' ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X :=
      Finset.mem_of_mem_erase hd'
    have hdne : d ≠ 0 := (EllipticCoverage.M2SizeVarianceModel.bucketSupport_spec a bpoly X d hdmem).1
    have hd'ne : d' ≠ 0 := (EllipticCoverage.M2SizeVarianceModel.bucketSupport_spec a bpoly X d' hd'mem).1
    set e := EllipticCoverage.M2SizeVarianceModel.oddPartOf d with he
    set f := EllipticCoverage.M2SizeVarianceModel.oddPartOf d' with hf
    set g := Nat.gcd e f with hg
    have hepos : 0 < e := oddPartOf_pos hdne
    have hfpos : 0 < f := oddPartOf_pos hd'ne
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left f hepos
    have hge : g ∣ e := Nat.gcd_dvd_left e f
    have hgf : g ∣ f := Nat.gcd_dvd_right e f
    have hg2dvd : g ^ 2 ∣ e * f := by
      rcases hge with ⟨e₁, he₁⟩
      rcases hgf with ⟨f₁, hf₁⟩
      refine ⟨e₁ * f₁, ?_⟩
      rw [he₁, hf₁]
      ring
    have hefpos : 0 < e * f := Nat.mul_pos hepos hfpos
    have hquotpos : 0 < e * f / g ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hefpos hg2dvd) (pow_pos hgpos 2)
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hquotpos)
    · have hquotle : e * f / g ^ 2 ≤ e * f := Nat.div_le_self _ _
      have heB : (e : ℝ) ≤ B := by
        calc (e : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast oddPartOf_le_natAbs d
          _ ≤ B := hBle d hd
      have hfB : (f : ℝ) ≤ B := by
        calc (f : ℝ) ≤ (d'.natAbs : ℝ) := by exact_mod_cast oddPartOf_le_natAbs d'
          _ ≤ B := hBle d' hd'
      have hefB : ((e * f : ℕ) : ℝ) ≤ B ^ 2 := by
        rw [Nat.cast_mul, pow_two]
        exact mul_le_mul heB hfB (by positivity) (le_of_lt hBpos)
      have hqle : (((e * f / g ^ 2 : ℕ) : ℝ)) ≤ B ^ 2 := by
        exact le_trans (by exact_mod_cast hquotle) hefB
      have hceil : B ^ 2 ≤ (burgessS H₀ X : ℝ) := by
        rw [burgessS]
        have h1 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (B ^ 2) : ℝ) ≤ (Nat.ceil (B ^ 2) + 1 : ℕ) := by
          exact_mod_cast Nat.le_succ _
        exact le_trans h1 h2
      exact_mod_cast le_trans hqle hceil
  have hT : ∀ d ∈ D, ∀ d' ∈ D,
      (Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d')).divisors.card
        ≤ burgessT η Cη H₀ X := by
    intro d hd d' hd'
    have hdmem : d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X :=
      Finset.mem_of_mem_erase hd
    have hd'mem : d' ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a bpoly X :=
      Finset.mem_of_mem_erase hd'
    have hdne : d ≠ 0 := (EllipticCoverage.M2SizeVarianceModel.bucketSupport_spec a bpoly X d hdmem).1
    have hd'ne : d' ≠ 0 := (EllipticCoverage.M2SizeVarianceModel.bucketSupport_spec a bpoly X d' hd'mem).1
    set e := EllipticCoverage.M2SizeVarianceModel.oddPartOf d with he
    set f := EllipticCoverage.M2SizeVarianceModel.oddPartOf d' with hf
    set g := Nat.gcd e f with hg
    have hepos : 0 < e := oddPartOf_pos hdne
    have hfpos : 0 < f := oddPartOf_pos hd'ne
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left f hepos
    have hgB : (g : ℝ) ≤ B := by
      have hge : g ≤ e := Nat.gcd_le_left f hepos
      have heB : (e : ℝ) ≤ B := by
        calc (e : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast oddPartOf_le_natAbs d
          _ ≤ B := hBle d hd
      exact le_trans (by exact_mod_cast hge) heB
    have hgpow : (g : ℝ) ^ η ≤ B ^ η :=
      Real.rpow_le_rpow (by positivity) hgB (le_of_lt hη)
    have htau : ((Nat.divisors g).card : ℝ) ≤ Cη * (g : ℝ) ^ η := hdiv g
    have hmain : ((Nat.divisors g).card : ℝ) ≤ Cη * B ^ η :=
      le_trans htau (mul_le_mul_of_nonneg_left hgpow hCη)
    have hceil : Cη * B ^ η ≤ (burgessT η Cη H₀ X : ℝ) := by
      rw [burgessT]
      have h1 : Cη * B ^ η ≤ (Nat.ceil (Cη * B ^ η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Cη * B ^ η) : ℝ) ≤ (Nat.ceil (Cη * B ^ η) + 1 : ℕ) := by
        exact_mod_cast Nat.le_succ _
      exact le_trans h1 h2
    have hgcd_eq : Nat.gcd (EllipticCoverage.M2SizeVarianceModel.oddPartOf d)
        (EllipticCoverage.M2SizeVarianceModel.oddPartOf d') = g := by
      rw [← he, ← hf, ← hg]
    exact_mod_cast le_trans hmain hceil
  exact curve_bucket_second_moment_burgess_le hBurg hαpos hbnonneg hC₀ a bpoly X P
    (burgessS H₀ X) (burgessT η Cη H₀ X) hS hT

/-- The number of roots of the cubic `x ↦ x^3 + a x + b` in `[1, X]`. -/
def rootCount (a b : ℤ) (X : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x => EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0)).card

lemma legendreSym_natAbs_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (legendreSym p a).natAbs ≤ 1 := by
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff (p := p) a).mpr ha]
    simp
  · rcases legendreSym.eq_one_or_neg_one (p := p) ha with h | h <;> simp [h]

lemma rootCount_le_three (a b : ℤ) (X : ℕ) : rootCount a b X ≤ 3 := by
  classical
  let s : Finset ℤ :=
    (Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x => EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0)
  have hs : s.card = rootCount a b X := rfl
  rw [← hs]
  by_contra h
  have h4 : 4 ≤ s.card := by omega
  let P : Polynomial ℤ :=
    Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have heval : ∀ x ∈ s, P.eval x = 0 := by
    intro x hx
    have hxcurve : EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0 := (Finset.mem_filter.mp hx).2
    simpa [P, EllipticCoverage.M2SizeVarianceModel.curvePoly] using hxcurve
  have hdeg : P.natDegree ≤ 3 := by
    dsimp only [P]
    compute_degree!
  have hcard : P.natDegree < s.card := by omega
  have hPne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff 3 = 1 := by
      dsimp only [P]
      compute_degree!
    rw [hP0] at hcoeff
    simp at hcoeff
  exact hPne
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P s heval hcard)

lemma intervalPointCount_error_le_rootCount
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀) (a b : ℤ) (X p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (_hX : 1 ≤ X)
    (ha : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2)
    (hb : |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3)
    (hp : (1 + 2 * H₀) * (X : ℝ) ^ 3 < (p : ℝ) ^ 2) :
    ‖((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) - (X : ℂ) -
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) -
      ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ)‖
      ≤ (rootCount a b X : ℝ) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI : NeZero p := ⟨hp0⟩
  let I : Finset ℤ := Finset.Icc (1 : ℤ) (X : ℤ)
  let g : ℤ → ℤ := fun x => EllipticCoverage.M2SizeVarianceModel.squarefreeCore (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x)
  let s : Finset ℤ := I.image g
  let F : ℤ → ℂ := fun d => (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ) * (legendreSym p d : ℂ)
  let Corr : ℤ := ∑ x ∈ I,
    (if (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) then legendreSym p (g x) else 0)
  have hbid := EllipticCoverage.M2SizeVarianceModel.elliptic_interval_card_eq_bucket_sum p hp2 a b X
  have hbidC : (EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) =
      (X : ℂ) + (∑ d ∈ s, F d) - (Corr : ℂ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℂ)) hbid
    push_cast at hcast
    simpa [I, g, s, F, Corr] using hcast
  have hroot_imp : ∀ x ∈ I, (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) →
      EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0 := by
    intro x hx hd
    by_contra hz
    have hx1 : (1 : ℤ) ≤ x := (Finset.mem_Icc.mp hx).1
    have hxX : x ≤ (X : ℤ) := (Finset.mem_Icc.mp hx).2
    have hzabs : |(EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ℝ)| ≤ (1 + 2 * H₀) * (X : ℝ) ^ 3 :=
      abs_curvePoly_le hx1 hxX ha hb hH₀
    have hlt : |(EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ℝ)| < (p : ℝ) ^ 2 :=
      lt_of_le_of_lt hzabs hp
    have hspec := (EllipticCoverage.M2SizeVarianceModel.squareRoot_sq_mul_squarefreeCore
      (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x)).1
    rcases hd with ⟨k, hk⟩
    have hp2dvd : (p : ℤ) ^ 2 ∣ EllipticCoverage.M2SizeVarianceModel.curvePoly a b x := by
      refine ⟨k ^ 2 * EllipticCoverage.M2SizeVarianceModel.squarefreeCore (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x), ?_⟩
      calc EllipticCoverage.M2SizeVarianceModel.curvePoly a b x
          = EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) ^ 2 * EllipticCoverage.M2SizeVarianceModel.squarefreeCore (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) := hspec.symm
        _ = ((p : ℤ) * k) ^ 2 * EllipticCoverage.M2SizeVarianceModel.squarefreeCore (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) := by rw [hk]
        _ = (p : ℤ) ^ 2 * (k ^ 2 * EllipticCoverage.M2SizeVarianceModel.squarefreeCore (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x)) := by ring
    rcases hp2dvd with ⟨m, hm⟩
    have hmne : m ≠ 0 := by
      intro hm0
      apply hz
      rw [hm, hm0, mul_zero]
    have hmabs : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
    have hzabs_eq : |EllipticCoverage.M2SizeVarianceModel.curvePoly a b x| = (p : ℤ) ^ 2 * |m| := by
      rw [hm, abs_mul]
      congr 1
      rw [abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
    have hge_int : (p : ℤ) ^ 2 ≤ |EllipticCoverage.M2SizeVarianceModel.curvePoly a b x| := by
      rw [hzabs_eq]
      calc (p : ℤ) ^ 2 = (p : ℤ) ^ 2 * 1 := by ring
        _ ≤ (p : ℤ) ^ 2 * |m| := by gcongr
    have hge : (p : ℝ) ^ 2 ≤ |(EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ℝ)| := by
      have h1 : ((p : ℤ) ^ 2 : ℝ) ≤ ((|EllipticCoverage.M2SizeVarianceModel.curvePoly a b x| : ℤ) : ℝ) := by
        exact_mod_cast hge_int
      simpa using h1
    linarith
  have hsupp : ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X, F d = ∑ d ∈ s, F d := by
    by_cases h0 : (0 : ℤ) ∈ s
    · have hsup : EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X = s.erase 0 := rfl
      rw [hsup, ← Finset.sum_erase_add s F h0]
      simp [F]
    · have hsup : EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X = s := by
        change s.erase 0 = s
        exact Finset.erase_eq_of_notMem h0
      rw [hsup]
  have hsplit : ∑ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X, F d =
      (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ) +
        ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1, F d := by
    by_cases h1 : (1 : ℤ) ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X
    · rw [← Finset.sum_erase_add (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X) F h1]
      simp [F]
      ring
    · have hw1 : EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 = 0 := by
        rw [EllipticCoverage.M2SizeVarianceModel.bucketWeight]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        rw [Finset.mem_filter] at hx
        exact h1 (by
          rw [EllipticCoverage.M2SizeVarianceModel.bucketSupport, Finset.mem_erase, Finset.mem_image]
          exact ⟨by norm_num, x, hx.1, hx.2⟩)
      rw [Finset.erase_eq_of_notMem h1, hw1]
      simp
  have hjac : ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1, F d =
      ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ) := by
    apply Finset.sum_congr rfl
    intro d _
    simp only [F]
    rw [jacobiSym.legendreSym.to_jacobiSym]
  have hmain : ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) - (X : ℂ) -
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) -
      ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ) = -(Corr : ℂ) := by
    rw [hbidC, ← hsupp, hsplit, hjac]
    ring
  rw [hmain, norm_neg, Complex.norm_intCast]
  have hsq0 : EllipticCoverage.M2SizeVarianceModel.squareRoot (0 : ℤ) = 0 := by
    have hspec := EllipticCoverage.M2SizeVarianceModel.natSqRoot_sq_mul_natSqCore 0
    have hc : EllipticCoverage.M2SizeVarianceModel.natSqCore 0 ≠ 0 := hspec.2.ne_zero
    have h2 : EllipticCoverage.M2SizeVarianceModel.natSqRoot 0 ^ 2 = 0 := by
      rcases Nat.mul_eq_zero.mp hspec.1 with h | h
      · exact h
      · exact absurd h hc
    have h2' : EllipticCoverage.M2SizeVarianceModel.natSqRoot 0 *
        EllipticCoverage.M2SizeVarianceModel.natSqRoot 0 = 0 := by
      simpa [pow_two] using h2
    have hr : EllipticCoverage.M2SizeVarianceModel.natSqRoot 0 = 0 := by
      rcases Nat.mul_eq_zero.mp h2' with h | h <;> exact h
    simp [EllipticCoverage.M2SizeVarianceModel.squareRoot, hr]
  have hCorr : Corr.natAbs ≤ rootCount a b X := by
    have hterm : ∀ x ∈ I,
        (if (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) then
          legendreSym p (g x) else 0).natAbs
        ≤ (if EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0 then 1 else 0) := by
      intro x hx
      by_cases hz : EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0
      · have hdiv : (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) := by
          rw [hz, hsq0]
          exact dvd_zero _
        rw [ite_eq_left hdiv, ite_eq_left hz]
        exact legendreSym_natAbs_le_one p (g x)
      · have hndiv : ¬ (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) := by
          intro hd
          exact hz (hroot_imp x hx hd)
        rw [ite_eq_right hndiv, ite_eq_right hz]
        simp
    calc Corr.natAbs
        = (∑ x ∈ I,
            (if (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) then
              legendreSym p (g x) else 0)).natAbs := rfl
      _ ≤ ∑ x ∈ I,
            (if (p : ℤ) ∣ EllipticCoverage.M2SizeVarianceModel.squareRoot (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x) then
              legendreSym p (g x) else 0).natAbs :=
          Int.natAbs_sum_le I _
      _ ≤ ∑ x ∈ I, (if EllipticCoverage.M2SizeVarianceModel.curvePoly a b x = 0 then 1 else 0) :=
          Finset.sum_le_sum hterm
      _ = rootCount a b X := by
          simp [I, rootCount]
  have hcast : (Corr.natAbs : ℝ) = |(Corr : ℝ)| := by
    have h1 : ((Corr.natAbs : ℤ) : ℝ) = (Corr.natAbs : ℝ) := by norm_num
    rw [← h1, Int.natCast_natAbs, Int.cast_abs]
  rw [← hcast]
  exact_mod_cast hCorr


noncomputable def intervalErrorSq (a b : ℤ) (X : ℕ) (p : ℕ) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℝ) - (X : ℝ) -
      (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℝ)) ^ 2
  else 0

set_option maxHeartbeats 8000000 in
theorem prop_size_burgess_unconditional
    (H₀ C_X : ℝ) (hH₀ : 0 ≤ H₀) (hCX : 1 ≤ C_X) :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ (P X : ℕ) (a b : ℤ),
      P₀ ≤ P → 1 ≤ X → (X : ℝ) ≤ C_X * (P : ℝ) ^ ((1 : ℝ) / 2) →
      |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 →
      (1 / ((EllipticCoverage.M3Final.dyadicBlock P).card : ℝ)) *
        ∑ p ∈ EllipticCoverage.M3Final.dyadicBlock P, intervalErrorSq a b X p ≤
        C * Real.log (P : ℝ) *
          ((X : ℝ) ^ ((3 : ℝ) / 2) + (X : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 128 : ℝ))) := by
  classical
  let ε : ℝ := 1 / 10000
  let η : ℝ := 1 / 1000
  let α : ℝ := ((6 : ℝ) + 1) / (4 * (6 : ℝ) ^ 2) + ε
  let bb : ℝ := 1 - 1 / (6 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  have hη : 0 < η := by norm_num [η]
  have hα : 0 < α := by norm_num [α, ε]
  have hbbnonneg : 0 ≤ bb := by norm_num [bb]
  obtain ⟨C₀, hC₀pos, hBurg⟩ :=
    EllipticCoverage.M4Size.jacobiSym_interval_burgess 6 (by norm_num) ε hε
  obtain ⟨Cη, hCηpos, hdiv⟩ :=
    Commons.NumberTheory.DivisorBound.card_divisors_le_rpow η hη
  obtain ⟨C₃, hC₃pos, hC₃⟩ :=
    EllipticCoverage.M4Bucket.bucketWeight_second_moment_le H₀ hH₀
  let c0 : ℝ :=
    ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ)
  let Bcoef : ℝ := 1 + 2 * H₀ + c0
  let Cs : ℝ := Bcoef ^ 2 + 2
  let Ct : ℝ := Cη * Bcoef ^ η + 2
  let Cdiag : ℝ := 4 * (32 * (2 * C₃))
  let Coff : ℝ :=
    4 * (32 * C₀ * Ct * Cs ^ α * (2 : ℝ) ^ bb) * C_X ^ (3 * η + 6 * α)
  let C : ℝ := 2 * Cdiag + 2 * Coff + 18
  have hBcoef : 0 < Bcoef := by
    dsimp [Bcoef]
    have : 0 ≤ c0 := by positivity
    linarith
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  have hCt : 0 < Ct := by dsimp [Ct]; positivity
  have hCdiag : 0 < Cdiag := by dsimp [Cdiag]; positivity
  have hCoff : 0 < Coff := by
    dsimp [Coff]
    have hCXpos : 0 < C_X := by linarith
    have hpow : 0 < C_X ^ (3 * η + 6 * α) := Real.rpow_pos_of_pos hCXpos _
    positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, max 400000 (Nat.ceil (((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1)), ?_⟩
  intro P X a b hP hX hXsqrt ha hb
  have hP400 : 400000 ≤ P := le_trans (le_max_left _ _) hP
  have hPceil :
      Nat.ceil (((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1) ≤ P :=
    le_trans (le_max_right _ _) hP
  have hP1 : 1 ≤ P := by omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  let pR : ℝ := (P : ℝ)
  let x : ℝ := (X : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hxpos : 0 < x := by linarith
  have hDcoef_nonneg : 0 ≤ (1 + 2 * H₀) * C_X ^ 3 := by
    have hcx : 0 ≤ C_X ^ 3 := by
      have hCXnn : 0 ≤ C_X := by linarith
      positivity
    exact mul_nonneg (by linarith) hcx
  have hPd : ((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1 ≤ pR := by
    have h1 :
        ((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1 ≤
          (Nat.ceil (((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1) : ℝ) :=
      Nat.le_ceil _
    have h2 :
        ((Nat.ceil (((1 + 2 * H₀) * C_X ^ 3) ^ 2 + 1) : ℕ) : ℝ) ≤ pR := by
      dsimp [pR]; exact_mod_cast hPceil
    linarith
  have hDlt : (1 + 2 * H₀) * C_X ^ 3 < Real.sqrt pR := by
    rw [Real.lt_sqrt hDcoef_nonneg]
    linarith
  have hsqrtpos : 0 < Real.sqrt pR := Real.sqrt_pos_of_pos hPpos
  have hsqr : (Real.sqrt pR) ^ 2 = pR := Real.sq_sqrt (le_of_lt hPpos)
  have hx3le : x ^ 3 ≤ C_X ^ 3 * pR ^ ((3 : ℝ) / 2) := by
    have h1 : x ^ 3 ≤ (C_X * Real.sqrt pR) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity)
        (by simpa [Real.sqrt_eq_rpow, pR, x] using hXsqrt) 3
    have h2 : (C_X * Real.sqrt pR) ^ 3 = C_X ^ 3 * pR ^ ((3 : ℝ) / 2) := by
      have hp3 : (Real.sqrt pR) ^ 3 = pR ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow,
          ← Real.rpow_mul_natCast (le_of_lt hPpos) (1 / 2) 3]
        norm_num [pR]
      rw [mul_pow, hp3]
    rwa [h2] at h1
  have hP32 : pR ^ ((3 : ℝ) / 2) = pR * Real.sqrt pR := by
    have h : pR ^ ((3 : ℝ) / 2) = pR ^ (1 : ℝ) * pR ^ ((1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hPpos]
    rw [h, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsize : (1 + 2 * H₀) * x ^ 3 < pR ^ 2 := by
    have hcoef : 0 ≤ 1 + 2 * H₀ := by linarith
    have h1 :
        (1 + 2 * H₀) * x ^ 3 ≤
          ((1 + 2 * H₀) * C_X ^ 3) * pR ^ ((3 : ℝ) / 2) := by
      calc (1 + 2 * H₀) * x ^ 3
          ≤ (1 + 2 * H₀) * (C_X ^ 3 * pR ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hx3le hcoef
        _ = ((1 + 2 * H₀) * C_X ^ 3) * pR ^ ((3 : ℝ) / 2) := by ring
    have h2 : ((1 + 2 * H₀) * C_X ^ 3) * pR ^ ((3 : ℝ) / 2) < pR ^ 2 := by
      have hprod :
          0 < (Real.sqrt pR - (1 + 2 * H₀) * C_X ^ 3) * pR * Real.sqrt pR :=
        mul_pos (mul_pos (sub_pos.mpr hDlt) hPpos) hsqrtpos
      have hrew :
          ((1 + 2 * H₀) * C_X ^ 3) * pR ^ ((3 : ℝ) / 2)
            = ((1 + 2 * H₀) * C_X ^ 3) * pR * Real.sqrt pR := by
        rw [hP32]; ring
      rw [hrew]
      nlinarith [hprod, hsqr]
    linarith
  let block : Finset ℕ := EllipticCoverage.M3Final.dyadicBlock P
  let A : ℕ → ℝ := fun p =>
    if h : p.Prime then
      letI : Fact p.Prime := ⟨h⟩
      (EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℝ) - (X : ℝ) -
        (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℝ)
    else 0
  let B : ℕ → ℂ := fun p =>
    ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
      (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ)
  have hAeq : ∀ p ∈ block, intervalErrorSq a b X p = (A p) ^ 2 := by
    intro p hp
    have hp' := (EllipticCoverage.M3Final.mem_dyadicBlock.mp hp).2.2.1
    simp [intervalErrorSq, A, hp']
  have hpoint : ∀ p ∈ block, (A p) ^ 2 ≤ 2 * ‖B p‖ ^ 2 + 18 := by
    intro p hp
    have hpinfo := EllipticCoverage.M3Final.mem_dyadicBlock.mp hp
    have hpP : P ≤ p := hpinfo.1
    have hpP2 : (pR) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have h1 : pR ≤ (p : ℝ) := by dsimp [pR]; exact_mod_cast hpP
      nlinarith [h1, hPpos, (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    have hp_size : (1 + 2 * H₀) * (X : ℝ) ^ 3 < (p : ℝ) ^ 2 :=
      lt_of_lt_of_le (by simpa [pR, x] using hsize) hpP2
    have hp2 : p ≠ 2 := hpinfo.2.2.2
    have hp_prime : p.Prime := hpinfo.2.2.1
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have herr :=
      intervalPointCount_error_le_rootCount (H₀ := H₀) hH₀ a b X p hp2 hX ha hb hp_size
    have h3 : (rootCount a b X : ℝ) ≤ 3 := by exact_mod_cast rootCount_le_three a b X
    have herr' :
        ‖((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) - (X : ℂ) -
            (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) - B p‖ ≤ 3 :=
      le_trans herr h3
    have hArepr :
        (A p : ℂ) =
          B p + (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) - (X : ℂ) -
            (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) - B p) := by
      simp [A, B, hp_prime]
    have hnorm : ‖(A p : ℂ)‖ ≤ ‖B p‖ + 3 := by
      calc ‖(A p : ℂ)‖
          = ‖B p + (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) -
              (X : ℂ) -
              (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) - B p)‖ := by
              rw [hArepr]
        _ ≤ ‖B p‖ + ‖((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X : ℂ) -
              (X : ℂ) -
              (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X 1 : ℂ)) - B p‖ :=
              norm_add_le _ _
        _ ≤ ‖B p‖ + 3 := by linarith
    have hsqA : (A p) ^ 2 = ‖(A p : ℂ)‖ ^ 2 := by
      rw [show ((A p : ℂ)) = (A p : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsqnorm : ‖(A p : ℂ)‖ ^ 2 ≤ (‖B p‖ + 3) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hquad : (‖B p‖ + 3) ^ 2 ≤ 2 * ‖B p‖ ^ 2 + 18 := by
      nlinarith [sq_nonneg (‖B p‖ - 3)]
    rw [hsqA]
    linarith
  have hsumPoint :
      ∑ p ∈ block, (A p) ^ 2 ≤
        ∑ p ∈ block, (2 * ‖B p‖ ^ 2 + 18) :=
    Finset.sum_le_sum hpoint
  have hsumExpand :
      ∑ p ∈ block, (2 * ‖B p‖ ^ 2 + 18) =
        2 * (∑ p ∈ block, ‖B p‖ ^ 2) + 18 * (block.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : ∑ p ∈ block, 2 * ‖B p‖ ^ 2 = 2 * ∑ p ∈ block, ‖B p‖ ^ 2 := by
      rw [Finset.mul_sum]
    rw [hmul]
    ring
  have hsumA : ∑ p ∈ block, intervalErrorSq a b X p = ∑ p ∈ block, (A p) ^ 2 :=
    Finset.sum_congr rfl hAeq
  have hBmom :=
    curve_bucket_second_moment_burgess_bound (C₀ := C₀) (α := α) (b := bb)
      hBurg hα hbbnonneg hC₀pos.le η Cη hη hCηpos.le hdiv H₀ hH₀ a b X P hX ha hb
  have hBmom' :
      (∑ p ∈ block, ‖B p‖ ^ 2) ≤
        (32 : ℝ) * ((((2 * P : ℕ) : ℝ) *
            ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2)
          + (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
                ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ^ 2
              * (burgessT η Cη H₀ X : ℝ) *
              (C₀ * (burgessS H₀ X : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ bb)) := by
    simpa [block, EllipticCoverage.M3Final.dyadicBlock, B] using hBmom
  have hS2 :
      (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
          ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2) ≤
        C₃ * x ^ ((3 : ℝ) / 2) := by
    have hfull := hC₃ X a b hX ha hb
    have hsub := Finset.erase_subset (1 : ℤ)
      (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X)
    have hnn : ∀ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X,
        d ∉ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1 →
        (0 : ℝ) ≤ ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2 := by
      intro d hd hd'
      positivity
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have hfull' :
        (∑ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X,
            ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2) ≤
          C₃ * x ^ ((3 : ℝ) / 2) := by
      simpa [x, Complex.norm_natCast, sq] using hfull
    exact le_trans hle hfull'
  have hS1 :
      (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
          ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ≤ x := by
    have hfull := EllipticCoverage.M4Bucket.sum_bucketWeight_le a b X
    have hsub := Finset.erase_subset (1 : ℤ)
      (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X)
    have hnn : ∀ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X,
        d ∉ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1 →
        (0 : ℝ) ≤ ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ := by
      intro d hd hd'
      positivity
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have hfullR :
        (∑ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X,
            (EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℝ)) ≤ (X : ℝ) := by
      exact_mod_cast hfull
    have hfull' :
        (∑ d ∈ EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X,
            ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ≤ x := by
      simpa [x, Complex.norm_natCast] using hfullR
    exact le_trans hle hfull'
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hS2nonneg :
      0 ≤ ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
        ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2 := by positivity
  have hS1nonneg :
      0 ≤ ∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
        ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ := by positivity
  let BB : ℝ := burgessB H₀ X
  have hBBpos : 0 < BB := by
    dsimp [BB, burgessB]
    have h1 : (1 : ℝ) ≤ (1 + 2 * H₀) * x ^ 3 := by
      have hcoef : (1 : ℝ) ≤ 1 + 2 * H₀ := by linarith
      have hx3 : (1 : ℝ) ≤ x ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 3
        simpa using this
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + 2 * H₀) * x ^ 3 := mul_le_mul hcoef hx3 (by norm_num) (by linarith)
    have hc : (0 : ℝ) ≤ ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) := by
      positivity
    nlinarith [h1, hc]
  have hBBle : BB ≤ Bcoef * x ^ 3 := by
    dsimp [BB, burgessB, Bcoef, c0]
    have hx3 : (1 : ℝ) ≤ x ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 3
      simpa using this
    have hc : 0 ≤ ((EllipticCoverage.M2SizeVarianceModel.squarefreeCore 0).natAbs : ℝ) := by
      positivity
    nlinarith [hx3, hc]
  have hx6 : (1 : ℝ) ≤ x ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 6
    simpa using this
  have hSbound : (burgessS H₀ X : ℝ) ≤ Cs * x ^ 6 := by
    have hceil : ((Nat.ceil (BB ^ 2) : ℕ) : ℝ) ≤ BB ^ 2 + 1 :=
      (Nat.ceil_lt_add_one_of_gt_neg_one (by nlinarith [sq_nonneg BB] : (-1 : ℝ) < BB ^ 2)).le
    have hcast : ((Nat.ceil (BB ^ 2) + 1 : ℕ) : ℝ) ≤ BB ^ 2 + 2 := by
      push_cast
      linarith
    have hB2 : BB ^ 2 ≤ Bcoef ^ 2 * x ^ 6 := by
      have := pow_le_pow_left₀ hBBpos.le hBBle 2
      calc BB ^ 2 ≤ (Bcoef * x ^ 3) ^ 2 := this
        _ = Bcoef ^ 2 * x ^ 6 := by ring
    have hfin : BB ^ 2 + 2 ≤ (Bcoef ^ 2 + 2) * x ^ 6 := by
      nlinarith [hB2, hx6]
    have : (burgessS H₀ X : ℝ) = ((Nat.ceil (BB ^ 2) + 1 : ℕ) : ℝ) := by
      rw [burgessS]
    rw [this]
    exact le_trans hcast (by simpa [Cs] using hfin)
  have hTbound : (burgessT η Cη H₀ X : ℝ) ≤ Ct * x ^ (3 * η) := by
    have hBpow : BB ^ η ≤ (Bcoef * x ^ 3) ^ η :=
      Real.rpow_le_rpow (le_of_lt hBBpos) hBBle (le_of_lt hη)
    have hsplit : (Bcoef * x ^ 3) ^ η = Bcoef ^ η * x ^ (3 * η) := by
      rw [Real.mul_rpow (le_of_lt hBcoef) (by positivity)]
      rw [← Real.rpow_natCast_mul (le_of_lt hxpos) 3 η]
      norm_num
    have hceil : ((Nat.ceil (Cη * BB ^ η) : ℕ) : ℝ) ≤ Cη * BB ^ η + 1 :=
      (Nat.ceil_lt_add_one_of_gt_neg_one (by nlinarith [mul_pos hCηpos (Real.rpow_pos_of_pos hBBpos η)] : (-1 : ℝ) < Cη * BB ^ η)).le
    have hcast : ((Nat.ceil (Cη * BB ^ η) + 1 : ℕ) : ℝ) ≤ Cη * BB ^ η + 2 := by
      push_cast
      linarith
    have hx3η : (1 : ℝ) ≤ x ^ (3 * η) :=
      Real.one_le_rpow hx (by positivity)
    have hfin : Cη * BB ^ η + 2 ≤ (Cη * Bcoef ^ η + 2) * x ^ (3 * η) := by
      have hmono : Cη * BB ^ η ≤ Cη * (Bcoef ^ η * x ^ (3 * η)) := by
        exact mul_le_mul_of_nonneg_left (le_trans hBpow (le_of_eq hsplit)) hCηpos.le
      nlinarith [hmono, hx3η]
    have : (burgessT η Cη H₀ X : ℝ) = ((Nat.ceil (Cη * BB ^ η) + 1 : ℕ) : ℝ) := by
      rw [burgessT]
    rw [this]
    exact le_trans hcast (by simpa [Ct] using hfin)
  have hlog1 : 1 ≤ Real.log pR := by
    have hexp : Real.exp 1 ≤ pR := by
      have hlt : Real.exp 1 < (400000 : ℝ) := by
        nlinarith [Real.exp_one_lt_three]
      have : (400000 : ℝ) ≤ pR := by dsimp [pR]; exact_mod_cast hP400
      linarith
    have hmono := Real.log_le_log (Real.exp_pos 1) hexp
    simpa [Real.log_exp] using hmono
  have hlogpos : 0 < Real.log pR := by linarith
  have hcardlow := EllipticCoverage.M3Final.dyadicBlock_card_lower P hP400
  have hcardposNat := EllipticCoverage.M3Final.dyadicBlock_card_pos P hP400
  have hcardpos : (0 : ℝ) < (block.card : ℝ) := by
    dsimp [block]
    exact_mod_cast hcardposNat
  have hcardlow' : (1 / 4 : ℝ) * pR / Real.log pR ≤ (block.card : ℝ) := by
    simpa [block, pR] using hcardlow
  have hinv : (1 : ℝ) / (block.card : ℝ) ≤ 4 * Real.log pR / pR := by
    rw [div_le_div_iff₀ hcardpos hPpos]
    have hmul : pR ≤ (block.card : ℝ) * (4 * Real.log pR) := by
      have h := mul_le_mul_of_nonneg_right hcardlow' (by positivity : (0 : ℝ) ≤ 4 * Real.log pR)
      have hlogne : Real.log pR ≠ 0 := hlogpos.ne'
      field_simp [hlogne] at h
      linarith
    nlinarith [hmul]
  let BdiagC : ℝ := 32 * (2 * C₃)
  let BoffC : ℝ := 32 * C₀ * Ct * Cs ^ α * (2 : ℝ) ^ bb
  have hBbound :
      (∑ p ∈ block, ‖B p‖ ^ 2) ≤
        BdiagC * pR * x ^ ((3 : ℝ) / 2) +
          BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb := by
    have h2P : ((2 * P : ℕ) : ℝ) = 2 * pR := by
      push_cast; rfl
    have hSsq :
        (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
            ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ^ 2 ≤
          x ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hS1 2
    have hSα'' :
        (burgessS H₀ X : ℝ) ^ α ≤ Cs ^ α * x ^ (6 * α) := by
      calc (burgessS H₀ X : ℝ) ^ α ≤ (Cs * x ^ 6) ^ α :=
            Real.rpow_le_rpow (by positivity) hSbound hα.le
        _ = Cs ^ α * (x ^ 6) ^ α := by
            rw [Real.mul_rpow (le_of_lt hCs) (by positivity)]
        _ = Cs ^ α * x ^ (6 * α) := by
            rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ x) 6 α]
            norm_num
    have hTterm :
        (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
            ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ^ 2 *
          (burgessT η Cη H₀ X : ℝ) *
          (C₀ * (burgessS H₀ X : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ bb)
        ≤ x ^ 2 * (Ct * x ^ (3 * η)) *
            (C₀ * (Cs ^ α * x ^ (6 * α)) * ((2 : ℝ) ^ bb * pR ^ bb)) := by
      have h1 :
          (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
              ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖) ^ 2 *
            (burgessT η Cη H₀ X : ℝ) ≤ x ^ 2 * (Ct * x ^ (3 * η)) :=
        mul_le_mul hSsq hTbound (by positivity) (by positivity)
      have h2 :
          C₀ * (burgessS H₀ X : ℝ) ^ α * (((2 * P : ℕ) : ℝ)) ^ bb
            ≤ C₀ * (Cs ^ α * x ^ (6 * α)) * ((2 : ℝ) ^ bb * pR ^ bb) := by
        have h3 : C₀ * (burgessS H₀ X : ℝ) ^ α ≤ C₀ * (Cs ^ α * x ^ (6 * α)) :=
          mul_le_mul_of_nonneg_left hSα'' hC₀pos.le
        have h4 : (((2 * P : ℕ) : ℝ)) ^ bb ≤ (2 : ℝ) ^ bb * pR ^ bb := by
          rw [h2P, Real.mul_rpow (by norm_num) (le_of_lt hPpos)]
        exact mul_le_mul h3 h4 (by positivity) (by positivity)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hdiagterm :
        ((2 * P : ℕ) : ℝ) *
          (∑ d ∈ (EllipticCoverage.M2SizeVarianceModel.bucketSupport a b X).erase 1,
            ‖(EllipticCoverage.M2SizeVarianceModel.bucketWeight a b X d : ℂ)‖ ^ 2)
        ≤ (2 * pR) * (C₃ * x ^ ((3 : ℝ) / 2)) := by
      rw [h2P]
      exact mul_le_mul_of_nonneg_left hS2 (by positivity)
    have hcombined := add_le_add hdiagterm hTterm
    have hmul32 := mul_le_mul_of_nonneg_left hcombined (by norm_num : (0 : ℝ) ≤ 32)
    refine le_trans hBmom' (le_trans hmul32 ?_)
    have hxpow :
        x ^ (2 + 3 * η + 6 * α) = x ^ 2 * x ^ (3 * η) * x ^ (6 * α) := by
      rw [show 2 + 3 * η + 6 * α = 2 + (3 * η + 6 * α) by ring, Real.rpow_add hxpos]
      rw [Real.rpow_add (by positivity : (0 : ℝ) < x)]
      rw [Real.rpow_two]
      ring_nf
    rw [hxpow]
    dsimp [BdiagC, BoffC]
    apply le_of_eq
    ring_nf
  have hExp : bb - 1 + (3 * η + 6 * α) / 2 ≤ -(1 / 128 : ℝ) := by
    norm_num [bb, η, α, ε]
  have hp1 : (1 : ℝ) ≤ pR := by dsimp [pR]; exact_mod_cast hP1
  have hPpow :
      pR ^ (bb - 1) * pR ^ ((3 * η + 6 * α) / 2) ≤ pR ^ (-(1 / 128 : ℝ)) := by
    rw [← Real.rpow_add hPpos]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hExp])
  have hXpow :
      x ^ (3 * η + 6 * α) ≤
        C_X ^ (3 * η + 6 * α) * pR ^ ((3 * η + 6 * α) / 2) := by
    have hbase : x ≤ C_X * Real.sqrt pR := by simpa [Real.sqrt_eq_rpow, pR, x] using hXsqrt
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ 3 * η + 6 * α)
    calc x ^ (3 * η + 6 * α) ≤ (C_X * Real.sqrt pR) ^ (3 * η + 6 * α) := hpow
      _ = C_X ^ (3 * η + 6 * α) * (Real.sqrt pR) ^ (3 * η + 6 * α) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C_X ^ (3 * η + 6 * α) * pR ^ ((3 * η + 6 * α) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hPpos)]
          dsimp [pR]
          congr 1
          ring
  have hcore :
      x ^ (2 + 3 * η + 6 * α) * pR ^ (bb - 1) ≤
        C_X ^ (3 * η + 6 * α) * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
    have hxsplit2 : x ^ (2 + 3 * η + 6 * α) = x ^ 2 * x ^ (3 * η + 6 * α) := by
      rw [show 2 + 3 * η + 6 * α = 2 + (3 * η + 6 * α) by ring,
        Real.rpow_add hxpos]
      norm_num
    rw [hxsplit2]
    have hprod := mul_le_mul_of_nonneg_right hXpow (by positivity : (0 : ℝ) ≤ pR ^ (bb - 1))
    calc x ^ 2 * x ^ (3 * η + 6 * α) * pR ^ (bb - 1)
        = x ^ 2 * (x ^ (3 * η + 6 * α) * pR ^ (bb - 1)) := by ring
      _ ≤ x ^ 2 *
            ((C_X ^ (3 * η + 6 * α) * pR ^ ((3 * η + 6 * α) / 2)) *
              pR ^ (bb - 1)) := by
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C_X ^ (3 * η + 6 * α) * x ^ 2 *
            (pR ^ ((3 * η + 6 * α) / 2) * pR ^ (bb - 1)) := by ring
      _ = C_X ^ (3 * η + 6 * α) * x ^ 2 *
            pR ^ ((3 * η + 6 * α) / 2 + (bb - 1)) := by
          rw [Real.rpow_add hPpos]
      _ ≤ C_X ^ (3 * η + 6 * α) * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
          have hexp : (3 * η + 6 * α) / 2 + (bb - 1) ≤ -(1 / 128 : ℝ) := by
            linarith [hExp]
          have hle := Real.rpow_le_rpow_of_exponent_le hp1 hexp
          exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hBscaled :
      (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
          BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
          (4 * Real.log pR / pR) ≤
        Cdiag * Real.log pR * x ^ ((3 : ℝ) / 2) +
          Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
    have hdiag_eq :
        (BdiagC * pR * x ^ ((3 : ℝ) / 2)) * (4 * Real.log pR / pR) =
          Cdiag * Real.log pR * x ^ ((3 : ℝ) / 2) := by
      dsimp [BdiagC, Cdiag]
      field_simp [hPpos.ne']
    have hoff :
        (BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
            (4 * Real.log pR / pR) ≤
          Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
      have hpbsub : pR ^ (bb - 1) = pR ^ bb / pR := by
        rw [Real.rpow_sub hPpos, Real.rpow_one]
      have hrew :
          (BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
              (4 * Real.log pR / pR) =
            (4 * BoffC * Real.log pR) *
              (x ^ (2 + 3 * η + 6 * α) * pR ^ (bb - 1)) := by
        rw [hpbsub]
        field_simp [hPpos.ne']
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℝ) ≤ 4 * BoffC * Real.log pR)
      calc (4 * BoffC * Real.log pR) *
              (x ^ (2 + 3 * η + 6 * α) * pR ^ (bb - 1))
          ≤ (4 * BoffC * Real.log pR) *
              (C_X ^ (3 * η + 6 * α) * x ^ 2 * pR ^ (-(1 / 128 : ℝ))) := hmul
        _ = Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
            dsimp [Coff]
            ring
    calc (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
            BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
            (4 * Real.log pR / pR)
        = (BdiagC * pR * x ^ ((3 : ℝ) / 2)) * (4 * Real.log pR / pR) +
            (BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
              (4 * Real.log pR / pR) := by ring
      _ ≤ Cdiag * Real.log pR * x ^ ((3 : ℝ) / 2) +
            Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ)) := by
          exact add_le_add hdiag_eq.le hoff
  have hsumB :
      (∑ p ∈ block, (A p) ^ 2) ≤
        2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
          BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) +
          18 * (block.card : ℝ) := by
    calc ∑ p ∈ block, (A p) ^ 2
        ≤ ∑ p ∈ block, (2 * ‖B p‖ ^ 2 + 18) := hsumPoint
      _ = 2 * (∑ p ∈ block, ‖B p‖ ^ 2) + 18 * (block.card : ℝ) := hsumExpand
      _ ≤ 2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
            BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) +
            18 * (block.card : ℝ) := by
          nlinarith [hBbound]
  have hmain :
      (1 / (block.card : ℝ)) * (∑ p ∈ block, (A p) ^ 2) ≤
        2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
          BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
          (4 * Real.log pR / pR) + 18 := by
    calc (1 / (block.card : ℝ)) * (∑ p ∈ block, (A p) ^ 2)
        ≤ (1 / (block.card : ℝ)) *
            (2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
              BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) +
              18 * (block.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumB (by positivity)
      _ = 2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
              BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
              (1 / (block.card : ℝ)) + 18 := by
          rw [mul_add]
          have hc : (1 / (block.card : ℝ)) * (18 * (block.card : ℝ)) = 18 := by
            field_simp [hcardpos.ne']
          rw [hc]
          ring
      _ ≤ 2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
              BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
              (4 * Real.log pR / pR) + 18 := by
          have hpos1 : 0 ≤ 2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
              BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) := by positivity
          have := mul_le_mul_of_nonneg_left hinv hpos1
          linarith
  have hbound2 :
      2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
          BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
          (4 * Real.log pR / pR) + 18 ≤
        C * Real.log pR *
          (x ^ ((3 : ℝ) / 2) + x ^ 2 * pR ^ (-(1 / 128 : ℝ))) := by
    have hscaled2 :
        2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
            BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
            (4 * Real.log pR / pR) ≤
          2 * (Cdiag * Real.log pR * x ^ ((3 : ℝ) / 2) +
            Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ))) := by
      have h2 := mul_le_mul_of_nonneg_left hBscaled (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [h2]
    have hx32 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hx (by norm_num)
    have hgeo : (1 : ℝ) ≤ Real.log pR * x ^ ((3 : ℝ) / 2) := by
      have h := mul_le_mul hlog1 hx32 (by norm_num : (0 : ℝ) ≤ 1) hlogpos.le
      simpa using h
    have h18 : 18 ≤ 18 * (Real.log pR * x ^ ((3 : ℝ) / 2)) := by
      nlinarith [hgeo]
    have hLx32 : 0 ≤ Real.log pR * x ^ ((3 : ℝ) / 2) := by positivity
    have hLx2p : 0 ≤ Real.log pR * (x ^ 2 * pR ^ (-(1 / 128 : ℝ))) := by positivity
    have hCbig : 2 * Cdiag + 18 ≤ C := by
      dsimp [C]
      nlinarith [hCoff.le]
    have h2Coff : 2 * Coff ≤ C := by
      dsimp [C]
      nlinarith [hCdiag.le]
    calc 2 * (BdiagC * pR * x ^ ((3 : ℝ) / 2) +
            BoffC * x ^ (2 + 3 * η + 6 * α) * pR ^ bb) *
            (4 * Real.log pR / pR) + 18
        ≤ 2 * (Cdiag * Real.log pR * x ^ ((3 : ℝ) / 2) +
            Coff * Real.log pR * x ^ 2 * pR ^ (-(1 / 128 : ℝ))) + 18 := by
          linarith [hscaled2]
      _ = (2 * Cdiag) * (Real.log pR * x ^ ((3 : ℝ) / 2)) +
            (2 * Coff) * (Real.log pR * (x ^ 2 * pR ^ (-(1 / 128 : ℝ)))) + 18 := by
          ring
      _ ≤ (2 * Cdiag) * (Real.log pR * x ^ ((3 : ℝ) / 2)) +
            (2 * Coff) * (Real.log pR * (x ^ 2 * pR ^ (-(1 / 128 : ℝ)))) +
            18 * (Real.log pR * x ^ ((3 : ℝ) / 2)) := by
          nlinarith [h18]
      _ = (2 * Cdiag + 18) * (Real.log pR * x ^ ((3 : ℝ) / 2)) +
            (2 * Coff) * (Real.log pR * (x ^ 2 * pR ^ (-(1 / 128 : ℝ)))) := by
          ring
      _ ≤ C * (Real.log pR * x ^ ((3 : ℝ) / 2)) +
            C * (Real.log pR * (x ^ 2 * pR ^ (-(1 / 128 : ℝ)))) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hCbig hLx32)
            (mul_le_mul_of_nonneg_right h2Coff hLx2p)
      _ = C * Real.log pR *
            (x ^ ((3 : ℝ) / 2) + x ^ 2 * pR ^ (-(1 / 128 : ℝ))) := by
          ring
  rw [hsumA]
  simpa [block, pR, x] using le_trans hmain hbound2
