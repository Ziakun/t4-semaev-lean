-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M2PolyaVinogradov.PolyaVinogradov
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# The full Polya--Vinogradov bound

This file closes the harmonic-sum gap left in
`EllipticCoverage.M2PolyaVinogradov.PolyaVinogradov`.  It proves

`||sum_{v=1}^H chi(v)|| <= 2 * sqrt N * (1 + log N)`

for every primitive quadratic `DirichletCharacter ℂ N` with `N >= 2`, and
isolates the estimate `sum_{a=1}^{N-1} 1 / |sin(pi a / N)| <= 2 N (1 + log N)`.
-/

open Finset ZMod DirichletCharacter Real

namespace EllipticCoverage.M2PVClose

variable {N : ℕ} [NeZero N]

/-! ## Reindexing helpers (generalised to arbitrary additive monoids) -/

lemma sum_zmod_eq_sum_range_gen {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ a : ZMod N, f a = ∑ m ∈ range N, f (m : ZMod N) := by
  symm
  refine Finset.sum_bij (fun m _ => (m : ZMod N)) ?_ ?_ ?_ ?_
  · intro m _; simp
  · intro m hm m' hm' h
    have hmN : m < N := Finset.mem_range.mp hm
    have hm'N : m' < N := Finset.mem_range.mp hm'
    exact (ZMod.natCast_eq_natCast_iff m m' N).mp h |>.eq_of_lt_of_lt hmN hm'N
  · intro a _
    refine ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ?_⟩
    exact ZMod.natCast_zmod_val a
  · intro m _; rfl

lemma sum_Icc_one_eq_sum_range_gen {M : Type*} [AddCommMonoid M] (f : ℕ → M) (H : ℕ) :
    ∑ v ∈ Icc 1 H, f v = ∑ i ∈ range H, f (i + 1) := by
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; have hiH : i < H := Finset.mem_range.mp hi; simp only [mem_Icc]; omega
  · intro i _ j _ h; omega
  · intro v hv
    have h1 : 1 ≤ v := (mem_Icc.mp hv).1
    have h2 : v ≤ H := (mem_Icc.mp hv).2
    exact ⟨v - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; rfl

/-! ## The elementary sine lower bound and the harmonic estimate -/

lemma sin_pi_mul_div_ge_min (N a : ℕ) (hN : 0 < N) (haN : a < N) :
    2 * min (a:ℝ) ((N:ℝ)-(a:ℝ)) / (N:ℝ) ≤ Real.sin (π * a / N) := by
  have hNR : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have haR : (a:ℝ) < (N:ℝ) := Nat.cast_lt.mpr haN
  by_cases hle : (a:ℝ) ≤ (N:ℝ) - (a:ℝ)
  · rw [min_eq_left hle]
    have hx0 : 0 ≤ π * (a:ℝ) / (N:ℝ) := by positivity
    have hx1 : π * (a:ℝ) / (N:ℝ) ≤ π/2 := by
      rw [div_le_iff₀ hNR]; nlinarith [pi_pos]
    have hmul := Real.mul_le_sin hx0 hx1
    calc 2 * (a:ℝ) / (N:ℝ) = (2/π) * (π * (a:ℝ) / (N:ℝ)) := by field_simp
      _ ≤ Real.sin (π * (a:ℝ) / (N:ℝ)) := hmul
  · rw [not_le] at hle
    have hb : (N:ℝ) - (a:ℝ) < (a:ℝ) := hle
    have hsin : Real.sin (π * (a:ℝ) / (N:ℝ)) = Real.sin (π * ((N:ℝ)-(a:ℝ)) / (N:ℝ)) := by
      have heq : π * (a:ℝ) / (N:ℝ) = π - π * ((N:ℝ)-(a:ℝ)) / (N:ℝ) := by field_simp; ring
      rw [heq, Real.sin_pi_sub]
    rw [hsin, min_eq_right (le_of_lt hb)]
    have hx0 : 0 ≤ π * ((N:ℝ)-(a:ℝ)) / (N:ℝ) := by positivity
    have hx1 : π * ((N:ℝ)-(a:ℝ)) / (N:ℝ) ≤ π/2 := by
      rw [div_le_iff₀ hNR]; nlinarith [pi_pos]
    have hmul := Real.mul_le_sin hx0 hx1
    calc 2 * ((N:ℝ)-(a:ℝ)) / (N:ℝ) = (2/π) * (π * ((N:ℝ)-(a:ℝ)) / (N:ℝ)) := by field_simp
      _ ≤ Real.sin (π * ((N:ℝ)-(a:ℝ)) / (N:ℝ)) := hmul

lemma inv_abs_sin_pi_le (N a : ℕ) (hN : 2 ≤ N) (ha1 : 1 ≤ a) (haN : a ≤ N - 1) :
    1 / |Real.sin (π * a / N)| ≤ (N:ℝ)/(a:ℝ) + (N:ℝ)/((N-a:ℕ):ℝ) := by
  have hNpos : 0 < N := by omega
  have ha_lt : a < N := by omega
  have hNm1 : ((N-1:ℕ):ℝ) = (N:ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
  have haNR' : (a:ℝ) ≤ ((N-1:ℕ):ℝ) := Nat.cast_le.mpr haN
  have haNR : (a:ℝ) ≤ (N:ℝ) - 1 := by rw [hNm1] at haNR'; exact haNR'
  have haRpos : (0:ℝ) < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  have hminpos : 0 < min (a:ℝ) ((N:ℝ)-(a:ℝ)) := by
    apply lt_min
    · exact haRpos
    · linarith
  have hbound := sin_pi_mul_div_ge_min N a hNpos ha_lt
  have hlbpos : 0 < 2 * min (a:ℝ) ((N:ℝ)-(a:ℝ)) / (N:ℝ) :=
    div_pos (mul_pos (by norm_num) hminpos) (Nat.cast_pos.mpr hNpos)
  have hsinpos : 0 < Real.sin (π * a / N) := lt_of_lt_of_le hlbpos hbound
  rw [abs_of_pos hsinpos]
  have hkey : 1 / Real.sin (π * a / N) ≤ (N:ℝ)/(2 * min (a:ℝ) ((N:ℝ)-(a:ℝ))) := by
    have h1 := one_div_le_one_div_of_le hlbpos hbound
    rwa [one_div_div] at h1
  have hNaR : ((N-a:ℕ):ℝ) = (N:ℝ) - (a:ℝ) := Nat.cast_sub (le_of_lt ha_lt)
  by_cases hle : (a:ℝ) ≤ (N:ℝ) - (a:ℝ)
  · rw [min_eq_left hle] at hkey
    have hna : (0:ℝ) < (N:ℝ)-(a:ℝ) := by linarith
    have hcast : (N:ℝ) / (2*(a:ℝ)) ≤ (N:ℝ)/(a:ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity); nlinarith
    calc 1 / Real.sin (π * a / N) ≤ (N:ℝ)/(2 * (a:ℝ)) := hkey
      _ ≤ (N:ℝ)/(a:ℝ) + (N:ℝ)/((N-a:ℕ):ℝ) := by
          have hnn : 0 ≤ (N:ℝ)/((N-a:ℕ):ℝ) := by
            rw [hNaR]; exact div_nonneg (Nat.cast_nonneg N) (le_of_lt hna)
          exact hcast.trans (le_add_of_nonneg_right hnn)
  · rw [not_le] at hle
    rw [min_eq_right (le_of_lt hle)] at hkey
    have hna : (0:ℝ) < (N:ℝ)-(a:ℝ) := by linarith
    have hcastA : (N:ℝ) / (2*((N:ℝ)-(a:ℝ))) ≤ (N:ℝ)/((N:ℝ)-(a:ℝ)) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by linarith); nlinarith
    have hcast : (N:ℝ)/(2*((N-a:ℕ):ℝ)) ≤ (N:ℝ)/((N-a:ℕ):ℝ) := by
      rw [hNaR]; exact hcastA
    calc 1 / Real.sin (π * a / N) ≤ (N:ℝ)/(2 * ((N:ℝ)-(a:ℝ))) := hkey
      _ = (N:ℝ)/(2 * ((N-a:ℕ):ℝ)) := by rw [hNaR]
      _ ≤ (N:ℝ)/(a:ℝ) + (N:ℝ)/((N-a:ℕ):ℝ) := by
          have hnn : 0 ≤ (N:ℝ)/(a:ℝ) := div_nonneg (Nat.cast_nonneg N) (le_of_lt haRpos)
          exact hcast.trans (le_add_of_nonneg_left hnn)

lemma sum_inv_le_harmonic (n : ℕ) :
    (∑ a ∈ Icc 1 n, ((a:ℝ))⁻¹) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp

lemma sum_inv_abs_sin_pi_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ a ∈ Icc 1 (N-1), 1/|Real.sin (π * a / N)| ≤ 2*(N:ℝ)*(1 + Real.log (N:ℝ)) := by
  have hterm : ∀ a ∈ Icc 1 (N-1), 1/|Real.sin (π * a / N)|
      ≤ (N:ℝ)/(a:ℝ) + (N:ℝ)/((N-a:ℕ):ℝ) := by
    intro a ha
    exact inv_abs_sin_pi_le N a hN (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  have hreindex : ∑ a ∈ Icc 1 (N-1), (((N-a:ℕ):ℝ))⁻¹
      = ∑ b ∈ Icc 1 (N-1), ((b:ℝ))⁻¹ := by
    refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
    · intro b hb
      simp only [mem_Icc] at hb
      exact ⟨N - b, by simp only [mem_Icc]; omega, by omega⟩
    · intro a ha; rfl
  have h1 : ∑ a ∈ Icc 1 (N-1), ((a:ℝ))⁻¹ = (harmonic (N-1) : ℝ) := sum_inv_le_harmonic _
  have h2 : ∑ a ∈ Icc 1 (N-1), (((N-a:ℕ):ℝ))⁻¹ = (harmonic (N-1) : ℝ) := by
    rw [hreindex, h1]
  calc ∑ a ∈ Icc 1 (N-1), 1/|Real.sin (π * a / N)|
      ≤ ∑ a ∈ Icc 1 (N-1), ((N:ℝ)/(a:ℝ) + (N:ℝ)/((N-a:ℕ):ℝ)) := sum_le_sum hterm
    _ = (N:ℝ) * (∑ a ∈ Icc 1 (N-1), ((a:ℝ))⁻¹)
          + (N:ℝ) * (∑ a ∈ Icc 1 (N-1), (((N-a:ℕ):ℝ))⁻¹) := by
        simp only [div_eq_mul_inv]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 2 * (N:ℝ) * (harmonic (N-1) : ℝ) := by rw [h1, h2]; ring
    _ ≤ 2 * (N:ℝ) * (1 + Real.log ((N-1:ℕ):ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact harmonic_le_one_add_log (N-1)
    _ ≤ 2 * (N:ℝ) * (1 + Real.log (N:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlog : Real.log ((N-1:ℕ):ℝ) ≤ Real.log (N:ℝ) := by
          apply Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N-1))
          exact Nat.cast_le.mpr (by omega : N-1 ≤ N)
        linarith

/-! ## Geometric-progression bound over an interval -/

lemma norm_sum_pow_Icc_le (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (H : ℕ) :
    ‖∑ v ∈ Icc 1 H, z ^ v‖ ≤ 2 / ‖1 - z‖ := by
  have hsplit : ∑ v ∈ Icc 1 H, z ^ v = z * ∑ i ∈ range H, z ^ i := by
    rw [sum_Icc_one_eq_sum_range_gen (fun v => z ^ v) H, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ, mul_comm]
  rw [hsplit, norm_mul]
  have hrange : ‖∑ i ∈ range H, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
    rw [geom_sum_eq hz1 H, norm_div]
    have hnorm : ‖z ^ H - 1‖ ≤ 2 := by
      calc ‖z ^ H - 1‖ ≤ ‖z ^ H‖ + ‖1‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hz]; simp
        _ = 2 := by norm_num
    have hpos : 0 < ‖z - 1‖ := by
      rw [norm_pos_iff]; exact sub_ne_zero.mpr hz1
    exact div_le_div_of_nonneg_right hnorm (le_of_lt hpos)
  calc ‖z‖ * ‖∑ i ∈ range H, z ^ i‖ ≤ 1 * (2 / ‖z - 1‖) := by
        apply mul_le_mul (le_of_eq hz) hrange (norm_nonneg _) (by norm_num)
    _ = 2 / ‖1 - z‖ := by
        rw [one_mul, norm_sub_rev]

/-! ## The standard additive character and its distance to `1` -/

lemma stdAddChar_norm_eq_one (a : ZMod N) : ‖stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma stdAddChar_ne_one_of_ne_zero {a : ZMod N} (ha : a ≠ 0) : stdAddChar a ≠ 1 := by
  intro h
  have h0 : stdAddChar a = stdAddChar (0 : ZMod N) := by rw [h, AddChar.map_zero_eq_one]
  exact ha (ZMod.injective_stdAddChar h0)

lemma stdAddChar_pow_natCast (a : ZMod N) (v : ℕ) :
    stdAddChar (-(a * (v : ZMod N))) = (stdAddChar (-a)) ^ v := by
  rw [show -(a * (v : ZMod N)) = v • (-a) by rw [nsmul_eq_mul]; ring]
  rw [AddChar.map_nsmul_eq_pow]

lemma stdAddChar_natCast_eq_exp {N : ℕ} [NeZero N] (m : ℕ) :
    stdAddChar (m : ZMod N) = Complex.exp (Complex.I * ((2 * π * m / N : ℝ))) := by
  rw [show ((m:ZMod N)) = ((m:ℤ):ZMod N) by push_cast; ring, ZMod.stdAddChar_coe]
  push_cast; congr 1; ring

lemma norm_one_sub_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖1 - stdAddChar (-a)‖ = 2 * |Real.sin (π * a.val / N)| := by
  have hcoe : stdAddChar a = stdAddChar ((a.val : ℕ) : ZMod N) := by rw [ZMod.natCast_zmod_val]
  have hneg : stdAddChar (-a) = (stdAddChar a)⁻¹ := AddChar.map_neg_eq_inv _ _
  rw [hneg, hcoe, stdAddChar_natCast_eq_exp]
  set θ : ℝ := 2 * π * (a.val:ℝ) / N with hθdef
  have hrewrite : (1:ℂ) - (Complex.exp (Complex.I * (θ:ℂ)))⁻¹
      = Complex.exp (-(Complex.I * (θ:ℂ))) * (Complex.exp (Complex.I * (θ:ℂ)) - 1) := by
    rw [Complex.exp_neg]; field_simp
  rw [hrewrite, norm_mul]
  rw [show Complex.exp (-(Complex.I * (θ:ℂ))) = (Complex.exp (Complex.I * (θ:ℂ)))⁻¹ by rw [Complex.exp_neg]]
  rw [norm_inv, Complex.norm_exp_I_mul_ofReal, inv_one, one_mul]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have hhalf : (θ) / 2 = π * (a.val:ℝ) / N := by rw [hθdef]; ring
  rw [hhalf, norm_mul]; norm_num

/-! ## Reducing the `ZMod` harmonic sum to an interval sum -/

lemma sum_inv_sin_zmod_reduce {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hmain : ∑ v ∈ Icc 1 (N-1), 1/|Real.sin (π * v / N)| ≤ 2*(N:ℝ)*(1 + Real.log N)) :
    ∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖)
      ≤ 2*(N:ℝ)*(1 + Real.log N) := by
  have hNpos : 0 < N := by omega
  have hconv : ∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖)
      = ∑ m ∈ range N, (if (m:ZMod N) = 0 then 0 else 2/‖1 - stdAddChar (-(m:ZMod N))‖) :=
    sum_zmod_eq_sum_range_gen (N := N)
      (fun a : ZMod N => if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖)
  rw [hconv]
  have hsplit := Finset.sum_range_succ'
    (fun m => (if (m:ZMod N) = 0 then 0 else 2/‖1 - stdAddChar (-(m:ZMod N))‖)) (N-1)
  rw [show N - 1 + 1 = N from by omega] at hsplit
  rw [hsplit]
  have hzero : (if ((0:ℕ):ZMod N) = 0 then 0
      else 2/‖1 - stdAddChar (-((0:ℕ):ZMod N))‖) = (0:ℝ) := by simp
  rw [hzero, add_zero]
  rw [← sum_Icc_one_eq_sum_range_gen
    (fun v => if ((v:ℕ):ZMod N) = 0 then 0 else 2/‖1 - stdAddChar (-((v:ℕ):ZMod N))‖) (N-1)]
  rw [show (∑ v ∈ Icc 1 (N-1),
        (if ((v:ℕ):ZMod N) = 0 then 0 else 2/‖1 - stdAddChar (-((v:ℕ):ZMod N))‖))
      = ∑ v ∈ Icc 1 (N-1), 1/|Real.sin (π * v / N)| from ?_]
  · exact hmain
  · apply Finset.sum_congr rfl
    intro v hv
    have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
    have hvN : v ≤ N-1 := (mem_Icc.mp hv).2
    have hvlt : v < N := by omega
    have hval : ((v:ℕ):ZMod N).val = v := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hvlt]
    have hvne : ((v:ℕ):ZMod N) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [hval, ZMod.val_zero] at this
      omega
    rw [ite_eq_right hvne, norm_one_sub_stdAddChar]
    rw [hval]
    have hs : Real.sin (π * v / N) ≠ 0 := by
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ (by exact_mod_cast hNpos : (0:ℝ)<(N:ℝ))]
        nlinarith [pi_pos, (Nat.cast_lt.mpr hvlt : (v:ℝ)<(N:ℝ))]
    field_simp [abs_ne_zero.mpr hs]

lemma sum_inv_sin_zmod_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖))
      ≤ 2*(N:ℝ)*(1 + Real.log N) :=
  sum_inv_sin_zmod_reduce hN (sum_inv_abs_sin_pi_le N hN)

/-! ## The Polya--Vinogradov inequality -/

lemma chi_zero_eq_zero {N : ℕ} (hN : 2 ≤ N) {χ : DirichletCharacter ℂ N} :
    χ (0 : ZMod N) = 0 := by
  apply MulChar.map_nonunit χ
  rw [isUnit_zero_iff]
  intro h01
  have hv := congrArg (fun x : ZMod N => x.val) h01
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod] at hv
  have hmod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- Polya--Vinogradov with explicit constant `2`. -/
theorem polyaVinogradov (χ : DirichletCharacter ℂ N) (hN : 2 ≤ N)
    (hχ : IsPrimitive χ) (hχ2 : χ.IsQuadratic) (H : ℕ) :
    ‖∑ v ∈ Icc 1 H, χ ((v:ℕ) : ZMod N)‖
      ≤ 2 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ)) := by
  have hχ0 : χ (0 : ZMod N) = 0 := chi_zero_eq_zero hN
  set τ : ℂ := gaussSum χ stdAddChar with hτdef
  have hsum : ∑ v ∈ Icc 1 H, χ ((v:ℕ) : ZMod N)
      = (τ / (N:ℂ)) * ∑ a : ZMod N, χ a *
          ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N))) := by
    calc ∑ v ∈ Icc 1 H, χ ((v:ℕ) : ZMod N)
        = ∑ v ∈ Icc 1 H, (τ / (N:ℂ)) *
            ∑ a : ZMod N, χ a * stdAddChar (-(a * ((v:ℕ):ZMod N))) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hτdef]
          exact EllipticCoverage.M2PolyaVinogradov.char_eq_gaussSum_mul_sum hχ hχ2
            ((v:ℕ) : ZMod N)
      _ = (τ / (N:ℂ)) * ∑ v ∈ Icc 1 H,
            ∑ a : ZMod N, χ a * stdAddChar (-(a * ((v:ℕ):ZMod N))) := by
          rw [Finset.mul_sum]
      _ = (τ / (N:ℂ)) * ∑ a : ZMod N,
            ∑ v ∈ Icc 1 H, χ a * stdAddChar (-(a * ((v:ℕ):ZMod N))) := by
          congr 1
          rw [Finset.sum_comm]
      _ = (τ / (N:ℂ)) * ∑ a : ZMod N, χ a *
            ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ):ZMod N))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
  have hinner : ‖∑ a : ZMod N, χ a *
        ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖
      ≤ ∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖) := by
    calc ‖∑ a : ZMod N, χ a *
          ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖
        ≤ ∑ a : ZMod N, ‖χ a *
            ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖) := by
          apply Finset.sum_le_sum
          intro a ha
          by_cases ha0 : a = 0
          · subst ha0
            rw [hχ0]
            simp
          · rw [ite_eq_right ha0]
            have hS : ‖∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖
                ≤ 2/‖1 - stdAddChar (-a)‖ := by
              have h := norm_sum_pow_Icc_le (stdAddChar (-a))
                (stdAddChar_norm_eq_one (-a))
                (stdAddChar_ne_one_of_ne_zero (by simpa using ha0)) H
              simpa only [stdAddChar_pow_natCast] using h
            calc ‖χ a * ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖
                = ‖χ a‖ *
                    ‖∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖ := norm_mul _ _
              _ ≤ 1 * (2/‖1 - stdAddChar (-a)‖) :=
                  mul_le_mul (EllipticCoverage.M2PolyaVinogradov.norm_apply_le_one χ a)
                    hS (norm_nonneg _) (by norm_num)
              _ = 2/‖1 - stdAddChar (-a)‖ := by rw [one_mul]
  have hcoef : ‖τ / (N:ℂ)‖ = Real.sqrt (N:ℝ) / (N:ℝ) := by
    have hτn : ‖τ‖ = Real.sqrt (N:ℝ) := by
      rw [hτdef]
      have hsq := EllipticCoverage.M2PolyaVinogradov.dirichletGaussSum_norm_sq hχ hχ2
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_div, Complex.norm_natCast, hτn]
  have hzsum : (∑ a : ZMod N, (if a = 0 then 0 else 2/‖1 - stdAddChar (-a)‖))
      ≤ 2*(N:ℝ)*(1 + Real.log (N:ℝ)) := sum_inv_sin_zmod_le hN
  calc ‖∑ v ∈ Icc 1 H, χ ((v:ℕ) : ZMod N)‖
      = ‖(τ / (N:ℂ)) * ∑ a : ZMod N, χ a *
          ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖ := by rw [hsum]
    _ = ‖τ / (N:ℂ)‖ * ‖∑ a : ZMod N, χ a *
          ∑ v ∈ Icc 1 H, stdAddChar (-(a * ((v:ℕ) : ZMod N)))‖ := norm_mul _ _
    _ ≤ (Real.sqrt (N:ℝ) / (N:ℝ)) * (2*(N:ℝ)*(1 + Real.log (N:ℝ))) := by
        apply mul_le_mul hcoef.le (le_trans hinner hzsum) (norm_nonneg _)
        positivity
    _ = 2 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ)) := by
        field_simp

end EllipticCoverage.M2PVClose
