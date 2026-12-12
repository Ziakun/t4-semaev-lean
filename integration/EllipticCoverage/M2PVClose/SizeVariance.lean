-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M2PVClose.HarmonicPV
public import EllipticCoverage.M2PVClose.JacobiPrimitive
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Algebraic reduction of the size-variance second moment

This file formalises the arithmetic core of Proposition `prop:size`.  Given
odd squarefree `e, f` and `h = gcd e f`, `s = e f / h^2`, we prove

`(jacobiSym t e) * (jacobiSym t f) = if Coprime t h then jacobiSym t s else 0`,

Möbius-invert the coprimality indicator, and reindex the resulting multiple
sums.  Combined with `HarmonicPV` this gives the off-diagonal correlation
input to the unconditional integer second-moment bound.  The residual
character `(./s)` is handled by `JacobiPrimitive` and the Polya--Vinogradov
bound.
-/

open Nat ArithmeticFunction MulChar

namespace EllipticCoverage.M2PVClose

/-! ## Jacobi symbols and gcds -/

lemma int_gcd_natCast_natCast (a b : ℕ) : Int.gcd (a:ℤ) (b:ℤ) = Nat.gcd a b := by
  rw [Int.gcd_def a b]; simp [Int.natAbs_natCast]

/-- The square of a Jacobi symbol is the coprimality indicator. -/
lemma jacobiSym_sq {t g : ℕ} (hg : g ≠ 0) :
    (jacobiSym (t:ℤ) g : ℂ)^2 = if Nat.Coprime t g then 1 else 0 := by
  by_cases hc : Nat.Coprime t g
  · rw [ite_eq_left hc]
    have hg1 : Int.gcd (t:ℤ) (g:ℤ) = 1 := by rw [int_gcd_natCast_natCast]; exact hc
    rcases jacobiSym.eq_one_or_neg_one hg1 with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  · rw [ite_eq_right hc]
    have : NeZero g := ⟨hg⟩
    have hg1 : Int.gcd (t:ℤ) (g:ℤ) ≠ 1 := by rw [int_gcd_natCast_natCast]; exact hc
    have hne : jacobiSym (t:ℤ) g = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]; rwa [int_gcd_natCast_natCast]
    rw [hne]; norm_num

/-- Product of two Jacobi symbols sharing the common factor `gcd e f`. -/
lemma jacobiSym_mul_gcd {e f : ℕ} (he : e ≠ 0) (hf : f ≠ 0) (t : ℕ) :
    (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ)
      = if Nat.Coprime t (Nat.gcd e f) then
          (jacobiSym (t:ℤ) (e*f / (Nat.gcd e f)^2) : ℂ)
        else 0 := by
  set g := Nat.gcd e f with hgdef
  set s := e*f / g^2 with hsdef
  have hgdvd_e : g ∣ e := by rw [hgdef]; exact Nat.gcd_dvd_left e f
  have hgdvd_f : g ∣ f := by rw [hgdef]; exact Nat.gcd_dvd_right e f
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd_e (Nat.pos_of_ne_zero he)
  have hg : g ≠ 0 := hgpos.ne'
  have hdvd : g^2 ∣ e*f := by
    obtain ⟨e', he'⟩ := hgdvd_e
    obtain ⟨f', hf'⟩ := hgdvd_f
    exact ⟨e'*f', by rw [he', hf']; ring⟩
  have hgs : g^2 * s = e*f := by rw [hsdef, mul_comm]; exact Nat.div_mul_cancel hdvd
  have hg2ne : g^2 ≠ 0 := pow_ne_zero 2 hg
  have hsne : s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hgs; exact mul_ne_zero he hf hgs.symm
  have hmul_ef : jacobiSym (t:ℤ) (e*f) = jacobiSym (t:ℤ) e * jacobiSym (t:ℤ) f :=
    jacobiSym.mul_right' (t:ℤ) he hf
  have hmul_gs : jacobiSym (t:ℤ) (g^2 * s)
      = jacobiSym (t:ℤ) (g^2) * jacobiSym (t:ℤ) s :=
    jacobiSym.mul_right' (t:ℤ) hg2ne hsne
  have hmul_g2 : jacobiSym (t:ℤ) (g^2) = jacobiSym (t:ℤ) g * jacobiSym (t:ℤ) g := by
    rw [pow_two]; exact jacobiSym.mul_right' (t:ℤ) hg hg
  have hmul_ef_C : (jacobiSym (t:ℤ) (e*f) : ℂ)
      = (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ) := by
    rw [hmul_ef]; push_cast; ring
  have hmul_gs_C : (jacobiSym (t:ℤ) (g^2 * s) : ℂ)
      = (jacobiSym (t:ℤ) (g^2) : ℂ) * (jacobiSym (t:ℤ) s : ℂ) := by
    rw [hmul_gs]; push_cast; ring
  have hmul_g2_C : (jacobiSym (t:ℤ) (g^2) : ℂ)
      = (jacobiSym (t:ℤ) g : ℂ) * (jacobiSym (t:ℤ) g : ℂ) := by
    rw [hmul_g2]; push_cast; ring
  have hmain : (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ)
      = (jacobiSym (t:ℤ) g : ℂ)^2 * (jacobiSym (t:ℤ) s : ℂ) := by
    rw [← hmul_ef_C, ← hgs, hmul_gs_C, hmul_g2_C]; ring
  have hsq := jacobiSym_sq (t:=t) (g:=g) hg
  rw [hmain]
  by_cases hc : Nat.Coprime t g
  · rw [ite_eq_left hc, hsq, ite_eq_left hc]; ring
  · rw [ite_eq_right hc, hsq, ite_eq_right hc]; ring

/-! ## Mobius inversion -/

/-- The sum of the Mobius function over the divisors of `x` is the indicator
of `x = 1`. -/
lemma sum_moebius_divisors (x : ℕ) :
    (∑ i ∈ x.divisors, (ArithmeticFunction.moebius i : ℂ)) = if x = 1 then 1 else 0 := by
  have h0 : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) = 1 := coe_moebius_mul_coe_zeta
  have h := DFunLike.congr_fun h0 x
  rw [coe_mul_zeta_apply] at h
  simpa only [ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.intCoe_apply] using h

/-- `1_{(t,h)=1} = sum_{k | h} mu(k) 1_{k | t}`. -/
lemma sum_moebius_dvd_indicator {h : ℕ} (hh : h ≠ 0) (t : ℕ) :
    (∑ k ∈ h.divisors, (ArithmeticFunction.moebius k : ℂ) * (if k ∣ t then 1 else 0))
      = if Nat.Coprime t h then 1 else 0 := by
  have hstep : (∑ k ∈ h.divisors, (ArithmeticFunction.moebius k : ℂ) * (if k ∣ t then 1 else 0))
      = ∑ k ∈ h.divisors, if k ∣ t then (ArithmeticFunction.moebius k : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∣ t <;> simp [hk]
  rw [hstep, ← Finset.sum_filter]
  have hfilter : h.divisors.filter (fun k => k ∣ t) = (Nat.gcd t h).divisors := by
    rw [← divisors_filter_dvd_of_dvd hh (Nat.gcd_dvd_right t h)]
    apply Finset.filter_congr
    intro k hk
    rw [Nat.dvd_gcd_iff]
    exact ⟨fun hkt => ⟨hkt, (Nat.mem_divisors.mp hk).1⟩, fun h => h.1⟩
  rw [hfilter, sum_moebius_divisors]

/-! ## Reindexing a sum over multiples -/

lemma sum_Icc_dvd_mul {k N : ℕ} (hk : 0 < k) (f : ℕ → ℂ) :
    (∑ t ∈ Finset.Icc 1 N, if k ∣ t then f t else 0)
      = ∑ v ∈ Finset.Icc 1 (N / k), f (k * v) := by
  have key : (∑ v ∈ Finset.Icc 1 (N / k), f (k * v))
      = ∑ t ∈ (Finset.Icc 1 N).filter (fun t => k ∣ t), f t := by
    refine Finset.sum_bij (fun v _ => k * v) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_Icc] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨v, rfl⟩⟩
      · exact Nat.mul_pos hk (by omega)
      · exact le_trans (Nat.mul_le_mul_left k hv.2) (Nat.mul_div_le N k)
    · intro v1 _ v2 _ h; exact Nat.mul_left_cancel hk h
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨ht1, ht2⟩ := ht
      rw [Finset.mem_Icc] at ht1
      refine ⟨t / k, ?_, Nat.mul_div_cancel' ht2⟩
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ht2) hk, Nat.div_le_div_right ht1.2⟩
    · intro v _; rfl
  rw [← Finset.sum_filter]
  exact key.symm

/-! ## The correlation expansion -/

/-- Off-diagonal correlation of two Jacobi symbols, expanded by Mobius
inversion. -/
lemma correlation_expansion {e f N : ℕ} (he : e ≠ 0) (hf : f ≠ 0) :
    (∑ t ∈ Finset.Icc 1 N, (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ))
      = ∑ k ∈ (Nat.gcd e f).divisors,
          (ArithmeticFunction.moebius k : ℂ) *
            (jacobiSym (k:ℤ) (e*f / (Nat.gcd e f)^2) : ℂ) *
            (∑ v ∈ Finset.Icc 1 (N / k),
              (jacobiSym (v:ℤ) (e*f / (Nat.gcd e f)^2) : ℂ)) := by
  set h := Nat.gcd e f with hhdef
  set s := e*f / h^2 with hsdef
  have hh : h ≠ 0 := by
    have : 0 < h := Nat.pos_of_dvd_of_pos (by rw [hhdef]; exact Nat.gcd_dvd_left e f)
      (Nat.pos_of_ne_zero he)
    exact this.ne'
  have hpt : ∀ t : ℕ, (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ)
      = if Nat.Coprime t h then (jacobiSym (t:ℤ) s : ℂ) else 0 := by
    intro t
    rw [jacobiSym_mul_gcd he hf t, ← hhdef, ← hsdef]
  rw [Finset.sum_congr rfl (fun t _ => hpt t)]
  have hpt2 : ∀ t : ℕ, (if Nat.Coprime t h then (jacobiSym (t:ℤ) s : ℂ) else 0)
      = ∑ k ∈ h.divisors,
          (ArithmeticFunction.moebius k : ℂ) *
            (if k ∣ t then (jacobiSym (t:ℤ) s : ℂ) else 0) := by
    intro t
    have hX : (if Nat.Coprime t h then (jacobiSym (t:ℤ) s : ℂ) else 0)
        = (if Nat.Coprime t h then (1:ℂ) else 0) * (jacobiSym (t:ℤ) s : ℂ) := by
      by_cases hc : Nat.Coprime t h <;> simp [hc]
    rw [hX, ← sum_moebius_dvd_indicator hh t, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∣ t <;> simp [hk]
  rw [Finset.sum_congr rfl (fun t _ => hpt2 t)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkdvd : k ∣ h := (Nat.mem_divisors.mp hk).1
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso
      rw [h0] at hkdvd
      exact hh (Nat.eq_zero_of_zero_dvd hkdvd)
    · exact hpos
  rw [← Finset.mul_sum]
  rw [sum_Icc_dvd_mul (k:=k) (N:=N) hkpos (fun x => (jacobiSym (x:ℤ) s : ℂ))]
  have hfac : (∑ v ∈ Finset.Icc 1 (N / k), (jacobiSym (((k*v : ℕ)):ℤ) s : ℂ))
      = (jacobiSym (k:ℤ) s : ℂ) *
          (∑ v ∈ Finset.Icc 1 (N / k), (jacobiSym (v:ℤ) s : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.cast_mul, jacobiSym.mul_left]
    push_cast
    ring
  rw [hfac]
  ring

/-! ## The residual character and the Polya--Vinogradov input -/

lemma jacobiChar_apply_natCast {s : ℕ} [NeZero s] (v : ℕ) :
    jacobiChar s (v : ZMod s) = (jacobiSym (v:ℤ) s : ℂ) := by
  show (jacobiSym (((v : ZMod s).val : ℤ)) s : ℂ) = (jacobiSym (v:ℤ) s : ℂ)
  have hval : ((v : ZMod s).val : ℤ) = (v:ℤ) % (s:ℤ) := by
    rw [ZMod.val_natCast, Int.natCast_emod]
  have h1 : jacobiSym ((v : ZMod s).val : ℤ) s = jacobiSym (v:ℤ) s := by
    apply jacobiSym.mod_left'
    rw [hval]
    exact Int.emod_emod _ _
  rw [h1]

/-- Polya--Vinogradov for the Jacobi symbol along an interval, for odd
squarefree level `s >= 2`. -/
lemma jacobiSym_interval_bound {s H : ℕ} [NeZero s]
    (h2 : 2 ≤ s) (hodd : Odd s) (hsq : Squarefree s) :
    ‖∑ v ∈ Finset.Icc 1 H, (jacobiSym (v:ℤ) s : ℂ)‖
      ≤ 2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ)) := by
  have hPV := polyaVinogradov (jacobiChar s) h2 (jacobiChar_isPrimitive s hodd hsq)
    (jacobiChar_isQuadratic s) H
  have hcongr : (∑ v ∈ Finset.Icc 1 H, jacobiChar s ((v:ℕ) : ZMod s))
      = ∑ v ∈ Finset.Icc 1 H, (jacobiSym (v:ℤ) s : ℂ) := by
    apply Finset.sum_congr rfl
    intro v _
    exact jacobiChar_apply_natCast v
  rwa [hcongr] at hPV

/-! ## Diagonal and off-diagonal bounds -/

/-- Diagonal contribution: the second moment of a single Jacobi symbol over an
interval of length `H` is at most `H`. -/
lemma diagonal_bound {e H : ℕ} (he : e ≠ 0) :
    ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) e : ℂ)^2‖ ≤ (H : ℝ) := by
  calc ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) e : ℂ)^2‖
      ≤ ∑ t ∈ Finset.Icc 1 H, ‖(jacobiSym (t:ℤ) e : ℂ)^2‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 H, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [jacobiSym_sq he]
        by_cases hc : Nat.Coprime t e
        · rw [ite_eq_left hc]; norm_num
        · rw [ite_eq_right hc]; norm_num
    _ = (H : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        simp

/-- Off-diagonal correlation bound: the correlation of two Jacobi symbols of
distinct odd squarefree levels, with residual character of level `s`, is at
most `tau(gcd e f)` times the Polya--Vinogradov size `2 sqrt s (1 + log s)`. -/
lemma correlation_norm_le {e f H : ℕ} (he : e ≠ 0) (hf : f ≠ 0)
    (h2 : 2 ≤ e*f / (Nat.gcd e f)^2)
    (hodd : Odd (e*f / (Nat.gcd e f)^2))
    (hsq : Squarefree (e*f / (Nat.gcd e f)^2)) :
    ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) e : ℂ) * (jacobiSym (t:ℤ) f : ℂ)‖
      ≤ ((Nat.gcd e f).divisors.card : ℝ) *
          (2 * Real.sqrt ((e*f / (Nat.gcd e f)^2 : ℕ) : ℝ) *
            (1 + Real.log ((e*f / (Nat.gcd e f)^2 : ℕ) : ℝ))) := by
  set s := e*f / (Nat.gcd e f)^2 with hsdef
  have : NeZero s := ⟨by omega⟩
  have hcorr := correlation_expansion (e:=e) (f:=f) (N:=H) he hf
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
          (2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ))) := by
        apply Finset.sum_le_sum
        intro k _
        have hS : ‖∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ)‖
            ≤ 2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ)) :=
          jacobiSym_interval_bound h2 hodd hsq
        calc ‖(ArithmeticFunction.moebius k : ℂ) * (jacobiSym (k:ℤ) s : ℂ) *
              (∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ))‖
            = ‖(ArithmeticFunction.moebius k : ℂ)‖ * ‖(jacobiSym (k:ℤ) s : ℂ)‖ *
                ‖∑ v ∈ Finset.Icc 1 (H / k), (jacobiSym (v:ℤ) s : ℂ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ 1 * 1 * (2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ))) := by
              exact mul_le_mul
                (mul_le_mul (hmu k) (hjs k) (norm_nonneg _) (by norm_num))
                hS (norm_nonneg _) (by norm_num)
          _ = 2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ)) := by ring
    _ = ((Nat.gcd e f).divisors.card : ℝ) *
          (2 * Real.sqrt (s:ℝ) * (1 + Real.log (s:ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end EllipticCoverage.M2PVClose
