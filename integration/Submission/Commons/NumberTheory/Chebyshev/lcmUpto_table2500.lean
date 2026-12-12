module

public import Mathlib.Algebra.Order.Ring.Star
public import Submission.Commons.NumberTheory.Chebyshev.lcmUpto_dvd_of_le

@[expose] public section

set_option maxRecDepth 10000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace Commons.NumberTheory.Chebyshev

/-- `lcm(1, …, n)` by plain structural recursion (cheap to evaluate). -/
private def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmRec n)

private theorem lcmUpto_eq_lcmRec (n : ℕ) : Nat.lcmUpto n = lcmRec n := by
  induction n with
  | zero => simp [Nat.lcmUpto, lcmRec]
  | succ n ih =>
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [lcmRec, ← ih, Nat.lcmUpto, Nat.lcmUpto, hI, Finset.lcm_insert]
    rfl

theorem lcmUpto_table2500_anchor_0 : Nat.lcmUpto 2500 ≤ 3 ^ 2275 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_1 : Nat.lcmUpto 2274 ≤ 3 ^ 2068 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_2 : Nat.lcmUpto 2067 ≤ 3 ^ 1872 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_3 : Nat.lcmUpto 1871 ≤ 3 ^ 1699 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_4 : Nat.lcmUpto 1698 ≤ 3 ^ 1552 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_5 : Nat.lcmUpto 1551 ≤ 3 ^ 1408 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_6 : Nat.lcmUpto 1407 ≤ 3 ^ 1262 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_7 : Nat.lcmUpto 1261 ≤ 3 ^ 1145 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_8 : Nat.lcmUpto 1144 ≤ 3 ^ 1042 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_9 : Nat.lcmUpto 1041 ≤ 3 ^ 953 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_10 : Nat.lcmUpto 952 ≤ 3 ^ 861 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_11 : Nat.lcmUpto 860 ≤ 3 ^ 786 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_12 : Nat.lcmUpto 785 ≤ 3 ^ 710 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_13 : Nat.lcmUpto 709 ≤ 3 ^ 649 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_14 : Nat.lcmUpto 648 ≤ 3 ^ 595 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_15 : Nat.lcmUpto 594 ≤ 3 ^ 535 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_16 : Nat.lcmUpto 534 ≤ 3 ^ 483 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_17 : Nat.lcmUpto 482 ≤ 3 ^ 440 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_18 : Nat.lcmUpto 439 ≤ 3 ^ 401 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_19 : Nat.lcmUpto 400 ≤ 3 ^ 363 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_20 : Nat.lcmUpto 362 ≤ 3 ^ 330 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_21 : Nat.lcmUpto 329 ≤ 3 ^ 294 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_22 : Nat.lcmUpto 293 ≤ 3 ^ 273 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_23 : Nat.lcmUpto 272 ≤ 3 ^ 250 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_24 : Nat.lcmUpto 249 ≤ 3 ^ 224 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_25 : Nat.lcmUpto 223 ≤ 3 ^ 198 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_26 : Nat.lcmUpto 197 ≤ 3 ^ 183 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_27 : Nat.lcmUpto 182 ≤ 3 ^ 169 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_28 : Nat.lcmUpto 168 ≤ 3 ^ 152 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_29 : Nat.lcmUpto 151 ≤ 3 ^ 139 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_30 : Nat.lcmUpto 138 ≤ 3 ^ 125 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_31 : Nat.lcmUpto 124 ≤ 3 ^ 110 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_32 : Nat.lcmUpto 109 ≤ 3 ^ 103 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_33 : Nat.lcmUpto 102 ≤ 3 ^ 90 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_34 : Nat.lcmUpto 89 ≤ 3 ^ 82 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_35 : Nat.lcmUpto 81 ≤ 3 ^ 74 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_36 : Nat.lcmUpto 73 ≤ 3 ^ 69 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_37 : Nat.lcmUpto 68 ≤ 3 ^ 61 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_38 : Nat.lcmUpto 60 ≤ 3 ^ 53 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_39 : Nat.lcmUpto 52 ≤ 3 ^ 46 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_40 : Nat.lcmUpto 45 ≤ 3 ^ 40 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_41 : Nat.lcmUpto 39 ≤ 3 ^ 33 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_42 : Nat.lcmUpto 32 ≤ 3 ^ 30 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_43 : Nat.lcmUpto 29 ≤ 3 ^ 26 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_44 : Nat.lcmUpto 25 ≤ 3 ^ 22 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_45 : Nat.lcmUpto 21 ≤ 3 ^ 18 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_46 : Nat.lcmUpto 17 ≤ 3 ^ 15 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_47 : Nat.lcmUpto 14 ≤ 3 ^ 12 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_48 : Nat.lcmUpto 11 ≤ 3 ^ 10 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_49 : Nat.lcmUpto 9 ≤ 3 ^ 8 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_50 : Nat.lcmUpto 7 ≤ 3 ^ 6 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_51 : Nat.lcmUpto 5 ≤ 3 ^ 4 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_52 : Nat.lcmUpto 3 ≤ 3 ^ 2 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_anchor_53 : Nat.lcmUpto 1 ≤ 3 ^ 0 := by
  rw [lcmUpto_eq_lcmRec]; decide

theorem lcmUpto_table2500_block_0 : ∀ n : ℕ, 2275 ≤ n → n ≤ 2500 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 2500) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_0))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_1 : ∀ n : ℕ, 2068 ≤ n → n ≤ 2274 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 2274) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_1))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_2 : ∀ n : ℕ, 1872 ≤ n → n ≤ 2067 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 2067) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_2))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_3 : ∀ n : ℕ, 1699 ≤ n → n ≤ 1871 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1871) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_3))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_4 : ∀ n : ℕ, 1552 ≤ n → n ≤ 1698 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1698) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_4))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_5 : ∀ n : ℕ, 1408 ≤ n → n ≤ 1551 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1551) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_5))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_6 : ∀ n : ℕ, 1262 ≤ n → n ≤ 1407 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1407) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_6))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_7 : ∀ n : ℕ, 1145 ≤ n → n ≤ 1261 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1261) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_7))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_8 : ∀ n : ℕ, 1042 ≤ n → n ≤ 1144 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1144) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_8))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_9 : ∀ n : ℕ, 953 ≤ n → n ≤ 1041 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1041) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_9))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_10 : ∀ n : ℕ, 861 ≤ n → n ≤ 952 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 952) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_10))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_11 : ∀ n : ℕ, 786 ≤ n → n ≤ 860 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 860) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_11))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_12 : ∀ n : ℕ, 710 ≤ n → n ≤ 785 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 785) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_12))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_13 : ∀ n : ℕ, 649 ≤ n → n ≤ 709 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 709) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_13))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_14 : ∀ n : ℕ, 595 ≤ n → n ≤ 648 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 648) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_14))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_15 : ∀ n : ℕ, 535 ≤ n → n ≤ 594 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 594) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_15))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_16 : ∀ n : ℕ, 483 ≤ n → n ≤ 534 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 534) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_16))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_17 : ∀ n : ℕ, 440 ≤ n → n ≤ 482 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 482) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_17))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_18 : ∀ n : ℕ, 401 ≤ n → n ≤ 439 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 439) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_18))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_19 : ∀ n : ℕ, 363 ≤ n → n ≤ 400 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 400) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_19))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_20 : ∀ n : ℕ, 330 ≤ n → n ≤ 362 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 362) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_20))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_21 : ∀ n : ℕ, 294 ≤ n → n ≤ 329 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 329) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_21))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_22 : ∀ n : ℕ, 273 ≤ n → n ≤ 293 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 293) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_22))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_23 : ∀ n : ℕ, 250 ≤ n → n ≤ 272 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 272) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_23))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_24 : ∀ n : ℕ, 224 ≤ n → n ≤ 249 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 249) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_24))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_25 : ∀ n : ℕ, 198 ≤ n → n ≤ 223 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 223) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_25))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_26 : ∀ n : ℕ, 183 ≤ n → n ≤ 197 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 197) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_26))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_27 : ∀ n : ℕ, 169 ≤ n → n ≤ 182 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 182) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_27))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_28 : ∀ n : ℕ, 152 ≤ n → n ≤ 168 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 168) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_28))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_29 : ∀ n : ℕ, 139 ≤ n → n ≤ 151 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 151) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_29))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_30 : ∀ n : ℕ, 125 ≤ n → n ≤ 138 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 138) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_30))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_31 : ∀ n : ℕ, 110 ≤ n → n ≤ 124 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 124) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_31))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_32 : ∀ n : ℕ, 103 ≤ n → n ≤ 109 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 109) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_32))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_33 : ∀ n : ℕ, 90 ≤ n → n ≤ 102 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 102) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_33))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_34 : ∀ n : ℕ, 82 ≤ n → n ≤ 89 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 89) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_34))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_35 : ∀ n : ℕ, 74 ≤ n → n ≤ 81 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 81) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_35))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_36 : ∀ n : ℕ, 69 ≤ n → n ≤ 73 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 73) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_36))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_37 : ∀ n : ℕ, 61 ≤ n → n ≤ 68 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 68) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_37))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_38 : ∀ n : ℕ, 53 ≤ n → n ≤ 60 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 60) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_38))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_39 : ∀ n : ℕ, 46 ≤ n → n ≤ 52 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 52) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_39))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_40 : ∀ n : ℕ, 40 ≤ n → n ≤ 45 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 45) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_40))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_41 : ∀ n : ℕ, 33 ≤ n → n ≤ 39 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 39) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_41))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_42 : ∀ n : ℕ, 30 ≤ n → n ≤ 32 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 32) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_42))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_43 : ∀ n : ℕ, 26 ≤ n → n ≤ 29 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 29) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_43))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_44 : ∀ n : ℕ, 22 ≤ n → n ≤ 25 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 25) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_44))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_45 : ∀ n : ℕ, 18 ≤ n → n ≤ 21 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 21) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_45))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_46 : ∀ n : ℕ, 15 ≤ n → n ≤ 17 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 17) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_46))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_47 : ∀ n : ℕ, 12 ≤ n → n ≤ 14 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 14) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_47))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_48 : ∀ n : ℕ, 10 ≤ n → n ≤ 11 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 11) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_48))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_49 : ∀ n : ℕ, 8 ≤ n → n ≤ 9 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 9) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_49))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_50 : ∀ n : ℕ, 6 ≤ n → n ≤ 7 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 7) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_50))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_51 : ∀ n : ℕ, 4 ≤ n → n ≤ 5 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 5) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_51))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_52 : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 3) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_52))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500_block_53 : ∀ n : ℕ, 0 ≤ n → n ≤ 1 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n han hnb
  exact le_trans (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos 1) (lcmUpto_dvd_of_le hnb)) (lcmUpto_table2500_anchor_53))
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) han)

theorem lcmUpto_table2500 : ∀ n : ℕ, n ≤ 2500 → Nat.lcmUpto n ≤ 3 ^ n := by
  intro n hn
  by_cases h0 : 2275 ≤ n
  · exact lcmUpto_table2500_block_0 n h0 (by omega)
  by_cases h1 : 2068 ≤ n
  · exact lcmUpto_table2500_block_1 n h1 (by omega)
  by_cases h2 : 1872 ≤ n
  · exact lcmUpto_table2500_block_2 n h2 (by omega)
  by_cases h3 : 1699 ≤ n
  · exact lcmUpto_table2500_block_3 n h3 (by omega)
  by_cases h4 : 1552 ≤ n
  · exact lcmUpto_table2500_block_4 n h4 (by omega)
  by_cases h5 : 1408 ≤ n
  · exact lcmUpto_table2500_block_5 n h5 (by omega)
  by_cases h6 : 1262 ≤ n
  · exact lcmUpto_table2500_block_6 n h6 (by omega)
  by_cases h7 : 1145 ≤ n
  · exact lcmUpto_table2500_block_7 n h7 (by omega)
  by_cases h8 : 1042 ≤ n
  · exact lcmUpto_table2500_block_8 n h8 (by omega)
  by_cases h9 : 953 ≤ n
  · exact lcmUpto_table2500_block_9 n h9 (by omega)
  by_cases h10 : 861 ≤ n
  · exact lcmUpto_table2500_block_10 n h10 (by omega)
  by_cases h11 : 786 ≤ n
  · exact lcmUpto_table2500_block_11 n h11 (by omega)
  by_cases h12 : 710 ≤ n
  · exact lcmUpto_table2500_block_12 n h12 (by omega)
  by_cases h13 : 649 ≤ n
  · exact lcmUpto_table2500_block_13 n h13 (by omega)
  by_cases h14 : 595 ≤ n
  · exact lcmUpto_table2500_block_14 n h14 (by omega)
  by_cases h15 : 535 ≤ n
  · exact lcmUpto_table2500_block_15 n h15 (by omega)
  by_cases h16 : 483 ≤ n
  · exact lcmUpto_table2500_block_16 n h16 (by omega)
  by_cases h17 : 440 ≤ n
  · exact lcmUpto_table2500_block_17 n h17 (by omega)
  by_cases h18 : 401 ≤ n
  · exact lcmUpto_table2500_block_18 n h18 (by omega)
  by_cases h19 : 363 ≤ n
  · exact lcmUpto_table2500_block_19 n h19 (by omega)
  by_cases h20 : 330 ≤ n
  · exact lcmUpto_table2500_block_20 n h20 (by omega)
  by_cases h21 : 294 ≤ n
  · exact lcmUpto_table2500_block_21 n h21 (by omega)
  by_cases h22 : 273 ≤ n
  · exact lcmUpto_table2500_block_22 n h22 (by omega)
  by_cases h23 : 250 ≤ n
  · exact lcmUpto_table2500_block_23 n h23 (by omega)
  by_cases h24 : 224 ≤ n
  · exact lcmUpto_table2500_block_24 n h24 (by omega)
  by_cases h25 : 198 ≤ n
  · exact lcmUpto_table2500_block_25 n h25 (by omega)
  by_cases h26 : 183 ≤ n
  · exact lcmUpto_table2500_block_26 n h26 (by omega)
  by_cases h27 : 169 ≤ n
  · exact lcmUpto_table2500_block_27 n h27 (by omega)
  by_cases h28 : 152 ≤ n
  · exact lcmUpto_table2500_block_28 n h28 (by omega)
  by_cases h29 : 139 ≤ n
  · exact lcmUpto_table2500_block_29 n h29 (by omega)
  by_cases h30 : 125 ≤ n
  · exact lcmUpto_table2500_block_30 n h30 (by omega)
  by_cases h31 : 110 ≤ n
  · exact lcmUpto_table2500_block_31 n h31 (by omega)
  by_cases h32 : 103 ≤ n
  · exact lcmUpto_table2500_block_32 n h32 (by omega)
  by_cases h33 : 90 ≤ n
  · exact lcmUpto_table2500_block_33 n h33 (by omega)
  by_cases h34 : 82 ≤ n
  · exact lcmUpto_table2500_block_34 n h34 (by omega)
  by_cases h35 : 74 ≤ n
  · exact lcmUpto_table2500_block_35 n h35 (by omega)
  by_cases h36 : 69 ≤ n
  · exact lcmUpto_table2500_block_36 n h36 (by omega)
  by_cases h37 : 61 ≤ n
  · exact lcmUpto_table2500_block_37 n h37 (by omega)
  by_cases h38 : 53 ≤ n
  · exact lcmUpto_table2500_block_38 n h38 (by omega)
  by_cases h39 : 46 ≤ n
  · exact lcmUpto_table2500_block_39 n h39 (by omega)
  by_cases h40 : 40 ≤ n
  · exact lcmUpto_table2500_block_40 n h40 (by omega)
  by_cases h41 : 33 ≤ n
  · exact lcmUpto_table2500_block_41 n h41 (by omega)
  by_cases h42 : 30 ≤ n
  · exact lcmUpto_table2500_block_42 n h42 (by omega)
  by_cases h43 : 26 ≤ n
  · exact lcmUpto_table2500_block_43 n h43 (by omega)
  by_cases h44 : 22 ≤ n
  · exact lcmUpto_table2500_block_44 n h44 (by omega)
  by_cases h45 : 18 ≤ n
  · exact lcmUpto_table2500_block_45 n h45 (by omega)
  by_cases h46 : 15 ≤ n
  · exact lcmUpto_table2500_block_46 n h46 (by omega)
  by_cases h47 : 12 ≤ n
  · exact lcmUpto_table2500_block_47 n h47 (by omega)
  by_cases h48 : 10 ≤ n
  · exact lcmUpto_table2500_block_48 n h48 (by omega)
  by_cases h49 : 8 ≤ n
  · exact lcmUpto_table2500_block_49 n h49 (by omega)
  by_cases h50 : 6 ≤ n
  · exact lcmUpto_table2500_block_50 n h50 (by omega)
  by_cases h51 : 4 ≤ n
  · exact lcmUpto_table2500_block_51 n h51 (by omega)
  by_cases h52 : 2 ≤ n
  · exact lcmUpto_table2500_block_52 n h52 (by omega)
  · exact lcmUpto_table2500_block_53 n (by omega) (by omega)

end Commons.NumberTheory.Chebyshev