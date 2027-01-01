/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The level-dependent estimates in §§4–9. -/

namespace DenseCube
open Finset Real
noncomputable section

def tailRate (D i : ℕ) := exp (-100 * (D : ℝ) ^ i)
def rareRate (D i : ℕ) := exp (-(D : ℝ) ^ 2 * D ^ i)

theorem tailRate_pos (D i : ℕ) : 0 < tailRate D i := exp_pos _
theorem rareRate_pos (D i : ℕ) : 0 < rareRate D i := exp_pos _

variable {D n L : ℕ}

theorem two_exp : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]

theorem two_pow_exp (i : ℕ) : (2 : ℝ) ^ i ≤ exp i := by
  simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) two_exp i

private theorem rate_base (hD : D = 2 ^ 64) : (2000 : ℝ) ≤ D := by rw [hD]; norm_num

private theorem rate_exp (hD : D = 2 ^ 64) (i : ℕ) :
    (D : ℝ) ^ i ≤ exp ((i : ℝ) * 64) := by
  rw [exp_nat_mul, hD]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast two_pow_exp 64) i

private theorem rate_growth (hD : D = 2 ^ 64) (i : ℕ) :
    (i : ℝ) + 1 ≤ (D : ℝ) ^ i := by
  exact_mod_cast (show i + 1 ≤ D ^ i from Nat.lt_pow_self (by omega : 1 < D))

theorem tailRate_tiny (hD : D = 2 ^ 64) (i : ℕ) : tailRate D i ≤ 1 / 10 ^ 9 := by
  rw [tailRate, neg_mul, exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ((show (10 : ℝ)^9 ≤ 2^30 by norm_num).trans
    ((two_pow_exp 30).trans (exp_le_exp.mpr ?_)))
  norm_num
  linarith [rate_growth hD i, Nat.cast_nonneg (α := ℝ) i]

theorem tailRate_low (hD : D = 2 ^ 64) (i : ℕ) :
    2 * tailRate D i ≤ exp (-(D : ℝ) ^ i) := by
  refine (mul_le_mul_of_nonneg_right two_exp (tailRate_pos D i).le).trans ?_
  rw [tailRate, ← exp_add, exp_le_exp]
  linarith [rate_growth hD i, Nat.cast_nonneg (α := ℝ) i]

/-- Each successive term is at most half the previous one. -/
theorem tailRate_sum (hD : D = 2 ^ 64) (m : ℕ) :
    (∑ i ∈ range m, tailRate D i) ≤ 1 / 100 := by
  suffices aux : (∑ i ∈ range m, tailRate D i) + 2 * tailRate D m ≤ 2 * tailRate D 0 by
    linarith [tailRate_tiny hD 0, tailRate_pos D m]
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * tailRate D (m+1) ≤ tailRate D m := by
      refine (tailRate_low hD _).trans (exp_le_exp.mpr ?_)
      rw [pow_succ, neg_mul, neg_le_neg_iff, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [rate_base hD]) (by positivity)
    rw [sum_range_succ]; linarith

theorem rareRate_top (hD : D = 2 ^ 64) (hL : n < D ^ (L + 1)) :
    rareRate D L * 2 ^ n < 1 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (two_pow_exp n) (rareRate_pos D L).le) ?_
  rw [rareRate, ← exp_add, exp_lt_one_iff, neg_mul, add_comm, ← sub_eq_add_neg, sub_neg, ← pow_add]
  exact_mod_cast hL.trans_le (Nat.pow_le_pow_right (by omega : 0 < D) (by omega : L+1 ≤ 2+L))

theorem rareRate_cost (hD : D = 2 ^ 64) (i j : ℕ) (hji : j ≤ i + 1) :
    2 * rareRate D i ≤ tailRate D j * tailRate D i := by
  refine (mul_le_mul_of_nonneg_right two_exp (rareRate_pos D i).le).trans ?_
  rw [rareRate, tailRate, tailRate, ← exp_add, ← exp_add, exp_le_exp]
  have ht := pow_le_pow_right₀ (show (1 : ℝ) ≤ D by linarith [rate_base hD]) hji
  rw [pow_succ] at ht
  have h : 100 * (D : ℝ) + 101 ≤ (D : ℝ) ^ 2 := by rw [hD]; norm_num
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg D) i),
    rate_growth hD i, Nat.cast_nonneg (α := ℝ) i]

theorem clock_tail (hD : D = 2 ^ 64) (i : ℕ) :
    2 * exp (-((D ^ 3 : ℕ) : ℝ) * D ^ i / 16) ≤ rareRate D i * tailRate D i := by
  refine (mul_le_mul_of_nonneg_right two_exp (exp_pos _).le).trans ?_
  rw [rareRate, tailRate, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_pow]
  have h : (D : ℝ) ^ 2 + 101 ≤ (D : ℝ) ^ 3 / 16 := by rw [hD]; norm_num
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg D) i),
    rate_growth hD i, Nat.cast_nonneg (α := ℝ) i]

theorem tailRate_interpolate (hD : D = 2 ^ 64) (j : ℕ) :
    tailRate D (j+1) * (((D^4 * D^(j+1) : ℕ) : ℝ) * (D : ℝ)^(j+1)) ^ 2 ≤ tailRate D j ^ 2 := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_add, ← pow_add]
  have he := pow_le_pow_left₀ (by positivity) (rate_exp hD (4 + (j+1) + (j+1))) 2
  refine (mul_le_mul_of_nonneg_left he (tailRate_pos D _).le).trans ?_
  rw [tailRate, tailRate, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, pow_succ (D : ℝ) j]
  push_cast
  have h := mul_le_mul_of_nonneg_left (rate_base hD) (pow_nonneg (Nat.cast_nonneg D) j)
  linarith only [h, rate_growth hD j, Nat.cast_nonneg (α := ℝ) j]

private theorem window_factor (hD : D = 2 ^ 64) (i : ℕ) (hi : 2 ≤ i) :
    (D : ℝ) ^ 7 * D ^ i * (D ^ i + 1) * (2 : ℝ) ^ (i+1) ≤ exp (1000 * i) := by
  have hd : (2 : ℝ) ≤ D := by linarith [rate_base hD]
  calc
    _ ≤ (D : ℝ)^7 * D^i * D^(i+1) * D^(i+1) := by
      gcongr
      exact_mod_cast (show D^i + 1 ≤ D^(i+1) from Nat.pow_lt_pow_right (by omega : 1 < D) (Nat.lt_succ_self i))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      refine (rate_exp hD _).trans (exp_le_exp.mpr ?_)
      push_cast
      linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]

/-- Counting padded windows and allowing all the mixed sample densities
still leaves the product of the required exceptional and error rates. -/
theorem window_tail (hD : D = 2 ^ 64) (i : ℕ) (hi : 2 ≤ i) :
    (((D ^ 7 : ℕ) : ℝ) * D ^ i * (D ^ i + 1)) ^ (D ^ 7 * D ^ i) *
      (((2 : ℝ) ^ (i+1)) ^ (D ^ 7 * D ^ i) *
        exp (-((D ^ 9 : ℕ) : ℝ) * (↑i-1) * D ^ i / 2)) ≤ rareRate D i * tailRate D i := by
  rw [← mul_assoc, ← mul_pow, Nat.cast_pow]
  have hw := pow_le_pow_left₀ (by positivity) (window_factor hD i hi) (D ^ 7 * D ^ i)
  refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
  rw [rareRate, tailRate, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h : (D : ℝ) ^ 7 * (1000 * i) + D ^ 2 + 100 ≤ (D : ℝ) ^ 9 * (↑i-1) / 2 := by
    rw [hD]
    norm_num
    linarith only [hi']
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg D) i)]

end
end DenseCube
