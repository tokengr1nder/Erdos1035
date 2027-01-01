/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Spanning.Levels
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A single lower bound on the dimension pays for all polynomial factors. -/
namespace DenseCube.Scale
open Real
noncomputable section

def z (n : ℕ) := exp ((n:ℝ)/2000000)
def Q (n : ℕ) := ⌈z n ^ 20⌉₊
def K (n : ℕ) := ⌈z n ^ 30⌉₊
def d (n : ℕ) := exp (-(n:ℝ)/1000000)
def q (n : ℕ) := exp (-(n:ℝ)/100000)
def δ (n : ℕ) := exp (-(3:ℝ)*n/1000000)
def r (n : ℕ) := exp (-(3:ℝ)*n)
def ε : ℝ := 1 / 10^9
def η (D : ℕ) : ℝ := 1 / (D : ℝ)^10

variable {D n L : ℕ}

theorem dx (n : ℕ) : d n = (z n ^ 2)⁻¹ := by
  rw [d, z, ← exp_nat_mul, ← exp_neg]; congr 1; ring
theorem qx (n : ℕ) : q n = (z n ^ 20)⁻¹ := by
  rw [q, z, ← exp_nat_mul, ← exp_neg]; congr 1; ring
theorem δx (n : ℕ) : δ n = (z n ^ 6)⁻¹ := by
  rw [δ, z, ← exp_nat_mul, ← exp_neg]; congr 1; ring

structure Large (D n L : ℕ) : Prop where
  base : D = 2^64
  big : D^16 ≤ n
  levels : D^L ≤ n
  top : n < D^(L+1)

namespace Large
variable (u : Large D n L)
include u

lemma hd : 2 ≤ D := by rw [u.base]; norm_num
lemma hn : (10:ℝ)^16 ≤ n := by
  exact_mod_cast (show 10^16 ≤ D^16 by rw [u.base]; norm_num).trans u.big

lemma n_le : (n:ℝ)+1 ≤ z n := by
  have he := add_one_le_exp ((n:ℝ)/4000000)
  rw [z, show (n:ℝ)/2000000 = n/4000000+n/4000000 by ring, exp_add]
  nlinarith [u.hn, mul_le_mul he he (by positivity) (exp_pos _).le]

lemma z_lb : (10:ℝ)^16 ≤ z n := by linarith only [u.hn, u.n_le]
lemma z_one : 1 ≤ z n := by linarith only [u.z_lb]
lemma z_pos : 0 < z n := zero_lt_one.trans_le u.z_one
lemma n_z : (n:ℝ) ≤ z n := by linarith only [u.n_le]
lemma dn {k : ℕ} (h : k ≤ 16) : ((D^k:ℕ):ℝ) ≤ n := by
  exact_mod_cast (Nat.pow_le_pow_right (by have := u.hd; omega : 0 < D) h).trans u.big
lemma level {i : ℕ} (hi : i ≤ L) : D^i ≤ n :=
  (Nat.pow_le_pow_right (by have := u.hd; omega : 0 < D) hi).trans u.levels
lemma first : 1 ≤ L := by
  by_contra! h
  have ht : n < D := by simpa [show L = 0 by omega] using u.top
  exact ht.not_ge ((Nat.le_self_pow (by decide : 16 ≠ 0) D).trans u.big)

lemma L_le : (L:ℝ)+1 ≤ z n := by
  have hl : L ≤ n := (Nat.lt_pow_self u.hd).le.trans u.levels
  exact (add_le_add_left (by exact_mod_cast hl : (L:ℝ) ≤ n) _).trans u.n_le

lemma ceil_le (k : ℕ) : (⌈z n ^ k⌉₊ : ℝ) ≤ z n ^ (k+1) := by
  have hz : 2 ≤ z n := by linarith only [u.z_lb]
  have h := one_le_pow₀ u.z_one (n := k)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ z n ^ k)).le.trans ?_
  rw [pow_succ]
  nlinarith only [h, mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ z n ^ k)]

lemma tiny : δ n ≤ 1 / 10^16 := by
  rw [δx, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (u.z_lb.trans (le_self_pow₀ u.z_one (by decide)))

/-- A single exponential estimate for all the collision and clock errors. -/
private lemma pay {x a : ℝ} (hx : x ≤ z n ^ 33) (ha : 0 ≤ a) (hb : a ≤ 25/26) :
    x * a^n < δ n := by
  have hp : a ≤ exp (-1/20000) := by linarith [add_one_le_exp (-1/20000)]
  refine lt_of_le_of_lt (mul_le_mul hx (pow_le_pow_left₀ ha hp n) (by positivity)
    (by unfold z; positivity)) ?_
  rw [z, δ, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_lt_exp]
  push_cast
  linarith only [u.hn]

lemma rooms : D^3 * n * 16^n ≤ 17^n := by
  have h : ((D^3:ℕ):ℝ) * n * (16/17)^n < δ n := by
    refine u.pay ?_ (by norm_num) (by norm_num)
    refine le_trans ?_ (pow_le_pow_right₀ u.z_one (show 2 ≤ 33 by decide))
    rw [sq]
    exact mul_le_mul ((u.dn (by decide)).trans u.n_z) u.n_z (by positivity) u.z_pos.le
  have hm := h.le.trans (u.tiny.trans (by norm_num : (1:ℝ)/10^16 ≤ 1))
  rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)] at hm
  exact_mod_cast hm

lemma clips :
    32 * ((D^4:ℕ):ℝ) * D ^ 2 * ((D^3:ℕ):ℝ) ^ 3 * n ^ 4 * (7 / 8) ^ (4*n) < 1 := by
  rw [pow_mul]
  refine (u.pay ?_ (by norm_num) (by norm_num)).trans_le (u.tiny.trans (by norm_num))
  have hd : 32 * ((D^4:ℕ):ℝ) * D ^ 2 * ((D^3:ℕ):ℝ) ^ 3 ≤ n := by
    refine le_trans ?_ (Nat.cast_le.mpr u.big)
    rw [u.base]; norm_num
  refine le_trans ?_ (pow_le_pow_right₀ u.z_one (show 4+1 ≤ 33 by decide))
  rw [pow_succ' (z n) 4]
  exact mul_le_mul (hd.trans u.n_z) (pow_le_pow_left₀ (by positivity) u.n_z _) (by positivity) u.z_pos.le

lemma collision : (K n:ℝ) * ((n:ℝ)+1)^2 * (25/26)^n ≤ δ n := by
  refine (u.pay ?_ (by norm_num) le_rfl).le
  rw [show 33 = 31 + 2 by rfl, pow_add]
  exact mul_le_mul (u.ceil_le 30) (pow_le_pow_left₀ (by positivity) u.n_le 2)
    (by positivity) (by unfold z; positivity)

omit u in
private lemma card_small : 1 / (Fintype.card (Word n) : ℝ) ≤ (25 / 26 : ℝ)^n := by
  rw [card_word, Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow]
  gcongr; norm_num

lemma conflicts : (K n:ℝ) * ((↑(n+1:ℕ)):ℝ)^2 ≤ δ n * Fintype.card (Word n) := by
  rw [← div_le_iff₀ (by positivity), ← mul_one_div, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left card_small (by positivity)).trans u.collision

lemma conflict :
    (K n:ℝ) * (((D^7:ℕ):ℝ) * n * (25/26)^n + 1 / Fintype.card (Word n)) ≤ δ n := by
  refine le_trans ?_ u.collision
  rw [mul_assoc (K n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add le_rfl card_small).trans ?_
  rw [← add_one_mul]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right (u.dn (k := 7) (by decide)) (Nat.cast_nonneg n)]

lemma eta_lt : η D ≤ 1 / 10^16 := by rw [u.base]; norm_num [η]
lemma dense : 0 ≤ 1 - 2 * η D := by linarith only [u.eta_lt]
lemma small : ((D^9:ℕ):ℝ) * η D ≤ 1/4 := by rw [u.base]; norm_num [η]

lemma miss : ((D^7:ℕ):ℝ) * D * 4 * η D + 2 * δ n ≤ ε / 2 := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left u.tiny (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [u.base]; norm_num [η, ε]

lemma reach : (z n)⁻¹ ≤ (1 - 2 * η D)^(n+1) := by
  have hs : exp (-1/4000000) ≤ 1 - 2 * η D := by
    rw [neg_div, exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    exact (show (1:ℝ) ≤ (1 - 2 * η D) * (1/4000000+1) by linarith only [u.eta_lt]).trans
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) u.dense)
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hs (n+1))
  rw [z, ← exp_neg, ← exp_nat_mul, exp_le_exp, Nat.cast_add, Nat.cast_one]
  linarith only [u.hn]

lemma cover : d n + 2*δ n ≤ (99/100) * (z n)⁻¹ := by
  have hz := u.z_pos
  rw [δx, dx]
  have h : (z n ^ 6)⁻¹ ≤ (z n ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ u.z_one (by decide))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  field_simp
  linarith only [u.z_lb]

lemma err :
    (3*((L:ℝ)+1)+2)*δ n ≤ (98/100)*d n^2 := by
  have hz := u.z_pos
  rw [δx, dx]
  field_simp
  nlinarith only [u.z_lb, u.L_le, mul_le_mul_of_nonneg_right u.z_lb hz.le]

lemma places : (K n:ℝ) * (↑(n+1:ℕ):ℝ) ≤ ε * Fintype.card (Word n) := by
  have he : δ n ≤ ε := u.tiny.trans (by norm_num [ε])
  refine le_trans ?_ (u.conflicts.trans (mul_le_mul_of_nonneg_right he (by positivity)))
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by simp) (by decide)) (by positivity)

omit u in
private lemma card_exp : (Fintype.card (Word n) : ℝ) ≤ exp n := by
  rw [card_word, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_exp n

lemma tests_exp :
    (Fintype.card (Word n) : ℝ) ^ ((n+1) * Q n) ≤ exp (z n ^ 23) := by
  refine (pow_le_pow_left₀ (by positivity) card_exp _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  have hz := u.z_pos
  refine (mul_le_mul (mul_le_mul u.n_le (u.ceil_le 20) (by positivity) hz.le)
    u.n_z (by positivity) (by positivity)).trans_eq ?_
  ring

private lemma enough : z n ^ 23 + 100 * z n ≤ δ n * K n := by
  have hz := u.z_pos
  rw [δx, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Nat.le_ceil (z n ^ 30))
  rw [show 30 = 24 + 6 by rfl, pow_add, pow_succ (z n) 23]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl : 101 ≤ z n := by linarith only [u.z_lb]
  linarith only [le_self_pow₀ u.z_one (show 23 ≠ 0 by decide),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ z n ^ 23)]

lemma tail {x p : ℝ} (hx : x ≤ z n) (hp : 0 ≤ p) (he : p ≤ exp (z n ^ 23)) :
    x * p * exp (-δ n * K n) ≤ 1/100 := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hx he hp u.z_pos.le) (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, neg_mul, ← sub_eq_add_neg, ← neg_sub, exp_neg, mul_inv_le_iff₀ (exp_pos _)]
  linarith only [u.enough, add_one_le_exp (δ n * K n - z n ^ 23)]

lemma col_tail : (Fintype.card (Word n) : ℝ) * exp (-δ n * K n) ≤ 1/100 := by
  rw [← one_mul (Fintype.card (Word n) : ℝ)]
  exact u.tail u.z_one (by positivity) (card_exp.trans (exp_le_exp.mpr
    (u.n_z.trans (le_self_pow₀ u.z_one (by decide)))))

lemma row_tail {x : ℝ} (hx : x ≤ z n) :
    x * Fintype.card (Word n) * r n ≤ 1/100 := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hx card_exp (by positivity) u.z_pos.le) (exp_pos _).le).trans ?_
  rw [z, ← exp_add, ← exp_add, ← neg_neg (_ + -3 * (n:ℝ)), exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [u.hn]

def amplification (n D i : ℕ) :=
  exp (if i = 0 then (n : ℝ) / 10^6 else 4 * n * (D : ℝ)^(i+1))

lemma amp_zero : (1 / (1 - 4 * ε))^(n+1) ≤ amplification n D 0 := by
  have h : 1 / (1 - 4 * ε) ≤ exp (1 / 2000000) :=
    le_trans (by norm_num [ε]) (add_one_le_exp _)
  refine (pow_le_pow_left₀ (by norm_num [ε]) h (n+1)).trans ?_
  rw [← exp_nat_mul, amplification, ite_eq_left rfl, exp_le_exp]
  push_cast
  linarith only [u.hn]

lemma amp_pos (i : ℕ) (hi : 1 ≤ i) :
    (2 * exp ((D : ℝ)^(i+1)))^(n+1) ≤ amplification n D i := by
  have ht : 1 ≤ (D : ℝ)^(i+1) := one_le_pow₀ (by rw [u.base]; norm_num)
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right two_exp (exp_pos _).le) (n+1)).trans ?_
  rw [← exp_add, ← exp_nat_mul, amplification, ite_eq_right (by omega : i ≠ 0), exp_le_exp]
  push_cast
  nlinarith [u.hn, mul_le_mul_of_nonneg_right u.hn (pow_nonneg (Nat.cast_nonneg D) (i+1))]

/-- Either support threshold pays for the comparison factor in a full block. -/
lemma block (i : ℕ) (hi : i ≤ L) {x : ℝ} (hx : x ≤ -(n : ℝ)/1000000)
    {k : ℕ} (hk : 10^8 * D * D^i ≤ k) :
    amplification n D i * ((D : ℝ)^i * exp x)^k ≤ r n^2 := by
  have ht : 1 ≤ (D : ℝ)^(i+1) := one_le_pow₀ (by rw [u.base]; norm_num)
  have hnt := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have htn : (D : ℝ)^i ≤ n := by exact_mod_cast u.level hi
  have hk' : (10 : ℝ)^8 * (D : ℝ)^(i+1) ≤ k := by
    rw [pow_succ' (D : ℝ) i, ← mul_assoc]; exact_mod_cast hk
  refine le_trans (b := exp (4 * n * (D : ℝ)^(i+1)) * (exp ((n:ℝ)/2000000) * exp x)^k) ?_ ?_
  · unfold amplification
    gcongr
    · split <;> linarith only [hnt, u.hn]
    · exact htn.trans u.n_z
  · rw [r, ← exp_add ((n:ℝ)/2000000), ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith only [hnt, u.hn, mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)]

lemma test (i : ℕ) (hi : i ≤ L) :
    amplification n D i * (2 * ((D : ℝ)^i * q n)^(if i = 0 then 1 else D^4 * D^i)) ≤ δ n := by
  have h2 : 2 ≤ z n := by linarith only [u.z_lb]
  unfold z at h2
  by_cases hi0 : i = 0
  · subst i
    simp only [amplification, q, δ, ite_true, pow_zero, one_mul, pow_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [u.hn]
  · rw [ite_eq_right hi0, mul_left_comm, q]
    refine (mul_le_mul h2 (u.block i hi (by linarith only [u.hn])
      (Nat.mul_le_mul_right _ (by rw [u.base]; norm_num)))
      (mul_nonneg (by unfold amplification; positivity) (by positivity)) (exp_pos _).le).trans ?_
    rw [r, δ, ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith only [u.hn]

lemma trials : 1 ≤ q n * Q n := by
  rw [qx, ← div_eq_inv_mul, one_le_div (pow_pos u.z_pos _)]
  exact Nat.le_ceil _

lemma total :
    (Fintype.card (Word n) : ℝ) * r n + Fintype.card (Word n) * exp (-δ n*K n) +
      (Fintype.card (Word n) : ℝ)^((n+1)*Q n) * exp (-δ n*K n) < 1 := by
  have hr := u.row_tail u.z_one
  have ht := u.tail u.z_one (by positivity) u.tests_exp
  rw [one_mul] at hr ht
  linarith only [hr, ht, u.col_tail]

end Large
end
end DenseCube.Scale
