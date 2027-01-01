/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Windows
public import Spanning.Scale
public import Spanning.Product
public import Spanning.Moment
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Simultaneous integer clocks by finite averaging, as in §5. -/

namespace DenseCube
open Finset Real
open scoped Classical BigOperators
noncomputable section

namespace Clocks

abbrev Draw (n : ℕ) := Word n → Fin (17 ^ n)

private def value {n : ℕ} (ω : Draw n) (u : Word n) := (ω u).val + 8^n + 1

variable {n L D B T : ℕ}

private def a (y u : Word n) : ℕ := 16 ^ (n - hammingDist y u)

variable (U : Draw n)

private def s (y u : Word n) : ℝ := ((a y u : ℝ) / value U u) ^ 2

private def Good (y : Word n) (t : ℕ) : Prop :=
  (t : ℝ) / 2 ≤ (∑ u, if value U u ≤ t * a y u then (1 : ℝ) else 0) ∧
  ∑ u, min 1 ((t : ℝ) ^ 2 * s U y u) ≤ 16 * t

private def S (y : Word n) := ∑ u, s U y u
private def Z (y : Word n) := ∑ u, s U y u ^ 2

private theorem spos (y u : Word n) : 0 < s U y u := by
  unfold s a value
  positivity

private theorem Zpos (y : Word n) : 0 < Z U y :=
  sum_pos (fun u _ => pow_pos (spos U y u) 2) univ_nonempty

/-- The clipped sum controls both small and large summands in a single
Cauchy–Schwarz inequality. -/
private theorem good_bounds {y : Word n} {t : ℕ}
    (ht : 0 < t) (hg : Good U y t) :
    1 ≤ 2 * (t : ℝ) ^ 3 * Z U y ∧ S U y ^ 2 / Z U y ≤ 528 * t := by
  let X (u : Word n) := (t : ℝ) ^ 2 * s U y u
  let c (u : Word n) := min 1 (X u)
  have hx (u) : 0 ≤ X u := mul_nonneg (sq_nonneg _) (spos U y u).le
  have hc (u) : 0 ≤ c u := le_min zero_le_one (hx u)
  have hlow : (t : ℝ) / 2 ≤ ∑ u, (X u) ^ 2 := by
    refine hg.1.trans (sum_le_sum ?_)
    intro u _
    split
    · rename_i h
      have hu' : 0 < (value U u : ℝ) := by unfold value; positivity
      apply one_le_pow₀
      unfold X s
      rw [← mul_pow, ← mul_div_assoc]
      apply one_le_pow₀
      exact (one_le_div hu').mpr (by exact_mod_cast h)
    · exact sq_nonneg _
  have hhigh : ∑ u, c u ≤ 16 * t := hg.2
  have cs : (∑ u, X u) ^ 2 ≤ (∑ u, c u) * ∑ u, (c u + X u ^ 2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun u _ => hc u)
      (fun u _ => add_nonneg (hc u) (sq_nonneg _))
    intro u _
    unfold c
    rcases le_total 1 (X u) with h | h
    · rw [min_eq_left h, one_mul]
      exact le_add_of_nonneg_left zero_le_one
    · rw [min_eq_right h, mul_add, ← sq]
      exact le_add_of_nonneg_right (mul_nonneg (hx u) (sq_nonneg _))
  rw [sum_add_distrib] at cs
  have hbound : (∑ u, X u) ^ 2 ≤ 528 * (t : ℝ) * ∑ u, X u ^ 2 := by
    refine cs.trans ?_
    calc
      _ ≤ (16 * (t : ℝ)) * (33 * ∑ u, X u ^ 2) :=
        mul_le_mul hhigh (by linarith only [hlow, hhigh])
          (add_nonneg (sum_nonneg fun u _ => hc u) (sum_nonneg fun _ _ => sq_nonneg _))
          (by positivity)
      _ = _ := by ring
  have hX : ∑ u, X u ^ 2 = (t : ℝ) ^ 4 * Z U y := by
    simp only [X, Z, mul_pow, ← pow_mul, ← mul_sum]
  rw [hX] at hlow
  rw [hX, show ∑ u, X u = (t : ℝ) ^ 2 * S U y by simp only [S, X, mul_sum]] at hbound
  constructor
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : (0 : ℝ) < t)
    linarith only [hlow]
  · apply (div_le_iff₀ (Zpos U y)).mpr
    apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr ht : (0 : ℝ) < t) 4)
    linarith only [hbound]

private def scale (x y : Word n) := (256 : ℝ) ^ rho x y

private theorem s_ratio (x y u : Word n) : s U x u ≤ scale x y ^ 2 * s U y u := by
  have ha : (a x u : ℝ) ≤ scale x y * a y u := by
    unfold a scale
    push_cast
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (agree_le x y u)
  unfold s
  rw [← mul_pow, ← mul_div_assoc]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by positivity)) _

/-- Both individual weights and their sum have the same distortion. -/
private theorem ratio (hD : 2 ^ 64 ≤ D) {x y : Word n}
    {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ scale x y ^ 2 * t) :
    r^2 / Z U x ≤ (D : ℝ) ^ rho x y * (t^2 / Z U y) := by
  have hz : Z U y ≤ scale x y ^ 4 * Z U x := by
    unfold Z
    rw [mul_sum, show scale x y = scale y x by simp only [scale, rho_comm x y]]
    refine sum_le_sum fun u _ => ?_
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (spos U y u).le (s_ratio U y x u) 2
  rw [← mul_div_assoc, div_le_div_iff₀ (Zpos U x) (Zpos U y)]
  calc
    _ ≤ (scale x y ^ 2 * t)^2 * (scale x y ^ 4 * Z U x) :=
      mul_le_mul (pow_le_pow_left₀ hr h 2) hz (Zpos U y).le (sq_nonneg _)
    _ = scale x y ^ 8 * t^2 * Z U x := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Zpos U x).le
      unfold scale
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 256^8 ≤ D from hD)) _

private theorem light (hL : D ^ L ≤ n)
    (hclip : 32 * (B : ℝ) * D ^ 2 * T ^ 3 * n ^ 4 * (7 / 8) ^ (4 * n) < 1)
    (y u : Word n) (hlow : 1 ≤ 2 * ((T * D ^ L : ℕ) : ℝ) ^ 3 * Z U y)
    (h : 1 ≤ 16 * (B : ℝ) * D ^ 2 * n * (s U y u ^ 2 / Z U y)) :
    (13 / 5 : ℝ) ^ n ≤ 4 ^ (n - hammingDist y u) := by
  rw [← mul_div_assoc, le_div_iff₀ (Zpos U y), one_mul] at h
  have ha : (7 : ℝ) ^ n ≤ a y u := by
    by_contra! hn
    have hs : s U y u ^ 2 ≤ (7 / 8 : ℝ) ^ (4 * n) := by
      unfold s
      rw [Nat.mul_comm 4 n, pow_mul (7 / 8 : ℝ), div_pow (7 : ℝ), ← pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      have hv : 8^n ≤ value U u := by unfold value; omega
      exact div_le_div₀ (by positivity) hn.le (by positivity) (by exact_mod_cast hv)
    apply hclip.not_ge
    have htn : ((T * D ^ L : ℕ) : ℝ) ≤ (T : ℝ) * n := by exact_mod_cast Nat.mul_le_mul_left T hL
    calc
      _ ≤ _ := hlow
      _ ≤ 2 * ((T : ℝ) * n) ^ 3 * (16 * B * D ^ 2 * n * (7 / 8) ^ (4 * n)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htn 3)
          (by positivity)) (h.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
          (Zpos U y).le (by positivity)
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n, Nat.mul_comm (n - _), pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (show (13 / 5 : ℝ) ^ 2 ≤ 7 by norm_num) n).trans ?_
  simpa [a, show (4 : ℝ) ^ 2 = 16 by norm_num] using ha

/-- Offset the clocks to keep them away from zero. The loss over all
centers is at most one in the expected number of early clocks. -/
private theorem early {A M b : ℕ} (h : A ≤ M) :
    (A : ℝ) / M ≤ (𝔼 k : Fin M, if k.val + b + 1 ≤ A then (1 : ℝ) else 0) + (b : ℝ) / M := by
  have he : (range M).filter (fun k => k + b + 1 ≤ A) = range (A-b) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← Finset.sum_range (fun k => if k + b + 1 ≤ A then (1 : ℝ) else 0), ← sum_filter,
    he, sum_const, nsmul_eq_mul, mul_one, card_range, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show A ≤ A-b+b by omega)) (by positivity)

private theorem clip_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    min 1 ((x / (y + 1)) ^ 2) ≤ 4 * x ^ 2 / (x + y) - 4 * x ^ 2 / (x + (y + 1)) := by
  rw [show 4 * x ^ 2 / (x + y) - 4 * x ^ 2 / (x + (y + 1)) =
    4 * x ^ 2 / ((x + y) * (x + (y + 1))) by field_simp; ring]
  rcases le_total x (y + 1) with h | h
  · refine (min_le_right _ _).trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (x + y) * (x + (y + 1)) ≤ 4 * (y + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith

private theorem clip_mean {A M b : ℕ} (h : 0 < A) :
    (𝔼 k : Fin M, min 1 (((A : ℝ) / ((k.val:ℝ) + b + 1)) ^ 2)) ≤ 4 * A / (M : ℝ) := by
  have hA : 0 < (A : ℝ) := Nat.cast_pos.mpr h
  let f (k : ℕ) := 4 * (A : ℝ) ^ 2 / (A + (k + b))
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← Finset.sum_range (fun k => min 1 (((A : ℝ) / ((k : ℝ) + b + 1)) ^ 2))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ k ∈ range M, (f k - f (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      simpa only [f, Nat.cast_add, Nat.cast_one, add_right_comm (k : ℝ) 1] using
        clip_le hA (by positivity : 0 ≤ (k : ℝ) + b)
    _ = f 0 - f M := sum_range_sub' f M
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ ≤ _ := by unfold f; push_cast; field_simp; nlinarith [mul_nonneg hA.le (Nat.cast_nonneg b)]

/-- The tangent bound at the opposite sign proves both exponential tilts. -/
private theorem tilt {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [Nonempty K]
    (X : I → K → ℝ) (hX : ∀ i k, X i k ∈ Set.Icc (0 : ℝ) 1)
    (α β b : ℝ) (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ 1 + β * x ∧ 1 ≤ (1 + β * x) * (1 - α * x)) :
    (𝔼 ω : I → K, exp (b + α * ∑ i, X i (ω i))) ≤ exp (b + β * ∑ i, 𝔼 k, X i k) := by
  have aux (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : exp (α * x) ≤ 1 + β * x := by
    rw [← neg_neg (α * x), exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    obtain ⟨hn,ht⟩ := h x hx.1 hx.2
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa [sub_eq_add_neg, add_comm] using add_one_le_exp (-(α*x))
  have bound (i : I) : (𝔼 k, exp (α * X i k)) ≤ exp (β * 𝔼 k, X i k) := by
    refine (expect_le_expect fun k _ => aux _ (hX i k)).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, add_comm]
    exact add_one_le_exp _
  simp only [exp_add, mul_sum, exp_sum, ← mul_expect]
  rw [expect_prod_coord (U := fun _ : I => K) univ (fun j : I => j) Function.injective_id
    (fun i k => exp (α * X i k))]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ =>
    (exp_pos _).le) (fun i _ => bound i)) (exp_pos _).le

private theorem row_fail (y : Word n) {t : ℕ} (ht : 16 ≤ t) (hm : t * 16 ^ n ≤ 17 ^ n) :
    (𝔼 ω : Draw n, if ¬Good ω y t then (1 : ℝ) else 0) ≤
      2 * exp (-(t : ℝ) / 16) := by
  let X (u : Word n) (k : Fin (17 ^ n)) : ℝ := if k.val + 8^n + 1 ≤ t * a y u then 1 else 0
  let Y (u : Word n) (k : Fin (17 ^ n)) : ℝ :=
    min 1 ((((t * a y u : ℕ) : ℝ) / ((k.val : ℝ) + ((8^n : ℕ) : ℝ) + 1)) ^ 2)
  have hX (u k) : X u k ∈ Set.Icc (0 : ℝ) 1 := by unfold X; split <;> simp
  have hY (u k) : Y u k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩
  have hYeq (ω : Draw n) (u : Word n) :
      min 1 ((t : ℝ) ^ 2 * s ω y u) = Y u (ω u) := by
    unfold Y s value
    push_cast
    rw [← mul_pow, ← mul_div_assoc]
  have hsum : (∑ u, ((t * a y u : ℕ) : ℝ) / ((17 ^ n : ℕ) : ℝ)) = t := by
    simp only [← sum_div, ← Nat.cast_sum, ← mul_sum, a, sum_weight, show (16 : ℕ) + 1 = 17 by rfl]
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
  have hXsum : (t : ℝ) - 1 ≤ ∑ u, 𝔼 k, X u k := by
    have h (u : Word n) : ((t * a y u : ℕ) : ℝ) / ((17^n : ℕ) : ℝ) ≤
        (𝔼 k, X u k) + ((8^n : ℕ) : ℝ) / ((17^n : ℕ) : ℝ) :=
      early ((Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 16)
        (Nat.sub_le n (hammingDist y u)))).trans hm)
    have hh := sum_le_sum (s := univ) fun u _ => h u
    rw [hsum, sum_add_distrib, sum_const, card_univ, card_word, nsmul_eq_mul,
      ← mul_div_assoc, ← Nat.cast_mul, ← mul_pow] at hh
    have he : (((2*8)^n : ℕ) : ℝ) / ((17^n : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.pow_le_pow_left (by decide : 2*8 ≤ 17) n)
    linarith
  have hYsum : (∑ u, 𝔼 k, Y u k) ≤ 4 * t := by
    calc
      _ ≤ ∑ u, 4 * ((t * a y u : ℕ) : ℝ) / ((17 ^ n : ℕ) : ℝ) :=
        sum_le_sum fun u _ => clip_mean (by unfold a; positivity)
      _ = _ := by simp_rw [mul_div_assoc]; rw [← mul_sum, hsum]
  have lo := tilt X hX (-1 / 2) (-1 / 3) (t / 4) (by intros; constructor <;> nlinarith)
  have hi := tilt Y hY (1 / 2) 1 (-8 * t) (by intros; constructor <;> nlinarith)
  have ht' : (16 : ℝ) ≤ t := by exact_mod_cast ht
  rw [two_mul]
  refine le_trans ?_ (add_le_add
    (lo.trans (exp_le_exp.mpr (by linarith))) (hi.trans (exp_le_exp.mpr (by linarith))))
  rw [← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  split
  · rename_i h
    unfold Good at h
    simp_rw [hYeq] at h
    by_cases hl : (t : ℝ) / 2 ≤ ∑ u, X u (ω u)
    · have hh : 16 * (t : ℝ) < ∑ u, Y u (ω u) := lt_of_not_ge fun h' => h ⟨hl, h'⟩
      exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp_iff.mpr (by linarith))
    · exact le_add_of_le_of_nonneg (one_le_exp_iff.mpr (by linarith)) (exp_pos _).le
  · exact add_nonneg (exp_pos _).le (exp_pos _).le

end Clocks

open Clocks

/-- Choose one draw satisfying the bounds at all levels. -/
theorem exists_clockData {n L D : ℕ} (b : Scale.Large D n L) :
    Nonempty (ClockData n L D (D^4) (rareRate D)) := by
  have hd : 1 ≤ D := (by have := b.hd; omega)
  have ht (i : ℕ) : 16 ≤ D^3 * D^i :=
    (show 16 ≤ D^3 by rw [b.base]; norm_num).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let E (ω : Draw n) (i : ℕ) := ({y | ¬Good ω y (D^3 * D ^ i)} : Finset (Word n))
  have bound (i : ℕ) (hi : i ≤ L) (y : Word n) :
      prob (uniform (Draw n)) (fun ω => y ∈ E ω i) ≤ rareRate D i * tailRate D i := by
    have hm : D^3 * D ^ i * 16 ^ n ≤ 17 ^ n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (b.level hi))).trans b.rooms
    rw [prob_uniform]
    refine le_trans ?_ ((row_fail y (ht i) hm).trans ?_)
    · simp [E]
    rw [Nat.cast_mul, Nat.cast_pow D i, ← neg_mul]
    exact clock_tail b.base i
  have hf := (prob_levels E (fun i _ => rareRate_pos D i) bound).trans (tailRate_sum b.base _)
  obtain ⟨ω, _, hg'⟩ := good_of_prob_lt_one uniform_total (hf.trans_lt (by norm_num))
  have hg := not_not.mp hg'
  have ht₀ (i) : 0 < D^3 * D ^ i := lt_of_lt_of_le (by decide) (ht i)
  have hgL (y : Word n) : Good ω y (D^3 * D ^ L) := by
    by_contra hy
    exact no_member (hg L le_rfl) (rareRate_top b.base b.top) (mem_filter.mpr ⟨mem_univ y, hy⟩)
  have eff (i : ℕ) (y : Word n) (h : Good ω y (D^3 * D ^ i)) :
      S ω y ^ 2 / Z ω y ≤ ((D^4 : ℕ) : ℝ) * D ^ i := by
    refine (good_bounds ω (ht₀ i) h).2.trans ?_
    rw [Nat.cast_mul, ← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right (D ^ i) (show 528 * D^3 ≤ D^4 by rw [b.base]; norm_num)
  have hS (y : Word n) : 0 < S ω y := sum_pos (fun u _ => spos ω y u) univ_nonempty
  refine ⟨⟨fun y u => s ω y u ^ 2 / Z ω y, fun y u => s ω y u / S ω y,
    fun y => S ω y ^ 2 / Z ω y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y => eff L y (hgL y),
    ?_, ?_⟩⟩
  · exact fun y u => div_nonneg (sq_nonneg _) (Zpos ω y).le
  · exact fun y => by rw [← sum_div]; exact div_self (Zpos ω y).ne'
  · exact fun y u => div_nonneg (spos ω y u).le (hS y).le
  · exact fun y => by rw [← sum_div]; exact div_self (hS y).ne'
  · intro y u
    have := hS y
    have := Zpos ω y
    exact le_of_eq (by field_simp)
  · intro x y u
    exact ratio ω b.base.ge (spos ω x u).le (s_ratio ω x y u)
  · intro x y hxy
    have hs : S ω x ≤ scale x y ^ 2 * S ω y := by
      unfold S
      rw [mul_sum]
      exact sum_le_sum fun u _ => s_ratio ω x y u
    refine (ratio ω b.base.ge (hS x).le hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (sq_nonneg _) (Zpos ω y).le)
    exact_mod_cast (Nat.pow_le_pow_right hd hxy).trans (pow_one _).le
  · intro i hi
    refine (mass_mono ?_).trans (hg i hi)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hy).2.not_ge (eff i y h)⟩
  · exact fun y u => light ω b.levels b.clips y u (good_bounds ω (ht₀ L) (hgL y)).1

end
end DenseCube
