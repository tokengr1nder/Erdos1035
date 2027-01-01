/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Main
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
Shared samples from §5 of Howe, Huffman, Kohlmeyer and Kruer. Enlarging the
windows at each center avoids enumerating a Hamming ball of windows.
-/

namespace DenseCube
open Finset
noncomputable section

theorem no_member {n : ℕ} {s : Finset (Word n)} {x : Word n} {a : ℝ}
    (hs : mass s ≤ a) (ha : a * 2^n < 1) : x ∉ s := by
  rw [mass, card_word, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at hs
  exact fun hx => ha.not_ge ((show (1 : ℝ) ≤ #s by exact_mod_cast card_pos.mpr ⟨x,hx⟩).trans hs)

/-- Normalized clock weights `p = s² / Σs²`, `q = s / Σs`. -/
structure ClockData (n L D B : ℕ) (ξ : ℕ → ℝ) where
  p : Word n → Word n → ℝ
  q : Word n → Word n → ℝ
  eff : Word n → ℝ
  p_nonneg : ∀ y u, 0 ≤ p y u
  p_sum : ∀ y, ∑ u, p y u = 1
  q_nonneg : ∀ y u, 0 ≤ q y u
  q_sum : ∀ y, ∑ u, q y u = 1
  p_sq : ∀ y u, p y u ≤ eff y * q y u ^ 2
  p_ratio : ∀ x y u, p x u ≤ (D : ℝ) ^ rho x y * p y u
  eff_step : ∀ x y, rho x y ≤ 1 → eff x ≤ D * eff y
  eff_top : ∀ y, eff y ≤ (B : ℝ) * D ^ L
  eff_tail : ∀ i ≤ L, mass {y | (B : ℝ) * D ^ i < eff y} ≤ ξ i
  light : ∀ y u, 1 ≤ 16 * (B : ℝ) * D ^ 2 * n * p y u →
    (13 / 5 : ℝ) ^ n ≤ 4 ^ (n - hammingDist y u)

/-- `F` gives the samples. `J` covers all nearby choices, and `G` covers
all nearby windows with enough slots to pad a failing window to full size. -/
structure Windows (A : Type) [DecidableEq A] (n L D B C : ℕ) (ξ : ℕ → ℝ) where
  level : A → ℕ
  ell : Word n → ℕ
  F : ℕ → Word n → Finset A
  J : ℕ → Word n → Finset A
  G : ℕ → Word n → Finset A
  ell_le : ∀ y, ell y ≤ L
  ell_step : ∀ x y, rho x y ≤ 1 → ell x ≤ ell y + 1
  ell_tail : ∀ i ≤ L, mass {y | i < ell y} ≤ ξ i
  F_level : ∀ {i y a}, a ∈ F i y → level a = i
  F_card : ∀ i ≤ L, ∀ y, ell y ≤ i → 4 * B * D ^ i ≤ #(F i y)
  J_card : ∀ i y, #(J i y) ≤ C * D ^ i
  G_level : ∀ {i y a}, a ∈ G i y → level a ≤ i + 1 ∧ i ≤ level a + 1
  G_lower : ∀ i ≤ L, ∀ y, C * D ^ i ≤ #(G i y)
  G_card : ∀ i ≤ L, ∀ y, #(G i y) ≤ C * D ^ i * (D ^ i + 1)
  F_subset_J : ∀ {i j x y}, rho x y ≤ 1 → i ≤ j + 1 → j ≤ i + 1 → F j x ⊆ J i y
  J_subset_G : ∀ {i x y}, rho x y ≤ i → J i x ⊆ G i y
  J_overlap : ∀ i ≤ L, ∀ a, mass {y | a ∈ J i y} ≤ (25 / 26 : ℝ) ^ n

namespace ClockData
variable {n L D B C : ℕ} {ξ : ℕ → ℝ} (w : ClockData n L D B ξ)

private theorem has_level (y : Word n) : ∃ i : ℕ, w.eff y ≤ (B : ℝ) * D ^ i :=
  ⟨L, w.eff_top y⟩

private def ell (y : Word n) := Nat.find (w.has_level y)

private theorem ell_spec (y : Word n) : w.eff y ≤ (B : ℝ) * D ^ w.ell y :=
  Nat.find_spec (w.has_level y)

private theorem floor_loss {v a : ℝ} (ha : 0 ≤ a) (h : v ≤ a ^ 2) :
    v ≤ (⌊v⌋₊ : ℝ) + a := by
  rcases le_total 1 a with h₁ | h₁
  · linarith [Nat.lt_floor_add_one v]
  · nlinarith [Nat.cast_nonneg (α := ℝ) ⌊v⌋₊]

private theorem floor_sum_le (y : Word n) (r : ℕ) :
    (∑ u, ⌊(r : ℝ) * w.p y u⌋₊) ≤ r := by
  have h := sum_le_sum (s := univ) (fun u _ =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (w.p_nonneg y u)))
  rw [← mul_sum, w.p_sum, mul_one] at h
  exact_mod_cast h

private theorem floor_sum_lower (hD : 1 ≤ D) (i : ℕ) (y : Word n) (hi : w.ell y ≤ i) :
    4 * B * D ^ i ≤ ∑ u, ⌊((16 * B * D ^ i : ℕ) : ℝ) * w.p y u⌋₊ := by
  let r := 16 * B * D ^ i
  let a := (B : ℝ) * D ^ i
  have he : w.eff y ≤ a := (w.ell_spec y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hD) hi) (by positivity))
  have hr : (r : ℝ) = 16 * a := by unfold r a; push_cast; ring
  have aux (u : Word n) :
      (r : ℝ) * w.p y u ≤ (⌊(r : ℝ) * w.p y u⌋₊ : ℝ) + 4 * a * w.q y u := by
    have hq := w.q_nonneg y u
    apply floor_loss (by unfold a; positivity)
    calc
      _ ≤ (r : ℝ) * (a * w.q y u ^ 2) := mul_le_mul_of_nonneg_left
        ((w.p_sq y u).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))) (by positivity)
      _ = _ := by rw [hr]; ring
  have hs := sum_le_sum (s := univ) (fun u _ => aux u)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, w.p_sum, w.q_sum, mul_one, mul_one] at hs
  have ht : (↑(4 * B * D ^ i : ℕ) : ℝ) ≤ ∑ u, (⌊(r : ℝ) * w.p y u⌋₊ : ℝ) := by
    push_cast
    unfold a at hs hr
    nlinarith
  exact_mod_cast ht

/- Use unbounded indices for cardinality and containment. Only the indices
in the finitely many sample and reserve sets need to be drawn. -/
abbrev Slot (n : ℕ) := ℕ × (Σ _ : Word n, ℕ)

private def block (s : Finset ℕ) (r : ℕ) (y : Word n) : Finset (Slot n) :=
  s ×ˢ (univ.sigma fun u => range ⌊(r : ℝ) * w.p y u⌋₊)

private theorem mem_block {s : Finset ℕ} {r : ℕ} {y : Word n} {a : Slot n} :
    a ∈ w.block s r y ↔ a.1 ∈ s ∧ a.2.2 < ⌊(r : ℝ) * w.p y a.2.1⌋₊ := by
  simp [block]

private theorem block_subset {s t : Finset ℕ} {r r' : ℕ} {x y : Word n}
    (hs : s ⊆ t) (hr : r * D ^ rho x y ≤ r') :
    w.block s r x ⊆ w.block t r' y := by
  intro a ha
  obtain ⟨ha, hk⟩ := w.mem_block.mp ha
  refine w.mem_block.mpr ⟨hs ha, hk.trans_le (Nat.floor_mono ?_)⟩
  refine (mul_le_mul_of_nonneg_left (w.p_ratio x y _) (Nat.cast_nonneg r)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (w.p_nonneg _ _)

private def near (i : ℕ) := Icc (i - 1) (i + 1)

private theorem near_bound (hC : 48 * B * D ^ 2 ≤ C) (i t : ℕ) (y : Word n) :
    #(w.block (near i) (16 * B * D ^ 2 * t) y) ≤ C * t := by
  simp only [block, card_product, card_sigma, card_range, near, Nat.card_Icc]
  refine (Nat.mul_le_mul (show i+1+1-(i-1) ≤ 3 by omega) (w.floor_sum_le y _)).trans ?_
  convert Nat.mul_le_mul_right t hC using 1; ring

private def sample (i : ℕ) := w.block {i} (16 * B * D ^ i)
private def reserve (n D C i : ℕ) : Finset (Slot n) :=
  {i} ×ˢ (({fun _ => false} : Finset (Word n)).sigma fun _ => range (C*D^i))

def pool (C : ℕ) : Finset (Slot n) :=
  (range (L+1)).biUnion fun i => univ.biUnion (w.sample i) ∪ reserve n D C i

/-- The three windows use successively larger initial segments at each center. -/
def windows (hD : 1 ≤ D) (hL : D ^ L ≤ n) (hC : 48 * B * D ^ 2 ≤ C) :
    Windows ↥(w.pool C) n L D B C ξ := by
  let cut := Finset.subtype (· ∈ w.pool C)
  have narrow (s) : #(cut s) ≤ #s := by rw [card_subtype]; exact card_filter_le _ _
  have inc (i) (hi : i ≤ L) : univ.biUnion (w.sample i) ∪ reserve n D C i ⊆ w.pool C :=
    subset_biUnion_of_mem (fun j => univ.biUnion (w.sample j) ∪ reserve n D C j)
      (mem_range.mpr (Nat.lt_succ_of_le hi))
  have keep {s : Finset (Slot n)} (hs : s ⊆ w.pool C) : #(cut s) = #s := by
    rw [card_subtype, filter_true_of_mem (fun a ha => hs ha)]
  refine {
    level := fun a => a.val.1
    ell := w.ell
    F := fun i y => cut (w.sample i y)
    J := fun i y => cut (w.block (near i) (16 * B * D ^ 2 * D ^ i) y)
    G := fun i y => cut (w.block (near i) (16 * B * D ^ 2 * (D ^ i * D ^ i)) y ∪ reserve n D C i)
    ell_le := fun y => Nat.find_min' _ (w.eff_top y)
    ell_step := ?_
    ell_tail := ?_
    F_level := fun h => mem_singleton.mp (w.mem_block.mp (mem_subtype.mp h)).1
    F_card := ?_
    J_card := fun i y => (narrow _).trans (w.near_bound hC i _ y)
    G_level := ?_
    G_lower := ?_
    G_card := ?_
    F_subset_J := ?_
    J_subset_G := ?_
    J_overlap := ?_ }
  · intro x y h
    apply Nat.find_min' (w.has_level x)
    refine (w.eff_step x y h).trans ((mul_le_mul_of_nonneg_left (w.ell_spec y) (by positivity)).trans ?_)
    rw [pow_succ]; exact le_of_eq (by ring)
  · intro i hi
    refine (mass_mono ?_).trans (w.eff_tail i hi)
    exact fun y hy => mem_filter.mpr ⟨mem_univ _,
      lt_of_not_ge (Nat.find_min (w.has_level y) (mem_filter.mp hy).2)⟩
  · intro i hi y hy
    have hs : w.sample i y ⊆ w.pool C :=
      (subset_biUnion_of_mem (w.sample i) (mem_univ y)).trans (subset_union_left.trans (inc i hi))
    rw [keep hs]
    simpa [sample, block] using w.floor_sum_lower hD i y hy
  · intro i y a h
    rcases mem_union.mp (mem_subtype.mp h) with h | h
    · have := mem_Icc.mp (w.mem_block.mp h).1
      omega
    · have he : a.val.1 = i := mem_singleton.mp (mem_product.mp h).1
      omega
  · intro i hi y
    refine le_trans ?_ (card_le_card (subtype_mono subset_union_right))
    rw [keep (subset_union_right.trans (inc i hi))]
    simp [reserve]
  · intro i hi y
    refine (narrow _).trans ((card_union_le _ _).trans ?_)
    rw [mul_add, mul_one, mul_assoc C]
    exact Nat.add_le_add (w.near_bound hC i _ y) (by simp [reserve])
  · intro i j x y h hij hji
    refine subtype_mono (w.block_subset (singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega,hji⟩)) ?_)
    rw [mul_assoc, ← pow_add, mul_assoc (16 * B), ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (by omega))
  · intro i x y h
    refine subtype_mono ((w.block_subset (Subset.refl _) ?_).trans subset_union_left)
    rw [← mul_assoc (16 * B * D ^ 2)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD h)
  · intro i hi a
    let s := univ.filter fun y => a ∈ cut (w.block (near i) (16 * B * D ^ 2 * D ^ i) y)
    have small (y : Word n) (hy : y ∈ s) :
        (13 / 5 : ℝ) ^ n ≤ 4 ^ (n - hammingDist a.val.2.1 y) := by
      rw [hammingDist_comm]
      apply w.light
      have hk := (w.mem_block.mp (mem_subtype.mp (mem_filter.mp hy).2)).2
      refine (Nat.floor_pos.mp ((Nat.zero_le _).trans_lt hk)).trans ?_
      have ht := Nat.mul_le_mul_left (16 * B * D ^ 2) ((Nat.pow_le_pow_right hD hi).trans hL)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (w.p_nonneg _ _)
    have count := (card_nsmul_le_sum s _ _ small).trans
      (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    rw [nsmul_eq_mul, sum_weight] at count
    rw [mass, card_word, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (13 / 5 : ℝ) ^ n by positivity)
    rw [← mul_pow (25 / 26 : ℝ), ← mul_pow]
    norm_num at count ⊢
    exact count

end ClockData
end
end DenseCube
