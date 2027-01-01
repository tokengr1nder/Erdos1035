/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Hall
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
The separated moment estimate from §4 of *Spanning hypercubes in graphs of high
minimum degree*. Induct on the remaining number of choices, keeping the
already chosen rows in a finite set. No independence assumption is needed.
-/

namespace DenseCube

open Finset Real

theorem window_card {W : Type*} [Fintype W] {B : W → Finset W} {J : Finset W} [DecidableEq W] {k K : ℕ} {ε : ℝ}
    (hk : ∀ y, #(B y) ≤ k) (hK : (K : ℝ) * k ≤ ε * Fintype.card W) (hj : #J ≤ K) :
    (#(J.biUnion B) : ℝ) ≤ ε * Fintype.card W := by
  refine le_trans ?_ hK
  rw [← Nat.cast_mul, Nat.cast_le]
  exact (card_biUnion_le_card_mul J B k (fun y _ => hk y)).trans (Nat.mul_le_mul_right k hj)

/-- If products on separated sets of at most `K` rows obey the stated upper
bound, the upper tail for the row average is exponentially small. -/
theorem separated_tail {ι Ω I : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq I] [Nonempty ι] [Fintype Ω]
    (wt : Ω → ℝ) (X : ι → Ω → ℝ) (p : ι → ℝ)
    (A : ι → Finset I) (K : ℕ) (Δ : ℝ)
    (hwt : ∀ ω, 0 ≤ wt ω)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i, 0 ≤ p i) (hΔ : 0 < Δ)
    (hdeg : ∀ i, (K : ℝ) * #{j | i = j ∨ ¬ Disjoint (A i) (A j)} ≤ Δ * Fintype.card ι)
    (hjoint : ∀ J : Finset ι, #J ≤ K → (J : Set ι).PairwiseDisjoint A →
      (∑ ω, wt ω * ∏ i ∈ J, X i ω) ≤ ∏ i ∈ J, p i) :
    ∀ E : Finset Ω, (∀ ω ∈ E, (∑ i, p i) / Fintype.card ι + 2 * Δ ≤
        (∑ i, X i ω) / Fintype.card ι) → (∑ ω ∈ E, wt ω) ≤ exp (-Δ * K) := by
  classical
  let m : ℝ := Fintype.card ι
  let P := ∑ i, p i
  let L := P + Δ * m
  intro E he
  obtain hE | hE := E.eq_empty_or_nonempty
  · rw [hE, sum_empty]; exact (exp_pos _).le
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hP : 0 ≤ P := sum_nonneg (fun i _ => hp i)
  have hL : 0 < L := add_pos_of_nonneg_of_pos hP (mul_pos hΔ hm)
  have htail (ω) (hω : ω ∈ E) : L + Δ * m ≤ ∑ i, X i ω := by
    have ht := (le_div_iff₀ hm).mp (he ω hω)
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at ht
    unfold L
    linear_combination ht
  have hLm : L ≤ m := by
    obtain ⟨ω,hω⟩ := hE
    refine (le_add_of_nonneg_right (mul_pos hΔ hm).le).trans ((htail ω hω).trans ?_)
    simpa [m] using sum_le_sum (s := univ) (fun i _ => (hX i ω).2)
  have moment (k : ℕ) (J : Finset ι) (hk : #J + k ≤ K)
      (hJ : (J : Set ι).PairwiseDisjoint A) :
      L ^ k * (∑ ω ∈ E, (∏ i ∈ J, X i ω) * wt ω) ≤ P ^ k * ∏ i ∈ J, p i := by
    induction k generalizing J with
    | zero =>
      simp only [pow_zero, one_mul]
      simp_rw [mul_comm _ (wt _)]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun ω _ _ =>
        mul_nonneg (hwt ω) (prod_nonneg fun i _ => (hX i ω).1))).trans (hjoint J (by omega) hJ)
    | succ k ih =>
      let R (i j) := i = j ∨ ¬ Disjoint (A i) (A j)
      let B := J.biUnion fun i => univ.filter (R i)
      let F := univ \ B
      have hB : (#B : ℝ) ≤ Δ * m := by
        obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => #(univ.filter (R i))) univ_nonempty
        exact window_card (B := fun j => univ.filter (R j)) (fun j => hi j (mem_univ _))
          (hdeg i) (show #J ≤ K by omega)
      have hfree (ω) (hn : ω ∈ E) : L ≤ ∑ i ∈ F, X i ω := by
        have hbad : (∑ i ∈ B, X i ω) ≤ Δ * m :=
          (sum_le_sum (s := B) (fun i _ => (hX i ω).2)).trans (by simpa using hB)
        have he : (∑ i ∈ F, X i ω) + (∑ i ∈ B, X i ω) = ∑ i, X i ω :=
          sum_sdiff (subset_univ B)
        linear_combination htail ω hn + hbad - he
      let Z := fun ω => (∏ i ∈ J, X i ω) * wt ω
      have step (i) (hi : i ∈ F) :
          L ^ k * (∑ ω ∈ E, X i ω * Z ω) ≤ p i * (P ^ k * ∏ j ∈ J, p j) := by
        have hsep (j) (hj : j ∈ J) : ¬R j i := fun h =>
          (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ i, h⟩⟩)
        have hn : i ∉ J := fun h => hsep i h (.inl rfl)
        have hpair : (↑(insert i J) : Set ι).PairwiseDisjoint A := by
          rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by exact hn)]
          exact ⟨hJ, fun j hj => (of_not_not fun h => hsep j hj (.inr h)).symm⟩
        have hi' := ih (insert i J) (by rw [card_insert_of_notMem hn]; omega) hpair
        rw [mul_left_comm (p i)]
        simpa only [prod_insert hn, mul_assoc, Z] using hi'
      calc
        _ = L ^ k * ∑ ω ∈ E, L * Z ω := by rw [pow_succ, ← mul_sum, mul_assoc]
        _ ≤ L ^ k * ∑ ω ∈ E, (∑ i ∈ F, X i ω) * Z ω := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL.le _)
          apply sum_le_sum
          intro ω hn
          exact mul_le_mul_of_nonneg_right (hfree ω hn)
            (mul_nonneg (prod_nonneg fun i _ => (hX i ω).1) (hwt ω))
        _ = ∑ i ∈ F, L ^ k * ∑ ω ∈ E, X i ω * Z ω := by
          simp_rw [sum_mul]
          rw [sum_comm, mul_sum]
        _ ≤ ∑ i ∈ F, p i * (P ^ k * ∏ j ∈ J, p j) := sum_le_sum step
        _ ≤ _ := by
          rw [← sum_mul, pow_succ, mul_assoc, mul_left_comm (P ^ k)]
          exact mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg hp)
            (mul_nonneg (pow_nonneg hP _) (prod_nonneg fun i _ => hp i))
  have hfinal : L ^ K * (∑ ω ∈ E, wt ω) ≤ P ^ K := by
    simpa using moment K ∅ (by simp) (by simp)
  have hratio : P ≤ L * exp (-Δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (-Δ)) hL.le)
    have ht := mul_le_mul_of_nonneg_left hLm hΔ.le
    unfold L at ht ⊢
    linear_combination ht
  apply le_of_mul_le_mul_left _ (pow_pos hL K)
  rw [mul_comm (-Δ), exp_nat_mul, ← mul_pow]
  exact hfinal.trans (pow_le_pow_left₀ hP hratio K)

open scoped Classical BigOperators
noncomputable section

variable {Ω W I : Type} [Fintype Ω] [Fintype W]

def prob (w : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω with A ω, w ω

variable {w : Ω → ℝ} {A B : Ω → Prop}

theorem prob_sum (w : Ω → ℝ) (A : Ω → Prop) :
    prob w A = ∑ ω, w ω * if A ω then 1 else 0 := by
  simp [prob, sum_filter, mul_ite]

theorem prob_le (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, A ω → B ω) : prob w A ≤ prob w B :=
  sum_le_sum_of_subset_of_nonneg
    (fun ω ha => mem_filter.mpr ⟨mem_univ _, h ω (mem_filter.mp ha).2⟩) (fun ω _ _ => hw ω)

theorem prob_or (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) :
    prob w (fun ω => A ω ∨ B ω) ≤ prob w A + prob w B := by
  simp only [prob, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb, hw ω]

theorem prob_any (hw : ∀ ω, 0 ≤ w ω) (s : Finset I) (A : I → Ω → Prop) :
    prob w (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob w (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s hi ih =>
    simp only [exists_mem_insert, sum_insert hi]
    exact (prob_or hw _ _).trans (add_le_add le_rfl ih)

theorem prob_bounded (hw : ∀ ω, 0 ≤ w ω) (s : Finset I) (A : I → Ω → Prop)
    {r : ℝ} (h : ∀ i ∈ s, prob w (A i) ≤ r) :
    prob w (fun ω => ∃ i ∈ s, A i ω) ≤ #s * r :=
  (prob_any hw s A).trans ((s.sum_le_card_nsmul _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem prob_some [Fintype I] (hw : ∀ ω, 0 ≤ w ω) (A : I → Ω → Prop)
    {r : ℝ} (h : ∀ i, prob w (A i) ≤ r) :
    prob w (fun ω => ∃ i, A i ω) ≤ Fintype.card I * r := by
  simpa using prob_bounded hw univ A (fun i _ => h i)

theorem good_of_prob_lt_one (hw1 : ∑ ω, w ω = 1)
    (h : prob w A < 1) : ∃ ω, w ω ≠ 0 ∧ ¬ A ω := by
  by_contra! hn
  exact h.not_ge (by rw [prob, sum_filter_of_ne (fun ω _ => hn ω), hw1])

def uniform (Ω : Type) [Fintype Ω] (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹

theorem uniform_nonneg (ω : Ω) : 0 ≤ uniform Ω ω := by unfold uniform; positivity

theorem uniform_total [Nonempty Ω] : ∑ ω, uniform Ω ω = 1 := by
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem prob_uniform (A : Ω → Prop) [DecidablePred A] :
    prob (uniform Ω) A = 𝔼 ω, if A ω then (1 : ℝ) else 0 := by
  rw [prob, Fintype.expect_eq_sum_div_card, sum_boole, div_eq_mul_inv]
  unfold uniform; rw [sum_const, nsmul_eq_mul]
  congr 3; ext; simp

theorem prob_markov {f : Ω → ℝ} {x t : ℝ} (hx : 0 < x) (hf : ∀ ω, 0 ≤ f ω)
    (h : (𝔼 ω, f ω) ≤ x * t) :
    prob (uniform Ω) (fun ω => x < f ω) ≤ t := by
  rw [prob_uniform, ← mul_le_mul_iff_right₀ hx, mul_expect]
  refine le_trans (expect_le_expect fun ω _ => ?_) h
  split
  · rename_i hω
    simpa using hω.le
  · simpa using hf ω

/-- The same union and Markov bounds work for bad clock rows and for
rows close to failing windows. -/
theorem prob_levels [Nonempty W] {L : ℕ} {ξ τ : ℕ → ℝ}
    (E : Ω → ℕ → Finset W) (hξ : ∀ i ≤ L, 0 < ξ i)
    (h : ∀ i ≤ L, ∀ y, prob (uniform Ω) (fun ω => y ∈ E ω i) ≤ ξ i * τ i) :
    prob (uniform Ω) (fun ω => ¬ ∀ i ≤ L, mass (E ω i) ≤ ξ i) ≤ ∑ i ∈ range (L+1), τ i := by
  refine (prob_le uniform_nonneg ?_).trans ((prob_any uniform_nonneg (range (L+1))
    (fun i ω => ξ i < mass (E ω i))).trans (sum_le_sum ?_))
  · intro ω hω
    push Not at hω
    obtain ⟨i,hi,hb⟩ := hω
    exact ⟨i, mem_range.mpr (by omega), hb⟩
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  refine prob_markov (hξ i hl) (fun _ => by unfold mass; positivity) ?_
  simp_rw [mass_expect]
  rw [expect_comm]
  refine expect_le univ_nonempty fun y _ => ?_
  simpa only [prob_uniform] using h i hl y

/-- Joint probability bounds for pairwise disjoint windows. -/
def Joint [DecidableEq I] (w : Ω → ℝ) (B : W → Finset I) (K : ℕ)
    (A : W → Ω → Prop) (p : W → ℝ) : Prop :=
  ∀ J : Finset W, #J ≤ K → (J : Set W).PairwiseDisjoint B →
    prob w (fun ω => ∀ i ∈ J, A i ω) ≤ ∏ i ∈ J, p i

theorem Joint.tail [DecidableEq W] [Nonempty W] [DecidableEq I] {B : W → Finset I} {K : ℕ}
    {A : W → Ω → Prop} {p : W → ℝ} {Δ t : ℝ}
    (h : Joint w B K A p) (hw : ∀ ω, 0 ≤ w ω)
    (hp : ∀ i, 0 ≤ p i) (hd : 0 < Δ)
    (hc : ∀ i, (K : ℝ) * #{j | i = j ∨ ¬ Disjoint (B i) (B j)} ≤ Δ * Fintype.card W)
    (ht : (∑ i, p i) / Fintype.card W + 2 * Δ ≤ t) :
    prob w (fun ω => t < mass {i | A i ω}) ≤ exp (-Δ * K) := by
  let X (i : W) (ω : Ω) : ℝ := if A i ω then 1 else 0
  have hj (J : Finset W) (hj : #J ≤ K)
      (hdj : (J : Set W).PairwiseDisjoint B) :
      (∑ ω, w ω * ∏ i ∈ J, X i ω) ≤ ∏ i ∈ J, p i := by
    refine le_trans (le_of_eq ?_) (h J hj hdj)
    rw [prob_sum]
    simp [X, prod_boole]
  have hX (i : W) (ω : Ω) : X i ω ∈ Set.Icc (0:ℝ) 1 := by unfold X; split <;> simp
  refine separated_tail w X p B K Δ hw hX hp hd hc hj _ ?_
  intro ω ha
  simpa only [X, sum_boole, mass] using ht.trans (mem_filter.mp ha).2.le

end
end DenseCube
