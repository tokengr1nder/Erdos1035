/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Hall
public import Spanning.Product
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Nested column reservoirs for §6 of *Spanning hypercubes in graphs of high
minimum degree*. At each step one score controls the loss of columns and
the bad tuples at all levels.
-/

namespace DenseCube
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {W A : Type} [Fintype W]

/-- Labels adjacent to all sampled columns in the window. -/
def common (R : W → W → Prop) (T : Finset A) (v : A → W) : Finset W :=
  {x | ∀ a ∈ T, R x (v a)}

@[simp] theorem mem_common {R : W → W → Prop} {T : Finset A} {v : A → W} {x : W} :
    x ∈ common R T v ↔ ∀ a ∈ T, R x (v a) := by simp [common]

def weakTuple (R : W → W → Prop) (S : Finset W) (D j : ℕ) {m : ℕ} (u : Fin m → W) : Prop :=
  mass (common R univ u) < exp (-(D : ℝ)^j) ∧ ∀ k, u k ∈ S

def weakRate (R : W → W → Prop) (S : Finset W) (D C j : ℕ) : ℝ :=
  𝔼 u : Fin (C * D^j) → W, if weakTuple R S D j u then (1 : ℝ) else 0

structure Reservoir (R : W → W → Prop) (L D C P : ℕ) where
  S : ℕ → Finset W
  anti : Antitone S
  large : ∀ i, 1 ≤ (2 : ℝ)^i * mass (S i)
  small : ∀ i j, j ≤ L →
    weakRate R (S i) D C j ≤ exp (-(P : ℝ) * i * D^j / 2)

namespace Reservoir

variable [Nonempty W] {R : W → W → Prop} {L D C P : ℕ} {η : ℝ}

private def trim (R : W → W → Prop) (S : Finset W) (a : Fin P → W) : Finset W :=
  S.filter fun y => ∀ k, R (a k) y

private lemma all_prob (T : Finset W) (P : ℕ) :
    (𝔼 a : Fin P → W, if ∀ k, a k ∈ T then (1 : ℝ) else 0) = mass T ^ P := by
  have h := prob_coords_mem (U := fun _ : Fin P => W) univ (fun _ => T)
  simpa [mass, div_pow] using h

private lemma retained (hd : ∀ y, mass {x | ¬R x y} ≤ η) (hη : η ≤ 1)
    (S : Finset W) (P : ℕ) :
    (1 - η)^P * mass S ≤ 𝔼 a : Fin P → W, mass (trim R S a) := by
  simp_rw [mass_expect]
  rw [mul_expect, expect_comm]
  refine expect_le_expect fun y _ => ?_
  by_cases hy : y ∈ S
  · let T : Finset W := {x | R x y}
    have ht : 1 - η ≤ mass T := by
      have hm : ({x | ¬R x y} : Finset W) = Tᶜ := by ext; simp [T]
      have h := hd y
      rw [hm, mass_compl] at h
      exact sub_le_comm.mp h
    simpa [trim,hy,T] using
      (pow_le_pow_left₀ (sub_nonneg.mpr hη) ht P).trans_eq (all_prob T P).symm
  · simp [trim, hy]

private lemma rate_drop (R : W → W → Prop) (S : Finset W) (D C j P : ℕ) :
    (𝔼 a : Fin P → W, weakRate R (trim R S a) D C j) ≤
      exp (-(P : ℝ) * D^j) * weakRate R S D C j := by
  unfold weakRate
  rw [expect_comm, mul_expect]
  refine expect_le_expect fun u _ => ?_
  have he (a : Fin P → W) : weakTuple R (trim R S a) D j u ↔
      weakTuple R S D j u ∧ ∀ k, a k ∈ common R univ u := by
    simp only [weakTuple, trim, mem_common, mem_filter, mem_univ, forall_const]
    exact ⟨fun h => ⟨⟨h.1, fun i => (h.2 i).1⟩, fun k i => (h.2 i).2 k⟩,
      fun h => ⟨h.1.1, fun i => ⟨h.1.2 i, fun k => h.2 k i⟩⟩⟩
  by_cases hu : weakTuple R S D j u
  · have h := (all_prob _ P).trans_le (pow_le_pow_left₀ (by unfold mass; positivity) hu.1.le P)
    simpa [he, hu, ← exp_nat_mul, mul_neg, neg_mul] using h
  · simp [he, hu]

end Reservoir

open Reservoir
variable [Nonempty W] {R : W → W → Prop} {L D C P : ℕ} {η : ℝ}

/-- Control all levels, even past ones, by the same summable penalty.
The expected retained mass pays the penalties and still leaves half. -/
theorem exists_reservoir (hd : ∀ y, mass {x | ¬R x y} ≤ η) (hη : η ≤ 1)
    (hPη : P * η ≤ 1 / 4) (C : ℕ)
    (hcost : (∑ j ∈ range (L+1), exp (-(P : ℝ) * D^j / 2)) ≤ 1/4) :
    Nonempty (Reservoir R L D C P) := by
  have hkeep : 3 / 4 ≤ (1 - η)^P := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (a := -η) (by linarith) P)
    linarith
  let bound (i j : ℕ) := exp (-(P : ℝ) * i * D^j / 2)
  let Stage (i : ℕ) := {S : Finset W // 1 ≤ (2 : ℝ)^i * mass S ∧
    ∀ j ≤ L, weakRate R S D C j ≤ bound i j}
  let start : Stage 0 := by
    refine ⟨univ, by simp [mass, Fintype.card_ne_zero], fun j _ => ?_⟩
    simp only [bound, Nat.cast_zero, mul_zero, zero_mul, zero_div, exp_zero]
    exact expect_le univ_nonempty fun u _ => by split <;> simp
  have step (i) (S : Stage i) : ∃ T : Stage (i+1), T.val ⊆ S.val := by
    have hs : 0 < mass S.val :=
      pos_of_mul_pos_right (zero_lt_one.trans_le S.property.1) (by positivity)
    let cost (a : Fin P → W) (j : ℕ) := weakRate R (trim R S.val a) D C j / bound (i+1) j
    have hc (a j) : 0 ≤ cost a j :=
      div_nonneg (expect_nonneg fun u _ => by split <;> simp) (exp_pos _).le
    have havg : (𝔼 a, ∑ j ∈ range (L+1), cost a j) ≤ 1/4 := by
      rw [expect_sum_comm]
      refine le_trans (sum_le_sum ?_) hcost
      intro j hj
      have h := S.property.2 j (Nat.le_of_lt_succ (mem_range.mp hj))
      unfold cost
      rw [← expect_div, div_le_iff₀ (exp_pos _)]
      refine (rate_drop _ _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
      unfold bound
      rw [← exp_add, ← exp_add, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    have hm : mass S.val / 2 ≤ 𝔼 a : Fin P → W,
        (mass (trim R S.val a) - mass S.val * ∑ j ∈ range (L+1), cost a j) := by
      rw [expect_sub_distrib, ← mul_expect]
      linarith only [(mul_le_mul_of_nonneg_right hkeep hs.le).trans (retained hd hη S.val P),
        mul_le_mul_of_nonneg_left havg hs.le]
    obtain ⟨a, _, ha⟩ := exists_le_of_le_expect univ_nonempty hm
    have hsub : trim R S.val a ⊆ S.val := filter_subset _ _
    refine ⟨⟨trim R S.val a, ?_, ?_⟩, hsub⟩
    · rw [pow_succ, mul_assoc]
      refine S.property.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change mass S.val ≤ 2 * mass (trim R S.val a)
      linarith only [ha, mul_nonneg hs.le (sum_nonneg (s := range (L+1)) fun j _ => hc a j)]
    · intro j hj
      apply (div_le_one (exp_pos _)).mp
      refine (single_le_sum (fun k _ => hc a k) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
      apply le_of_mul_le_mul_left _ hs
      linarith only [ha, hs, mass_mono hsub]
  choose nextSet hsub using step
  let f : ∀ i, Stage i := Nat.rec start nextSet
  exact ⟨⟨fun i => (f i).val, antitone_nat_of_succ_le (fun i => hsub i (f i)),
    fun i => (f i).property.1, fun i => (f i).property.2⟩⟩

namespace Reservoir

variable (r : Reservoir R L D C P)

omit [Nonempty W] in
@[instance] theorem nonempty (i : ℕ) : Nonempty ↥(r.S i) := by
  by_contra! hn
  have h := r.large i
  norm_num [mass, ← Fintype.card_coe] at h

variable [DecidableEq W]

omit [Nonempty W] in
/-- The cost of restricting a single uniform column to its reservoir. -/
theorem hit_le (i : ℕ) (T : Finset W) :
    (𝔼 x : ↥(r.S i), if x.val ∈ T then (1 : ℝ) else 0) ≤ (2 : ℝ)^i * mass T := by
  have hcount : #{x : ↥(r.S i) | x.val ∈ T} ≤ #T :=
    card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2)
      Subtype.val_injective.injOn
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ (by positivity :
    0 < (Fintype.card ↥(r.S i) : ℝ)), Fintype.card_coe]
  calc
    _ ≤ (#T : ℝ) := Nat.cast_le.mpr hcount
    _ ≤ #T * ((2 : ℝ)^i * mass (r.S i)) :=
      le_mul_of_one_le_right (by positivity) (r.large i)
    _ = _ := by unfold mass; ring

/-- Independent samples, one from the appropriate reservoir for each index. -/
abbrev Samples (level : A → ℕ) := (a : A) → ↥(r.S (level a))

variable [Fintype A] [DecidableEq A]

omit [Nonempty W] in
/-- A uniform bound on each coordinate multiplies over distinct slots. -/
theorem all_le (level : A → ℕ) {I : Type} [Fintype I] [DecidableEq I] (G : Finset I) (a : I → A)
    (ha : Function.Injective a) (Y : I → Finset W) {p : ℝ}
    (h : ∀ k ∈ G, (2 : ℝ)^level (a k) * mass (Y k) ≤ p) :
    (𝔼 ω : r.Samples level, if ∀ k ∈ G, (ω (a k)).val ∈ Y k then (1 : ℝ) else 0) ≤ p^#G := by
  have he := expect_prod_coord (U := fun x => ↥(r.S (level x))) G a ha
    (fun k v => if v.val ∈ Y k then (1 : ℝ) else 0)
  rw [← prod_const]
  refine le_trans (le_of_eq (expect_congr rfl fun ω _ => ?_)) (he.trans_le ?_)
  · simp [prod_boole]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by split <;> simp)
    fun k hk => (r.hit_le _ _).trans (h k hk)

/-- The mixed sample bound for a window padded to full size. A weak tuple
is supported on the preceding reservoir. The product of the individual
density bounds controls the price of changing the measure. -/
theorem mixed (level : A → ℕ) (T : Finset A) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L)
    (hcard : #T = C * D^j) (hl : ∀ a ∈ T, level a ≤ j+1 ∧ j ≤ level a+1) :
    (𝔼 ω : r.Samples level, if mass (common R T (fun a => (ω a).val)) < exp (-(D : ℝ)^j)
        then (1 : ℝ) else 0) ≤
      ((2 : ℝ)^(j+1))^(C * D^j) * exp (-(P : ℝ) * (↑j-1) * D^j / 2) := by
  let m := C * D^j
  let e : Fin m ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let a (k : Fin m) := (e k).val
  let f (ω : r.Samples level) (k : Fin m) := (ω (a k)).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have hb (k) : level (a k) ≤ j+1 := (hl _ (e k).property).1
  have hsub (ω) (k) : f ω k ∈ r.S (j-1) := by
    have hk : j ≤ level (a k) + 1 := (hl _ (e k).property).2
    exact r.anti (show j-1 ≤ level (a k) by omega) (ω (a k)).property
  have he (ω) : common R T (fun x => (ω x).val) = common R univ (f ω) := by
    ext x
    simpa [f, a, Subtype.forall] using
      (e.forall_congr_right (q := fun z : ↥T => R x (ω z).val)).symm
  let bad := univ.filter (weakTuple R (r.S (j-1)) D j (m := m))
  calc
    _ = 𝔼 ω, ∑ u ∈ bad, if f ω = u then (1 : ℝ) else 0 := by
      simp [bad, weakTuple, hsub, he]
    _ ≤ (#bad : ℝ) * ((2 : ℝ)^(j+1) / Fintype.card W)^m := by
      rw [expect_sum_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun u _ => ?_
      have hu := r.all_le level univ a ha (fun k => {u k})
        (p := (2 : ℝ)^(j+1) / Fintype.card W) (by
          intro k _
          rw [mass, card_singleton, Nat.cast_one, ← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hb k)) (by positivity))
      simpa [f, funext_iff] using hu
    _ = ((2 : ℝ)^(j+1))^m * weakRate R (r.S (j-1)) D C j := by
      rw [weakRate, Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, div_pow, ← mul_div_assoc, mul_comm (#bad : ℝ), mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [Nat.cast_sub hj] using r.small (j-1) j hjL

end Reservoir
end
end DenseCube
