/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Switching
public import Spanning.Scale
public import Spanning.Product

@[expose] public section

/-!
Independent labels, column coverage and matching from §§8–10 of Howe, Huffman, Kohlmeyer
and Kruer, *Spanning hypercubes in graphs of high minimum degree*.
-/

namespace DenseCube
open Finset Equiv
open scoped Classical BigOperators
noncomputable section

section
variable {W A : Type} [Fintype W] [DecidableEq W]
variable {S : Finset W} {L : W → Finset W} {ε : ℝ} {wt : Perm W → ℝ}

/-- The cost of prescribing one label, depending on whether x is exceptional. -/
def rate (S : Finset W) (L : W → Finset W) (ε : ℝ) (x : W) : ℝ :=
  if x ∈ S then 2 / #(L x) else 1 / ((1 - 4 * ε) * Fintype.card W)

theorem rate_nonneg (h4 : 4 * ε < 1) (S : Finset W) (L : W → Finset W) (x : W) :
    0 ≤ rate S L ε x := by
  have := sub_pos.mpr h4
  unfold rate
  split <;> positivity

/-- The score in (13), testing the support against U with the samples V held fixed. -/
def score (R : W → W → Prop) (B : W → Finset W) (y : W)
    (F : Finset A) (V : A → W) (γ q : ℝ) (U : Finset W) : ℝ :=
  min 1 (γ * 𝔼 f : W → W, if mass (support R B f y ∩ U) < q ∧
    ∀ u ∈ F, V u ∈ support R B f y then (1 : ℝ) else 0)

variable {R : W → W → Prop} {B : W → Finset W} {y : W} {F : Finset A}
  {V V' : A → W} {γ q : ℝ} {U : Finset W}

theorem score_nonneg (hγ : 0 ≤ γ) : 0 ≤ score R B y F V γ q U :=
  le_min zero_le_one (mul_nonneg hγ (expect_nonneg fun _ _ => by split <;> simp))

theorem score_congr (h : ∀ a ∈ F, V a = V' a) :
    score R B y F V γ q U = score R B y F V' γ q U := by
  unfold score
  refine congrArg (min 1) (congrArg (γ * ·) (expect_congr rfl ?_))
  intro f _
  have he : (∀ u ∈ F, V u ∈ support R B f y) ↔ ∀ u ∈ F, V' u ∈ support R B f y :=
    forall_congr' fun u => forall_congr' fun hu => by rw [h u hu]
  simp only [he]

variable [Nonempty W]

/-- Remove ordinary positions by switching until only exceptional ones remain. -/
theorem SwitchLaw.assignment_le (hw : SwitchLaw S L ε wt) (he : ExceptionalBound L S wt)
    (h4 : 4 * ε < 1) (T : Finset W) (hT : (#T : ℝ) ≤ ε * Fintype.card W) (g : W → W) :
    prob wt (assignment T g) ≤ ∏ x ∈ T, rate S L ε x := by
  induction T using Finset.eraseInduction with
  | H T ih =>
    by_cases h : T ⊆ S
    · exact (he T h g).trans_eq (prod_congr rfl fun y hy => by simp [rate, h hy])
    obtain ⟨x, hx, hs⟩ := Finset.not_subset.mp h
    have ht := (Nat.cast_le.mpr (card_le_card (erase_subset x T))).trans hT
    have hA := hw.switch _ ht (assignment (T.erase x) g)
      (fun f p heq hf z hz => (heq z hz).trans (hf z hz)) x hs (notMem_erase x T) (g x)
    rw [← mul_prod_erase _ _ hx]
    refine (prob_le hw.nonneg (fun f hf =>
      ⟨fun z hz => hf z (mem_of_mem_erase hz), hf x hx⟩)).trans (hA.trans ?_)
    have hd := mul_pos (sub_pos.mpr h4) (by positivity : (0 : ℝ) < Fintype.card W)
    rw [show rate S L ε x = _ from ite_eq_right hs, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (ih x hx ht) hd.le

/-- Average the agreement of a uniform map with a permutation on T. Its
probability is the same for every permutation, so the common factor cancels. -/
theorem SwitchLaw.compare (hw : SwitchLaw S L ε wt) (he : ExceptionalBound L S wt)
    (h4 : 4 * ε < 1) (T : Finset W) (hT : (#T : ℝ) ≤ ε * Fintype.card W)
    (E : Perm W → Prop) (X : (W → W) → ℝ) (hX : ∀ g, 0 ≤ X g)
    (hmatch : ∀ f, wt f ≠ 0 → E f → ∀ g : W → W, (∀ x ∈ T, f x = g x) → X g = 1) :
    prob wt E ≤ (∏ x ∈ T, (Fintype.card W : ℝ) * rate S L ε x) * 𝔼 g, X g := by
  let m : ℝ := Fintype.card W
  let C := univ.filter E
  let Y (g : W → W) (f : Perm W) : ℝ := if assignment T g f then 1 else 0
  have hY (f : Perm W) : (𝔼 g, Y g f) = m⁻¹ ^ #T := by
    simpa [Y, assignment, m, eq_comm] using (prob_coords_mem (U := fun _ : W => W) T (fun x => {f x}))
  have hm : 0 < m := by unfold m; positivity
  have hr : (∏ x ∈ T, rate S L ε x) = (∏ x ∈ T, m * rate S L ε x) * m⁻¹ ^ #T := by
    rw [prod_mul_distrib, prod_const, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hm.ne', one_pow, one_mul]
  have point (g : W → W) :
      (∑ f ∈ C, wt f * Y g f) ≤ (∏ x ∈ T, rate S L ε x) * X g := by
    simp only [Y, mul_ite, mul_zero, mul_one, ← sum_filter]
    have hs : (∑ f ∈ C with assignment T g f, wt f) ≤ prob wt (assignment T g) * X g := by
      rw [prob, sum_mul]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ C)) fun f _ _ => mul_nonneg (hw.nonneg _) (hX g))
      intro f hf
      obtain ⟨hc,ha⟩ := mem_filter.mp hf
      by_cases hn : wt f = 0
      · simp [hn]
      rw [hmatch f hn (mem_filter.mp hc).2 g ha, mul_one]
    exact hs.trans (mul_le_mul_of_nonneg_right (hw.assignment_le he h4 T hT g) (hX g))
  apply le_of_mul_le_mul_right _ (show 0 < m⁻¹ ^ #T by positivity)
  calc
    _ = 𝔼 g, ∑ f ∈ C, wt f * Y g f := by
      rw [expect_sum_comm, prob, sum_mul]
      exact sum_congr rfl fun f _ => by rw [← mul_expect, hY]
    _ ≤ 𝔼 g, (∏ x ∈ T, rate S L ε x) * X g := expect_le_expect fun g _ => point g
    _ = _ := by rw [← mul_expect, hr, mul_right_comm]

/-- Inequality (14). Each event reads a single row window. The union of
disjoint windows costs the product of their individual factors. -/
theorem SwitchLaw.joint_score (hw : SwitchLaw S L ε wt) (he : ExceptionalBound L S wt)
    (h4 : 4 * ε < 1) (R : W → W → Prop) (B : W → Finset W) (F : W → Finset A)
    (V : A → W) (Γ : W → ℝ) (K k : ℕ)
    (hk : ∀ y, #(B y) ≤ k) (hK : (K : ℝ) * k ≤ ε * Fintype.card W)
    (hrate : ∀ y, (∏ x ∈ B y, (Fintype.card W : ℝ) * rate S L ε x) ≤ Γ y)
    (hfix : ∀ f, wt f ≠ 0 → ∀ y, ∀ u ∈ F y, V u ∈ support R B f y)
    (q : ℝ) (U : Finset W) :
    Joint wt B K (fun y f => mass (support R B f y ∩ U) < q)
      (fun y => score R B y (F y) V (Γ y) q U) := by
  let X (y : W) (g : W → W) : ℝ :=
    if mass (support R B g y ∩ U) < q ∧ ∀ u ∈ F y, V u ∈ support R B g y then 1 else 0
  have hX (y g) : 0 ≤ X y g := by unfold X; split <;> simp
  have hdep (y : W) : DependsOn (U := fun _ : W => W) (B y) (X y) := by
    intro f g h
    unfold X
    simp only [support_local (R := R) h]
  intro T hT ht
  -- Omit rows whose comparison factor times the independent probability is at least one.
  let p y := Γ y * 𝔼 g, X y g
  let J := T.filter fun y => p y < 1
  have hs : J ⊆ T := filter_subset _ _
  have hd : (J : Set W).PairwiseDisjoint B := fun _ hi _ hj ne => ht (hs hi) (hs hj) ne
  have heq : (∏ y ∈ T, min 1 (p y)) = ∏ y ∈ J, p y := by
    unfold J; rw [prod_filter]
    exact prod_congr rfl fun y _ => by simp only [_root_.min_def, ← not_le, ite_not]
  refine le_trans (prob_le hw.nonneg (B := fun f : Perm W =>
    ∀ y ∈ J, mass (support R B f y ∩ U) < q) ?_) (le_trans ?_ heq.ge)
  · exact fun _ hf y hy => hf y (hs hy)
  have ht' := window_card hk hK ((card_le_card hs).trans hT)
  refine (hw.compare he h4 _ ht' _ (fun g => ∏ y ∈ J, X y g)
    (fun g => prod_nonneg fun y _ => hX y g) ?_).trans ?_
  · intro f hf hfJ g hg
    refine prod_eq_one fun y hy => ?_
    rw [← hdep y f g (fun x hx => hg x (mem_biUnion.mpr ⟨y,hy,hx⟩))]
    unfold X
    exact ite_eq_left ⟨hfJ y hy, hfix f hf y⟩
  · unfold p
    rw [prod_biUnion hd, expect_prod_of_disjoint J B X hd (fun y _ => hdep y),
      prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun y _ => prod_nonneg fun x _ =>
        mul_nonneg (by positivity) (rate_nonneg h4 S L x)) (fun y _ => hrate y))
      (prod_nonneg fun y _ => expect_nonneg fun g _ => hX y g)

variable {η : ℝ}

omit [Nonempty W] in
private theorem prob_partition (A P : Perm W → Prop) :
    prob wt (fun f => A f ∧ P f) + prob wt (fun f => A f ∧ ¬ P f) = prob wt A := by
  simp only [prob, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun f _ => by by_cases ha : A f <;> by_cases hp : P f <;> simp [ha, hp]

private theorem SwitchLaw.block (hw : SwitchLaw S L ε wt) (he : 4 * ε ≤ 1/2)
    (hd : Dense η R) (hη : 0 ≤ 1 - 2*η) (v : W) (T : Finset W)
    (A : Perm W → Prop) (ha : ∀ f g : Perm W, (∀ z ∈ T, g z = f z) → A f → A g)
    (U : Finset W) (hs : Disjoint U S) (hu : Disjoint U T)
    (ht : (#(T ∪ U) : ℝ) ≤ ε * Fintype.card W) :
    (1 - 2*η)^#U * prob wt A ≤ prob wt (fun f => A f ∧ ∀ x ∈ U, R (f x) v) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [disjoint_insert_left] at hs hu
    have hle : (#(T ∪ U) : ℝ) ≤ ε * Fintype.card W :=
      le_trans (Nat.cast_le.mpr (card_le_card (union_subset_union_right (subset_insert _ _)))) ht
    rw [card_insert_of_notMem hx, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hs.2 hu.2 hle) hη).trans ?_
    let E (f : Perm W) := A f ∧ ∀ z ∈ U, R (f z) v
    let M := univ.filter fun a => ¬ R a v
    let m := (Fintype.card W : ℝ)
    have hm : 0 < m := by unfold m; positivity
    have hb : prob wt (fun f => E f ∧ ¬ R (f x) v) ≤ 2 * η * prob wt E := calc
      _ ≤ prob wt (fun f => ∃ a ∈ M, E f ∧ f x = a) :=
        prob_le hw.nonneg fun f h => ⟨f x, mem_filter.mpr ⟨mem_univ _,h.2⟩,h.1,rfl⟩
      _ ≤ #M * (prob wt E / ((1 - 4 * ε) * m)) :=
        prob_bounded hw.nonneg M (fun a f => E f ∧ f x = a) fun a _ =>
          hw.switch _ hle E (fun f g h hA => ⟨ha f g (fun z hz => h z (mem_union_left _ hz)) hA.1,
            fun z hz => (h z (mem_union_right _ hz)).symm ▸ hA.2 z hz⟩) x hs.1 (by simp [hx, hu.1]) a
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by linarith) hm), mul_right_comm (2*η)]
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun f _ => hw.nonneg f)
        have hM : (#M : ℝ) ≤ η * m := (div_le_iff₀ hm).mp (hd.2 v)
        nlinarith only [hM, mul_le_mul_of_nonneg_right he ((Nat.cast_nonneg _).trans hM)]
    rw [show (fun f : Perm W => A f ∧ ∀ z ∈ insert x U, R (f z) v) =
        (fun f => E f ∧ R (f x) v) by funext f; simp [E, and_left_comm, and_comm]]
    change (1 - 2*η) * prob wt E ≤ _
    linarith only [hb, prob_partition (wt := wt) E (fun f => R (f x) v)]

/-- Disjoint ordinary balls miss a fixed column with a joint product bound. -/
theorem SwitchLaw.miss (hw : SwitchLaw S L ε wt) (he : 4 * ε ≤ 1/2)
    (hd : Dense η R) (hη : 0 ≤ 1 - 2*η) (v : W) (B : W → Finset W)
    (Z : Finset W) (hz : ∀ y ∈ Z, Disjoint (B y) S)
    (K k : ℕ) (hk : ∀ y, #(B y) ≤ k) (hK : (K : ℝ)*k ≤ ε * Fintype.card W)
    {s : ℝ} (h1 : s ≤ 1) (hs : ∀ y ∈ Z, s ≤ (1 - 2*η)^#(B y)) :
    Joint wt B K (fun y f => v ∉ support R B f y) (fun y => if y ∈ Z then 1 - s else 1) := by
  intro J
  induction J using Finset.induction_on with
  | empty => simp [prob, hw.total]
  | @insert y J hy ih =>
    intro hj hpair
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by exact hy)] at hpair
    rw [prod_insert hy]
    have hprev := ih ((card_le_card (subset_insert _ _)).trans hj) hpair.1
    let A (f : Perm W) := ∀ z ∈ J, v ∉ support R B f z
    split
    · rename_i hZ
      have ht := window_card hk hK hj
      rw [biUnion_insert, union_comm] at ht
      have hu : Disjoint (B y) (J.biUnion B) := (disjoint_biUnion_right _ _ _).mpr hpair.2
      have ha (f g : Perm W) (h : ∀ z ∈ J.biUnion B, g z = f z) (hf : A f) : A g :=
        fun z hz => by
          rw [support_local (f := ⇑g) (g := ⇑f) (fun x hx => h x (mem_biUnion.mpr ⟨z,hz,hx⟩))]
          exact hf z hz
      have hb := hw.block he hd hη v (J.biUnion B) A ha (B y) (hz y hZ) hu ht
      have hp : 0 ≤ prob wt A := sum_nonneg fun f _ => hw.nonneg f
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr h1))
      have hpart := prob_partition (wt := wt) A (fun f => ∀ x ∈ B y, R (f x) v)
      rw [show (fun f : Perm W => ∀ z ∈ insert y J, v ∉ support R B f z) =
        (fun f => A f ∧ ¬∀ x ∈ B y, R (f x) v) by funext f; simp [A, and_comm]]
      change _ ≤ (1 - s) * prob wt A
      linarith [mul_le_mul_of_nonneg_right (hs y hZ) hp]
    · rw [one_mul]
      exact (prob_le hw.nonneg fun _ h z hz => h z (mem_insert_of_mem hz)).trans hprev

end

open Real Scale
variable {W A : Type} [Fintype W] [DecidableEq W]

def rangeTest (R : W → W → Prop) (k Q : ℕ) (d : ℝ) : Finset (Finset W) :=
  (hallTests R k Q).filter fun U => d ≤ 1 - mass U ∧ 1 - mass U ≤ 1 - d

theorem card_rangeTest (R : W → W → Prop) (k Q : ℕ) (d : ℝ) :
    #(rangeTest R k Q d) ≤ Fintype.card W ^ (k*Q) :=
  (card_filter_le _ _).trans (card_hallTests_le _ _ _)

private theorem hit_avg [Nonempty W] {Z : Finset W} {d s Δ : ℝ}
    (hz : 99/100 ≤ mass Z) (hs : 0 ≤ s) (h : d + 2*Δ ≤ (99/100)*s) :
    (∑ y : W, if y ∈ Z then 1-s else 1) / Fintype.card W + 2 * Δ ≤ 1-d := by
  have hit (y : W) : (if y ∈ Z then 1-s else 1) = 1 - (if y ∈ Z then s else 0) := by
    split <;> simp
  simp_rw [hit]
  rw [sum_sub_distrib, sum_const, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, sub_div,
    div_self (by positivity), mul_div_right_comm]
  have := mul_le_mul_of_nonneg_right hz hs
  unfold mass at this
  linarith

set_option maxHeartbeats 500000 in
/-- Avoid deficient rows, missed columns and failed Hall tests simultaneously. -/
theorem matching {D n ℓ : ℕ} (b : Large D n ℓ) {R : Word n → Word n → Prop}
    (hd : Dense (η D) R)
    {S : Finset (Word n)} {L : Word n → Finset (Word n)} {wt : Perm (Word n) → ℝ}
    (hw : SwitchLaw S L ε wt) (he : ExceptionalBound L S wt)
    (Z : Finset (Word n)) (hz : 99/100 ≤ mass Z) (hs : ∀ y ∈ Z, Disjoint (ball y) S)
    (F : Word n → Finset A) (V : A → Word n) (Γ : Word n → ℝ) (hΓ : ∀ y, 0 ≤ Γ y)
    (hrate : ∀ y, (∏ x ∈ ball y, (Fintype.card (Word n) : ℝ) * rate S L ε x) ≤ Γ y)
    (hfix : ∀ f, wt f ≠ 0 → ∀ y, ∀ u ∈ F y, V u ∈ support R ball f y)
    (hrow : ∀ y, score R ball y (F y) V (Γ y) (d n) univ ≤ r n)
    (htest : ∀ U ∈ rangeTest R (n+1) (Q n) (d n),
      (∑ y, score R ball y (F y) V (Γ y) (q n) U) /
        Fintype.card (Word n) + 2 * δ n ≤ 1 - mass U) :
    ∃ f g : Perm (Word n), ∀ y, ∀ x ∈ ball y, R (f x) (g y) := by
  let rows y (f : Perm (Word n)) := mass (support R ball f y) < d n
  let cols v (f : Perm (Word n)) := 1 - d n < eventMass (fun y => v ∉ support R ball f y)
  let tests U (f : Perm (Word n)) := 1 - mass U < mass {y | mass (support R ball f y ∩ U) < q n}
  have h4 : 4*ε < 1 := by norm_num [ε]
  have hne (y : Word n) : (ball y).Nonempty := ⟨y, mem_ball_self y⟩
  have hk1 : 1 ≤ K n := Nat.ceil_pos.mpr (pow_pos b.z_pos 30)
  have hq : q n ≤ d n := by
    rw [Scale.q, Scale.d, exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have js := hw.joint_score he h4 R ball F V Γ (K n) (n+1) card_ball_le b.places hrate hfix
  have hconf (i : Word n) :
      (K n : ℝ) * #{j | i = j ∨ ¬Disjoint (ball i) (ball j)} ≤ δ n * Fintype.card (Word n) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (K n))) b.conflicts
    exact_mod_cast card_meeting_ball_le i
  have hR (y) : prob wt (rows y) ≤ r n := by
    have h := js (d n) univ {y} (by simpa using hk1) (by simp)
    simpa [rows] using h.trans (by simpa using hrow y)
  have hT (U) (hu : U ∈ rangeTest R (n+1) (Q n) (d n)) : prob wt (tests U) ≤ exp (-δ n * K n) := by
    exact (js (q n) U).tail hw.nonneg (fun y => score_nonneg (hΓ y)) (exp_pos _) hconf (htest U hu)
  have hC (v) : prob wt (cols v) ≤ exp (-δ n * K n) := by
    have hr : 1 - 2 * η D ≤ 1 := sub_le_self _ (by unfold η; positivity)
    have h1 := b.reach.trans (pow_le_one₀ b.dense hr)
    have hm := hw.miss (by norm_num [ε]) hd b.dense v ball Z hs (K n) (n+1) card_ball_le b.places
      h1 (fun y _ => b.reach.trans (pow_le_pow_of_le_one b.dense hr (card_ball_le y)))
    have hnn (y : Word n) : 0 ≤ (if y ∈ Z then 1-(z n)⁻¹ else 1) := by split <;> linarith only [h1]
    exact hm.tail hw.nonneg hnn (exp_pos _) hconf (hit_avg hz (inv_pos.mpr b.z_pos).le b.cover)
  have hT' : prob wt (fun f => ∃ U ∈ rangeTest R (n+1) (Q n) (d n), tests U f) ≤
      (Fintype.card (Word n) : ℝ)^((n+1)*Q n)*exp (-δ n * K n) := by
    refine (prob_bounded hw.nonneg _ tests hT).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact_mod_cast card_rangeTest R (n+1) (Q n) (d n)
  have hp := (prob_or hw.nonneg _ _).trans
    (add_le_add ((prob_or hw.nonneg _ _).trans
      (add_le_add (prob_some hw.nonneg rows hR) (prob_some hw.nonneg cols hC))) hT')
  obtain ⟨f,_,hf⟩ := good_of_prob_lt_one hw.total (hp.trans_lt b.total)
  refine ⟨f, exists_perm_of_support_tests R ball f (n+1) (Q n) (d n) (q n) hne card_ball_le (exp_pos _) hq b.trials
    (fun y => le_of_not_gt fun h => hf (.inl (.inl ⟨y,h⟩))) ?_ ?_⟩
  · exact fun v => le_of_not_gt fun h => hf (.inl (.inr ⟨v,h⟩))
  · exact fun U hu h₁ h₂ => le_of_not_gt fun h =>
      hf (.inr ⟨U,mem_filter.mpr ⟨hu,h₁,h₂⟩,h⟩)

end
end DenseCube
