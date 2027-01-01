/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Comparison
public import Spanning.Reservoir
public import Spanning.Windows

@[expose] public section

/-!
Scores and concentration in §9 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree*. Two blocks suffice
at all levels when summing the positive levels with a linear bound in α.
-/

namespace DenseCube
open Finset Real
open scoped Classical BigOperators
noncomputable section

namespace Reservoir
variable {W A : Type} [Fintype W] [Nonempty W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {L D C P : ℕ} {R : W → W → Prop} (r : Reservoir R L D C P) (level : A → ℕ)

private def cost (Y : (W → W) → Finset W) (γ q : ℝ) (G : Finset A) (ω : r.Samples level) :=
  γ * 𝔼 f, if mass (Y f) < q ∧ ∀ a ∈ G, (ω a).val ∈ Y f then (1 : ℝ) else 0

omit [Nonempty W] in
private theorem restrict_score (B : W → Finset W) (y : W) {γ : ℝ} (hγ : 0 ≤ γ)
    (q : ℝ) (U : Finset W) {F G : Finset A} (hG : G ⊆ F) (ω : r.Samples level)
    (h : ∀ a ∈ G, (ω a).val ∈ U) :
    score R B y F (fun a => (ω a).val) γ q U ≤
      r.cost level (fun f => support R B f y ∩ U) γ q G ω := by
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (expect_le_expect ?_) hγ)
  intro f _
  split
  · rename_i he
    exact (ite_eq_left ⟨he.1, fun a ha => mem_inter.mpr ⟨he.2 a (hG ha), h a ha⟩⟩).ge
  · split <;> simp

/-- Average over samples first. Every coordinate of G must land in the small set. -/
private theorem cost_le (G : Finset A) (i : ℕ) (Y : (W → W) → Finset W)
    {γ q : ℝ} (hD : 2 ≤ D) (hi : ∀ a ∈ G, level a = i) (hγ : 0 ≤ γ) (hq : 0 ≤ q) :
    (𝔼 ω, r.cost level Y γ q G ω) ≤ γ * ((D : ℝ)^i * q)^#G := by
  unfold cost
  rw [← mul_expect, expect_comm]
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty ?_) hγ
  intro f _
  by_cases hf : mass (Y f) < q
  swap
  · simp [hf]
    positivity
  simp only [hf, true_and]
  refine r.all_le level G id Function.injective_id (fun _ => Y f) ?_
  intro a ha
  refine mul_le_mul ?_ hf.le (by unfold mass; positivity) (by positivity)
  simp only [id_eq]
  rw [hi a ha]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD) _

/-- One union bound for missed test blocks and for the column counts. -/
def hit (U : Finset W) (G : Finset A) (ω : r.Samples level) : ℝ :=
  if ∃ a ∈ G, (ω a).val ∈ U then 1 else 0

omit [Nonempty W] [Fintype A] [DecidableEq A] in
theorem hit_dep (U : Finset W) (G : Finset A) : DependsOn G (r.hit level U G) := by
  intro ω ω' he
  have h : (∃ a ∈ G, (ω a).val ∈ U) ↔ ∃ a ∈ G, (ω' a).val ∈ U :=
    exists_congr fun a => and_congr_right fun ha => by rw [he a ha]
  simp only [hit, h]

theorem hit_avg (U : Finset W) (G : Finset A) (z : ℝ)
    (hi : ∀ a ∈ G, (2:ℝ)^level a ≤ z) :
    (𝔼 ω, r.hit level U G ω) ≤ (#G : ℝ) * z * mass U := by
  rw [mul_assoc]
  refine le_trans ?_ (prob_bounded uniform_nonneg G
    (fun a (ω : r.Samples level) => (ω a).val ∈ U) ?_)
  · rw [prob_uniform]; exact le_of_eq rfl
  intro a ha
  rw [prob_uniform]
  have h := expect_coord (U := fun a => ↥(r.S (level a))) a
    (fun x => if x.val ∈ U then (1 : ℝ) else 0)
  exact (h.trans_le (r.hit_le _ U)).trans
    (mul_le_mul_of_nonneg_right (hi a ha) (by unfold mass; positivity))

/-- Two disjoint blocks. Both hit the complement or one lies in the intersection. -/
theorem score_test_le (B : W → Finset W) (F : Finset A) (γ : ℝ) (y : W)
    (i s : ℕ) (q : ℝ) (U : Finset W) (hD : 2 ≤ D) (hi : ∀ a ∈ F, level a = i)
    (hs : 2 * s ≤ #F) (hγ : 0 ≤ γ) (hq : 0 ≤ q) :
    (𝔼 ω : r.Samples level, score R B y F (fun a => (ω a).val) γ q U) ≤
      ((s : ℝ) * D^i * (1 - mass U))^2 + γ * (2 * ((D : ℝ)^i * q)^s) := by
  obtain ⟨G,hG,hgs⟩ := exists_subset_card_eq (show s ≤ #F by omega)
  obtain ⟨H,hH',hhs⟩ := exists_subset_card_eq
    (show s ≤ #(F \ G) by rw [card_sdiff_of_subset hG]; omega)
  have hH : H ⊆ F := hH'.trans sdiff_subset
  have hd : Disjoint G H := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hH' hb)).2 ha
  let X := r.hit level Uᶜ
  let Y := r.cost level (fun f => support R B f y ∩ U) γ q
  have hn (T ω) : 0 ≤ X T ω := by unfold X hit; split <;> simp
  have hp (T ω) : 0 ≤ Y T ω := mul_nonneg hγ (expect_nonneg fun _ _ => by split <;> simp)
  have hx (T) (ht : T ⊆ F) (hc : #T = s) :
      (𝔼 ω, X T ω) ≤ (s : ℝ) * D^i * (1 - mass U) := by
    simpa only [hc, mass_compl] using r.hit_avg level Uᶜ T ((D : ℝ)^i)
      (fun a ha => by rw [hi a (ht ha)]; gcongr; exact_mod_cast hD)
  have hy (T) (ht : T ⊆ F) (hc : #T = s) :
      (𝔼 ω, Y T ω) ≤ γ * ((D : ℝ)^i * q)^s := by
    rw [← hc]
    exact r.cost_le level T i _ hD (fun a ha => hi a (ht ha)) hγ hq
  calc
    _ ≤ 𝔼 ω, (X G ω * X H ω + (Y G ω + Y H ω)) := by
      refine expect_le_expect fun ω _ => ?_
      have hnn := mul_nonneg (hn G ω) (hn H ω)
      by_cases hg : ∀ a ∈ G, (ω a).val ∈ U
      · exact le_add_of_nonneg_of_le hnn (le_add_of_le_of_nonneg
          (r.restrict_score level B y hγ q U hG ω hg) (hp H ω))
      by_cases hh : ∀ a ∈ H, (ω a).val ∈ U
      · exact le_add_of_nonneg_of_le hnn (le_add_of_nonneg_of_le (hp G ω)
          (r.restrict_score level B y hγ q U hH ω hh))
      push Not at hg hh
      refine le_add_of_le_of_nonneg ?_ (add_nonneg (hp G ω) (hp H ω))
      simpa [X, hit, hg, hh] using (show score R B y F (fun a => (ω a).val) γ q U ≤ 1 from
        min_le_left _ _)
    _ ≤ _ := by
      rw [expect_add_distrib, expect_mul_of_disjoint hd (r.hit_dep level Uᶜ G)
        (r.hit_dep level Uᶜ H), expect_add_distrib, sq, two_mul, mul_add]
      have hm (T) : 0 ≤ 𝔼 ω, X T ω := expect_nonneg fun ω _ => hn T ω
      exact add_le_add (mul_le_mul (hx G hG hgs) (hx H hH hhs) (hm H)
        ((hm G).trans (hx G hG hgs))) (add_le_add (hy G hG hgs) (hy H hH hhs))

end Reservoir

namespace Windows
open Scale Scale.Large
variable {A : Type} [Fintype A] [DecidableEq A] {n L D : ℕ} {R : Word n → Word n → Prop}
  (w : Windows A n L D (D^4) (D^7) (rareRate D))
  (res : Reservoir R L D (D^7) (D^9)) (b : Large D n L)

def missed (R : Word n → Word n → Prop) (V : A → Word n) (a : Word n) :=
  mass {x | ∃ u ∈ w.J 1 x, ¬ R a (V u)}

def testScore (R : Word n → Word n → Prop) (V : A → Word n)
    (q : ℝ) (i : ℕ) (U : Finset (Word n)) (y : Word n) :=
  score R ball y (w.F i y) V (amplification n D i) q U

def testCap (D i : ℕ) (T U : Finset (Word n)) :=
  mass T * (((if i = 0 then 1 else D^4 * D^i : ℕ) : ℝ) * D^i * (1 - mass U))^2 + 3 * δ n

include b

omit [Fintype A] in
private theorem conflict_bound (i : ℕ) (hi : i ≤ L) (y : Word n) :
    (K n : ℝ) * #{z | y = z ∨ ¬ Disjoint (w.J i y) (w.J i z)} ≤ δ n * Fintype.card (Word n) := by
  rw [← div_le_iff₀ (by positivity), mul_div_assoc]
  refine le_trans ?_ b.conflict
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let hit (a : A) := univ.filter fun z => a ∈ w.J i z
  let near := (w.J i y).biUnion hit
  have hsub : (univ.filter fun z => y = z ∨ ¬ Disjoint (w.J i y) (w.J i z)) ⊆ near ∪ {y} := by
    intro z hz
    rcases (mem_filter.mp hz).2 with h | h
    · exact mem_union_right _ (mem_singleton.mpr h.symm)
    obtain ⟨a, ha, hz⟩ := not_disjoint_iff.mp h
    exact mem_union_left _ (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hz⟩⟩)
  refine (mass_mono hsub).trans ((mass_union_le _ _).trans (add_le_add ?_ (by simp [mass])))
  refine (mass_biUnion_le _ _).trans ((sum_le_sum fun a _ => w.J_overlap i hi a).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (w.J_card i y).trans (Nat.mul_le_mul_left _ (b.level hi))) (by positivity)

include res

/-- Apply the moment bound to row observables determined by their windows. -/
private theorem tail (i : ℕ) (hi : i ≤ L) (X : Word n → res.Samples w.level → ℝ)
    (hX : ∀ y ω, X y ω ∈ Set.Icc (0 : ℝ) 1) (hdep : ∀ y, DependsOn (w.J i y) (X y)) (t : ℝ)
    (ht : (∑ y, 𝔼 ω, X y ω) / Fintype.card (Word n) + 2 * δ n ≤ t) :
    prob (uniform (res.Samples w.level))
      (fun ω => t < (∑ y, X y ω) / Fintype.card (Word n)) ≤ exp (-δ n * K n) := by
  let wt := uniform (res.Samples w.level)
  let p (y) := 𝔼 ω, X y ω
  have hp (y) : 0 ≤ p y := expect_nonneg fun ω _ => (hX y ω).1
  have hj (J : Finset (Word n)) (_ : #J ≤ K n)
      (hd : (J : Set (Word n)).PairwiseDisjoint (w.J i)) :
      (∑ ω, wt ω * ∏ y ∈ J, X y ω) ≤ ∏ y ∈ J, p y := by
    have h := expect_prod_of_disjoint J _ X hd (fun y _ => hdep y)
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum] at h
    exact h.le
  exact separated_tail wt X p (w.J i) (K n) (δ n) uniform_nonneg hX hp (exp_pos _)
    (w.conflict_bound b i hi) hj _ (fun ω hω => ht.trans (mem_filter.mp hω).2.le)

/-- Markov's inequality for a single small-support score. -/
theorem score_small_tail (i : ℕ) (hi : i ≤ L) (y : Word n) (hy : w.ell y ≤ i) :
    prob (uniform (res.Samples w.level)) (fun ω =>
      r n < w.testScore R (fun a => (ω a).val) (d n) i univ y) ≤ r n := by
  refine prob_markov (show 0 < r n from exp_pos _) (fun _ => score_nonneg (exp_pos _).le) ?_
  obtain ⟨G,hG,he⟩ := exists_subset_card_eq (w.F_card i hi y hy)
  rw [← sq]
  refine (expect_le_expect fun ω _ => res.restrict_score w.level ball y
    (γ := amplification n D i) (exp_pos _).le (d n) univ hG ω (fun _ _ => mem_univ _)).trans
    ((res.cost_le w.level G i _ b.hd
      (fun _ ha => w.F_level (hG ha)) (exp_pos _).le (exp_pos _).le).trans ?_)
  rw [he]
  exact b.block i hi le_rfl (Nat.mul_le_mul_right _ (by rw [b.base]; norm_num))

set_option maxHeartbeats 600000 in
/-- The fixed set T may be the eligible rows or a predetermined subset of them.
Retaining its mass gives the coefficient in the level-zero estimate. -/
theorem score_test_tail (i : ℕ) (hi : i ≤ L)
    (T : Finset (Word n)) (he : ∀ y ∈ T, w.ell y ≤ i) (U : Finset (Word n)) :
    prob (uniform (res.Samples w.level)) (fun ω => testCap D i T U <
      (∑ y ∈ T, w.testScore R (fun a => (ω a).val) (q n) i U y) / Fintype.card (Word n)) ≤
      exp (-δ n * K n) := by
  let s := if i = 0 then 1 else D^4 * D^i
  have hs : 2 * s ≤ 4 * D^4 * D^i := by
    unfold s; split
    · subst i; rw [pow_zero, mul_one, b.base]; norm_num
    · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  let M := ((s : ℝ) * D^i * (1 - mass U))^2
  let X (y : Word n) (ω : res.Samples w.level) :=
    if y ∈ T then w.testScore R (fun a => (ω a).val) (q n) i U y else 0
  have hX (y ω) : X y ω ∈ Set.Icc (0 : ℝ) 1 := by
    unfold X
    split
    · exact ⟨score_nonneg (exp_pos _).le, min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hdep (y) : DependsOn (w.J i y) (X y) := by
    intro ω ω' h
    unfold X
    split
    · exact score_congr fun a ha => congrArg Subtype.val
        (h a (w.F_subset_J (by simp) (Nat.le_succ i) (Nat.le_succ i) ha))
    · rfl
  have hmean : (∑ y, 𝔼 ω, X y ω) ≤ (#T : ℝ) * (M + δ n) := calc
    _ ≤ ∑ y, if y ∈ T then M + δ n else 0 := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ T
      · simp only [X, ite_eq_left hy]
        exact (res.score_test_le w.level ball (w.F i y) (amplification n D i) y i s (q n) U b.hd
          (fun _ => w.F_level) (hs.trans (w.F_card i hi y (he y hy))) (exp_pos _).le (exp_pos _).le).trans
          (add_le_add le_rfl (b.test i hi))
      · simp [X, hy]
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have ht : (∑ y, 𝔼 ω, X y ω) / Fintype.card (Word n) + 2 * δ n ≤ mass T * M + 3 * δ n := by
    have hh := div_le_div_of_nonneg_right hmean (by positivity :
      (0 : ℝ) ≤ Fintype.card (Word n))
    rw [mul_div_right_comm, ← mass] at hh
    linarith [mul_le_mul_of_nonneg_right (mass_le_one T) (show 0 ≤ δ n from (exp_pos _).le)]
  have h := w.tail res b i hi X hX hdep _ ht
  simpa only [testCap, X, M, s, ← sum_filter, filter_mem_eq_inter, univ_inter] using h

/-- All positions of heights zero and one use a level-one window. -/
theorem miss_tail (hd : Dense (η D) R) (a : Word n) :
    prob (uniform (res.Samples w.level)) (fun ω => ε / 2 < w.missed R (fun u => (ω u).val) a) ≤
      exp (-δ n * K n) := by
  let T := univ.filter fun v => ¬R a v
  let X (x) := res.hit w.level T (w.J 1 x)
  have hX (x ω) : X x ω ∈ Set.Icc (0:ℝ) 1 := by unfold X Reservoir.hit; split <;> simp
  have hm (x) : (𝔼 ω, X x ω) ≤ ((D^7:ℕ) : ℝ) * D * 4 * η D := by
    refine (res.hit_avg w.level T (w.J 1 x) 4 ?_).trans ?_
    · intro a ha
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (w.G_level (w.J_subset_G (by simp : rho x x ≤ 1) ha)).1).trans_eq (by norm_num)
    have hc : #(w.J 1 x) ≤ D^7 * D := by simpa using w.J_card 1 x
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
      (hd.1 a) (by unfold mass; positivity) (by positivity)
  have h := w.tail res b 1 b.first X hX (fun _ => res.hit_dep w.level T _) (ε / 2) (by
    rw [← Fintype.expect_eq_sum_div_card]
    exact (add_le_add (expect_le univ_nonempty fun x _ => hm x) le_rfl).trans b.miss)
  simpa [X, Reservoir.hit, T, missed, mass] using h

end Windows
end
end DenseCube
