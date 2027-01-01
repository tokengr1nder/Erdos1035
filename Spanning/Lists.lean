/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Heights
public import Spanning.Comparison
public import Spanning.Scale

@[expose] public section

/-! Allowed lists and comparison factors from §8. At heights zero and one
the level-one window covers all nearby samples. A higher position uses
its own window, allowing one extra level in the comparison factor. -/

namespace DenseCube.Heights
open Finset Real Equiv Scale Scale.Large
open scoped Classical
noncomputable section

variable {A : Type} [DecidableEq A] {n L D : ℕ}
  {w : Windows A n L D (D^4) (D^7) (rareRate D)} {R : Word n → Word n → Prop} {V : A → Word n}
  (g : Heights w R V (tailRate D)) (b : Large D n L)

def zeros := univ.filter fun y => g.h y = 0
def exceptional := univ.filter fun x => 2 ≤ g.h x
def allowed (x : Word n) := common R (w.J (max 1 (g.h x)) x) V

private lemma large {x} (hx : x ∈ g.exceptional) :
    exp (-(D : ℝ)^(g.h x)) ≤ mass (g.allowed x) := by
  have h := (mem_filter.mp hx).2
  simpa only [allowed, max_eq_right (show 1 ≤ g.h x by omega)] using g.valid x h

include b

private lemma capacity (x) (hx : x ∈ g.exceptional) :
    2 * #{z ∈ g.exceptional | g.h x ≤ g.h z} ≤ #(g.allowed x) := by
  have hi := (mem_filter.mp hx).2
  have hm : 2 * mass {z ∈ g.exceptional | g.h x ≤ g.h z} ≤ mass (g.allowed x) :=
    (mul_le_mul_of_nonneg_left ((mass_mono (filter_subset_filter _ (subset_univ _))).trans
      (g.tail _ (by omega : 1 ≤ g.h x))) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((tailRate_low b.base _).trans (g.large hx))
  rw [mass, mass, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at hm
  exact_mod_cast hm

omit b in
private lemma disjoint (y) (hy : y ∈ g.zeros) : Disjoint (ball y) g.exceptional := by
  refine disjoint_left.mpr fun x hx he => ?_
  have := g.step x y (rho_le_one (mem_ball_self x) hx)
  have := (mem_filter.mp hy).2
  have := (mem_filter.mp he).2
  omega

private lemma rates (y) :
    (∏ x ∈ ball y, (Fintype.card (Word n) : ℝ) * rate g.exceptional g.allowed ε x) ≤
      amplification n D (g.h y) := by
  let m : ℝ := Fintype.card (Word n)
  let c (x) := m * rate g.exceptional g.allowed ε x
  have hm : 0 < m := by unfold m; positivity
  have hc (x) (hx : x ∉ g.exceptional) : c x = 1 / (1-4*ε) := by
    simp only [c, rate, ite_eq_right hx, m]
    field_simp
  have hprod (a : ℝ) (ha : 1 ≤ a) (h : ∀ x ∈ ball y, c x ≤ a) :
      (∏ x ∈ ball y, c x) ≤ a^(n+1) := calc
    _ ≤ ∏ _x ∈ ball y, a := prod_le_prod₀
      (fun x _ => mul_nonneg hm.le (rate_nonneg (by norm_num [ε]) _ _ _)) h
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ ha (card_ball_le _)
  by_cases hy : g.h y = 0
  · rw [hy]
    have hz := g.disjoint y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    exact (hprod _ (by norm_num [ε]) fun x hx => (hc x (disjoint_left.mp hz hx)).le).trans b.amp_zero
  have he : 1 ≤ exp ((D : ℝ)^(g.h y+1)) := one_le_exp (by positivity)
  refine le_trans (hprod _ (by linarith) ?_) (b.amp_pos (g.h y) (by omega))
  intro x hx
  by_cases hs : x ∈ g.exceptional
  · have hl := g.large hs
    rw [mass, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) hm, one_mul] at hl
    have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ D by rw [b.base]; norm_num)
      (g.step x y (rho_le_one (mem_ball_self x) hx))
    have hp : 0 < (#(g.allowed x) : ℝ) :=
      pos_of_mul_pos_left (hm.trans_le hl) (exp_pos _).le
    unfold c rate
    rw [ite_eq_left hs, ← mul_div_assoc, div_le_iff₀ hp]
    linarith only [hl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hp.le)]
  · rw [hc x hs]
    exact (by norm_num [ε] : (1:ℝ) / (1-4*ε) ≤ 2).trans (by linarith)

theorem lists (hd : Dense (η D) R)
    (hmiss : ∀ a : Word n, mass {x | ∃ u ∈ w.J 1 x, ¬ R a (V u)} ≤ ε) :
    ∃ wt, SwitchLaw g.exceptional g.allowed ε wt ∧ ExceptionalBound g.allowed g.exceptional wt ∧
      99/100 ≤ mass g.zeros ∧ (∀ y ∈ g.zeros, Disjoint (ball y) g.exceptional) ∧
      (∀ y, (∏ x ∈ ball y, (Fintype.card (Word n) : ℝ) * rate g.exceptional g.allowed ε x) ≤
        amplification n D (g.h y)) ∧
      (∀ f, wt f ≠ 0 → ∀ y, ∀ u ∈ w.F (g.h y) y, V u ∈ support R ball f y) := by
  have he : mass g.zerosᶜ ≤ ε := by
    have hz : g.zerosᶜ = ({y | 1 ≤ g.h y} : Finset (Word n)) := by
      ext y; simp [zeros, Nat.one_le_iff_ne_zero]
    rw [hz]; exact (g.tail 1 le_rfl).trans (tailRate_tiny b.base 1)
  have hlow {x} (hx : x ∉ g.exceptional) :
      (g.allowed x)ᶜ = univ.filter (fun a => ∃ u ∈ w.J 1 x, ¬ R a (V u)) := by
    have h : g.h x ≤ 1 := by simp [exceptional] at hx; omega
    ext a; simp [allowed, max_eq_left h]
  have hrow (x) (hx : x ∉ g.exceptional) : mass (g.allowed x)ᶜ ≤ ε := by
    let M (u) : Finset (Word n) := {a | ¬ R a (V u)}
    rw [hlow hx, show univ.filter (fun a => ∃ u ∈ w.J 1 x, ¬ R a (V u)) =
      (w.J 1 x).biUnion M by ext; simp [M]]
    refine (mass_biUnion_le _ _).trans ((sum_le_sum fun u _ => hd.2 (V u)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w.J_card 1 x))
      (by unfold η; positivity)).trans ?_
    rw [b.base]; norm_num [η, ε]
  have hcol (a) : mass {x ∈ g.exceptionalᶜ | a ∉ g.allowed x} ≤ ε := by
    refine (mass_mono ?_).trans (hmiss a)
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have h := mem_compl.mpr ha
    rw [hlow (mem_compl.mp hx)] at h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  have hs : g.exceptional ⊆ g.zerosᶜ := by intro x hx; simp [exceptional] at hx; simp [zeros]; omega
  obtain ⟨wt,hw,hb⟩ := exists_switchLaw (S := g.exceptional) (L := g.allowed) (ε := ε)
    ⟨by norm_num [ε], (mass_mono hs).trans he, hrow, hcol⟩ g.h (g.capacity b)
  refine ⟨wt, hw, hb, ?_, g.disjoint, g.rates b, ?_⟩
  · rw [mass_compl] at he; unfold ε at he; linarith
  intro f hf y u hu
  refine mem_support.mpr fun x hx => mem_common.mp (hw.allowed f hf x) u ?_
  have h := rho_le_one hx (mem_ball_self x)
  have := g.step y x h
  have := g.step x y (by rwa [rho_comm])
  exact w.F_subset_J h (by omega) (by omega) hu

end
end DenseCube.Heights
