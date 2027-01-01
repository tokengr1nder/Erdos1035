/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Moment
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Greedy assignment, completion and switching from §8 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree*.
-/

namespace DenseCube
open Finset Equiv
open scoped Classical BigOperators
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Density assumptions needed for the ordinary positions. -/
structure ListBounds (S : Finset W) (L : W → Finset W) (ε : ℝ) : Prop where
  small : 4 * ε < 1
  size : mass S ≤ ε
  row : ∀ x ∉ S, mass (L x)ᶜ ≤ ε
  col : ∀ a, mass {x ∈ Sᶜ | a ∉ L x} ≤ ε

/-- Equation (11) holds for any event determined by the values on T. -/
structure SwitchLaw (S : Finset W) (L : W → Finset W) (ε : ℝ) (wt : Perm W → ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ wt f
  total : ∑ f, wt f = 1
  allowed : ∀ f, wt f ≠ 0 → ∀ x, f x ∈ L x
  switch : ∀ T : Finset W, (#T : ℝ) ≤ ε * Fintype.card W → ∀ A : Perm W → Prop,
    (∀ f g : Perm W, (∀ z ∈ T, g z = f z) → A f → A g) →
    ∀ x ∉ S, x ∉ T → ∀ a, prob wt (fun f => A f ∧ f x = a) ≤
      prob wt A / ((1 - 4 * ε) * Fintype.card W)

variable {S : Finset W} {L : W → Finset W} {ε : ℝ}

private def completions (S : Finset W) (L : W → Finset W) (p : W → W) : Finset (Perm W) :=
  univ.filter fun f => (∀ x, f x ∈ L x) ∧ ∀ x ∈ S, f x = p x

section
variable [Nonempty W]

/-- Singleton lists reserve the assigned labels by injectivity. Any deficient
set containing an ordinary row would be large enough to reach every label. -/
private theorem completions_nonempty (b : ListBounds S L ε) (p : W → W)
    (hinj : Set.InjOn p ↑S) (hp : ∀ x ∈ S, p x ∈ L x) :
    (completions S L p).Nonempty := by
  let H (x : W) := if x ∈ S then {p x} else L x
  suffices h : ∀ U : Finset W, #U ≤ #(U.biUnion H) by
    obtain ⟨g, hg, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' H).mp h
    have he (x) (hx : x ∈ S) : g x = p x := by simpa [H, hx] using hm x
    refine ⟨Equiv.ofBijective g hg.bijective_of_finite, mem_filter.mpr ⟨mem_univ _, ?_, he⟩⟩
    intro x; change g x ∈ L x
    by_cases hx : x ∈ S
    · exact (he x hx).symm ▸ hp x hx
    · simpa [H, hx] using hm x
  intro U
  by_cases h : U ⊆ S
  · exact card_le_card_of_injOn p (fun x hx => mem_biUnion.mpr ⟨x, hx, by simp [H, h hx]⟩)
      (hinj.mono h)
  obtain ⟨x, hx, hs⟩ := Finset.not_subset.mp h
  by_contra! hlt
  have hsub : L x ⊆ U.biUnion H := by
    simpa only [H, ite_eq_right hs] using subset_biUnion_of_mem H hx
  have hlo := mass_lt ((card_le_card hsub).trans_lt hlt)
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hmiss : U ⊆ S ∪ (Sᶜ.filter fun z => a ∉ L z) := by
    intro z hz
    simp only [mem_biUnion, H, not_exists, not_and] at ha
    simp only [mem_union, mem_filter, mem_compl]
    grind
  have hhi := (mass_mono hmiss).trans ((mass_union_le _ _).trans (add_le_add b.size (b.col a)))
  have hr := b.row x hs
  rw [mass_compl] at hr
  linarith [b.small]

/-- Each admissible exchange yields a distinct completion. The inverse map
recovers the swap partner as the new position of a. -/
private theorem switch_count (b : ListBounds S L ε) (p : W → W)
    (T : Finset W) (hT : (#T : ℝ) ≤ ε * Fintype.card W) (A : Finset (Perm W))
    (hA : ∀ f ∈ A, ∀ g : Perm W, (∀ z ∈ T, g z = f z) → g ∈ A)
    (x : W) (hx : x ∉ S) (hxt : x ∉ T) (a : W) :
    (#{f ∈ A ∩ completions S L p | f x = a} : ℝ) * ((1 - 4 * ε) * Fintype.card W) ≤
      #(A ∩ completions S L p) := by
  let D := A ∩ completions S L p
  let B := D.filter fun f => f x = a
  let M := Sᶜ.filter fun z => a ∉ L z
  let N (f : Perm W) := (L x)ᶜ.map f.symm.toEmbedding
  let Z (f : Perm W) := (S ∪ T ∪ (M ∪ N f))ᶜ
  have hZ (f : Perm W) : (1 - 4 * ε) * Fintype.card W ≤ (#(Z f) : ℝ) := by
    have hn : mass (N f) ≤ ε := by simpa [mass, N] using b.row x hx
    have ht : mass T ≤ ε := (div_le_iff₀ (by positivity)).mpr hT
    have h := (mass_union_le _ _).trans (add_le_add (mass_union_le S T) (mass_union_le M (N f)))
    suffices 1 - 4 * ε ≤ mass (Z f) from (le_div_iff₀ (by positivity)).mp this
    unfold Z; rw [mass_compl]
    linarith [b.size, show mass M ≤ ε from b.col a]
  let undo (g : Perm W) := (swap x (g.symm a)).trans g
  have lower (f) (hf : f ∈ B) :
      (1 - 4 * ε) * Fintype.card W ≤ (#{g ∈ D | undo g = f} : ℝ) := by
    obtain ⟨hD, hfa⟩ := mem_filter.mp hf
    obtain ⟨hAf, hc⟩ := mem_inter.mp hD
    obtain ⟨hall, hfix⟩ := (mem_filter.mp hc).2
    let out (z : W) := (swap x z).trans f
    refine (hZ f).trans (Nat.cast_le.mpr (card_le_card_of_injOn out ?_ ?_))
    · intro z hz
      simp only [mem_coe, Z, mem_compl, mem_union, not_or] at hz
      obtain ⟨⟨hzs, hzt⟩, hm, hn⟩ := hz
      have haz : a ∈ L z := by simpa [M, hzs] using hm
      have hfz : f z ∈ L x := by simpa [N, mem_map_equiv] using hn
      have same (u : W) (hux : u ≠ x) (huz : u ≠ z) : out z u = f u := by
        simp [out, swap_apply_of_ne_of_ne hux huz]
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨hA f hAf _ ?_, mem_filter.mpr
        ⟨mem_univ _, ?_, ?_⟩⟩, ?_⟩
      · exact fun u hu => same u (ne_of_mem_of_not_mem hu hxt) (ne_of_mem_of_not_mem hu hzt)
      · intro u
        simp only [out, trans_apply, swap_apply_def]
        grind
      · exact fun u hu =>
          (same u (ne_of_mem_of_not_mem hu hx) (ne_of_mem_of_not_mem hu hzs)).trans (hfix u hu)
      · have ha : (out z).symm a = z := by simp [out, ← hfa]
        unfold undo; rw [ha]
        ext u; simp [out]
    · intro y _ z _ he
      exact f.injective (by simpa [out] using congrArg (fun g : Perm W => g x) he)
  have h := B.card_nsmul_le_sum _ _ lower
  rw [nsmul_eq_mul, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter] at h
  exact h.trans (Nat.cast_le.mpr (card_filter_le ..))

/-- Uniformly choosing a completion of a fixed partial assignment satisfies (11). -/
private theorem exists_completion_law (b : ListBounds S L ε) (p : W → W)
    (hinj : Set.InjOn p ↑S) (hp : ∀ x ∈ S, p x ∈ L x) :
    ∃ wt, SwitchLaw S L ε wt ∧ ∀ f, wt f ≠ 0 → ∀ x ∈ S, f x = p x := by
  let C := completions S L p
  have hC : (0 : ℝ) < #C := Nat.cast_pos.mpr (card_pos.mpr (completions_nonempty b p hinj hp))
  let wt := fun f => if f ∈ C then (#C : ℝ)⁻¹ else 0
  have hw (A : Finset (Perm W)) : ∑ f ∈ A, wt f = (#(A ∩ C) : ℝ) * (#C : ℝ)⁻¹ := by
    simp [wt]
  have hc (f) (hf : wt f ≠ 0) : f ∈ C := of_not_not fun h => hf (ite_eq_right h)
  refine ⟨wt, ⟨?_, ?_, ?_, ?_⟩, fun f hf => (mem_filter.mp (hc f hf)).2.2⟩
  · intro f; unfold wt; split <;> positivity
  · rw [hw, univ_inter, mul_inv_cancel₀ hC.ne']
  · exact fun f hf => (mem_filter.mp (hc f hf)).2.1
  · intro T hT A hA x hx hxt a
    have hden : 0 < (1 - 4 * ε) * Fintype.card W :=
      mul_pos (sub_pos.mpr b.small) (by positivity)
    rw [prob, prob, le_div_iff₀ hden, hw, hw, mul_right_comm]
    have h := switch_count b p T hT (univ.filter A)
      (fun f hf g h => mem_filter.mpr ⟨mem_univ _, hA f g h (mem_filter.mp hf).2⟩)
      x hx hxt a
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    convert! h using 4
    ext; simp [C, and_right_comm]

end

def assignment (T : Finset W) (g : W → W) (f : Perm W) : Prop := ∀ x ∈ T, f x = g x

def ExceptionalBound (L : W → Finset W) (R : Finset W) (wt : Perm W → ℝ) : Prop :=
  ∀ T ⊆ R, ∀ g : W → W,
    prob wt (assignment T g) ≤ ∏ x ∈ T, (2 : ℝ) / #(L x)

section Mixture
variable {α : Type} [Fintype α] (w : α → Perm W → ℝ)

private def mix (f : Perm W) := 𝔼 a, w a f

omit [Fintype W] [DecidableEq W] in
private theorem mix_ne {f : Perm W} (hf : mix w f ≠ 0) : ∃ a, w a f ≠ 0 := by
  by_contra! h
  simp [mix, h] at hf

private theorem mix_law [Nonempty α] (h : ∀ a, SwitchLaw S L ε (w a)) :
    SwitchLaw S L ε (mix w) where
  nonneg f := expect_nonneg fun a _ => (h a).nonneg f
  total := by
    unfold mix
    rw [← expect_sum_comm]
    simp [fun a => (h a).total]
  allowed f hf := by
    obtain ⟨a, ha⟩ := mix_ne w hf
    exact (h a).allowed f ha
  switch T hT A hA x hx hxt b := by
    unfold mix prob
    rw [← expect_sum_comm, ← expect_sum_comm, expect_div]
    exact expect_le_expect fun a _ => (h a).switch T hT A hA x hx hxt b

end Mixture

/-- If x is tested, at most one term in the mixture can contribute.
Otherwise all terms inherit the bound for the remaining rows. -/
private theorem mix_bound (R : Finset W) (x : W) (U : Finset W)
    [Nonempty ↥U] (hL : 0 < #(L x)) (hhalf : #(L x) ≤ 2 * #U)
    (w : ↥U → Perm W → ℝ) (hw : ∀ a f, 0 ≤ w a f)
    (hfix : ∀ a f, w a f ≠ 0 → f x = a.val)
    (h : ∀ a, ExceptionalBound L (R.erase x) (w a)) : ExceptionalBound L R (mix w) := by
  intro T hT g
  unfold mix prob
  rw [← expect_sum_comm]
  by_cases hx : x ∈ T
  · let M := ∏ z ∈ T.erase x, (2 : ℝ) / #(L z)
    have hm : 0 ≤ M := prod_nonneg fun _ _ => by positivity
    let a := Function.invFun (Subtype.val : ↥U → W) (g x)
    rw [Fintype.expect_eq_sum_div_card, sum_eq_single_of_mem a (mem_univ _)]
    swap
    · intro b _ hb
      refine sum_eq_zero fun f hf => ?_
      by_contra hn
      apply hb
      unfold a
      rw [← (mem_filter.mp hf).2 x hx, hfix b f hn, Function.leftInverse_invFun Subtype.val_injective b]
    have hs : prob (w a) (assignment T g) ≤ M :=
      (prob_le (hw a) (fun _ hf z hz => hf z (mem_of_mem_erase hz))).trans
        (h a _ (erase_subset_erase x hT) g)
    rw [← mul_prod_erase _ _ hx]
    refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
    rw [div_eq_inv_mul, ← one_div]
    apply mul_le_mul_of_nonneg_right _ hm
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Fintype.card_coe]
    exact_mod_cast hhalf
  · exact expect_le univ_nonempty fun a _ => h a T (fun y hy =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hx, hT hy⟩) g

variable [Nonempty W]

/-- Extend an injective partial assignment on S minus R. Only positions with
greatest remaining height are processed, so half of each list stays available. -/
private theorem extend_law (b : ListBounds S L ε)
    (height : W → ℕ) (hsize : ∀ x ∈ S, 2 * #{z ∈ S | height x ≤ height z} ≤ #(L x))
    (R : Finset W) (hR : R ⊆ S) (p : W → W)
    (hi : Set.InjOn p ↑(S \ R)) (hp : ∀ z ∈ S \ R, p z ∈ L z)
    (ho : ∀ z ∈ S \ R, ∀ y ∈ R, height y ≤ height z) :
    ∃ wt, SwitchLaw S L ε wt ∧ (∀ f, wt f ≠ 0 → ∀ z ∈ S \ R, f z = p z) ∧
      ExceptionalBound L R wt := by
  induction R using Finset.eraseInduction generalizing p with
  | H R ih =>
    by_cases hr : R.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hr, sdiff_empty] at hi hp ⊢
      obtain ⟨wt, hw, hf⟩ := exists_completion_law b p hi hp
      refine ⟨wt, hw, hf, ?_⟩
      intro T hT g
      have ht : T = ∅ := subset_empty.mp hT
      simp [ht, prob, assignment, hw.total]
    obtain ⟨x, hx, hmax⟩ := R.exists_max_image height hr
    let P := S \ R
    let U := L x \ P.image p
    have hxP : x ∉ P := fun h => (mem_sdiff.mp h).2 hx
    have he : S \ R.erase x = insert x P := sdiff_erase (hR hx)
    have hcap : 2 * (#P + 1) ≤ #(L x) := by
      rw [← card_insert_of_notMem hxP]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hsize x (hR hx))
      exact insert_subset (mem_filter.mpr ⟨hR hx, le_rfl⟩) fun z hz =>
        mem_filter.mpr ⟨(mem_sdiff.mp hz).1, ho z hz x hx⟩
    have hav : #(L x) ≤ #U + #P :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
    have next (a : ↥U) : ∃ wt, SwitchLaw S L ε wt ∧
        (∀ f, wt f ≠ 0 → ∀ z ∈ insert x P, f z = Function.update p x a.val z) ∧
        ExceptionalBound L (R.erase x) wt := by
      have step := ih x hx ((erase_subset x R).trans hR) (Function.update p x a.val)
      rw [he] at step
      refine step ?_ ?_ ?_
      · have ha := (mem_sdiff.mp a.property).2
        change Set.InjOn p ↑P at hi
        simp only [Set.InjOn, mem_coe, mem_insert, Function.update_apply, mem_image] at hi ha ⊢
        grind
      · intro z hz
        simp only [mem_insert, Function.update_apply] at hz ⊢
        have := (mem_sdiff.mp a.property).1
        grind
      · rintro z hz y hy
        exact (mem_insert.mp hz).elim (fun h => h.symm ▸ hmax y (mem_of_mem_erase hy))
          (fun h => ho z h y (mem_of_mem_erase hy))
    choose w hl hf hb using next
    let _ : Nonempty ↥U := nonempty_coe_sort.mpr (card_pos.mp (by omega))
    refine ⟨mix w, mix_law w hl, ?_, mix_bound R x U (by omega) (by omega) w
      (fun a => (hl a).nonneg) ?_ hb⟩
    · intro f h z hz
      obtain ⟨a, ha⟩ := mix_ne w h
      exact (hf a f ha z (mem_insert_of_mem hz)).trans
        (Function.update_of_ne (ne_of_mem_of_not_mem hz hxP) _ _)
    · exact fun a f h => (hf a f h x (mem_insert_self _ _)).trans (Function.update_self ..)

/-- The full random permutation has the ordinary switching estimate and
the product bound for assignments on arbitrary exceptional positions. -/
theorem exists_switchLaw (b : ListBounds S L ε)
    (height : W → ℕ) (hsize : ∀ x ∈ S, 2 * #{z ∈ S | height x ≤ height z} ≤ #(L x)) :
    ∃ wt, SwitchLaw S L ε wt ∧ ExceptionalBound L S wt := by
  obtain ⟨wt, hwt, _, hb⟩ := extend_law b height hsize S (Subset.refl _) id
    (Function.injective_id.injOn) (by simp) (by simp)
  exact ⟨wt, hwt, hb⟩

end
end DenseCube
