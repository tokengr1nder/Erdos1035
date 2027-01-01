/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.ScoreBounds
public import Spanning.Heights
public import Spanning.Lists
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
The order of selection in §9 of Howe, Huffman, Kohlmeyer and Kruer.
The first sample determines all heights. A new sample at level zero then
sees a fixed set of rows, so that its mean bound retains their exact mass.
-/

namespace DenseCube
open Finset Real Equiv Scale Scale.Large
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {n L D : ℕ}
  {R : Word n → Word n → Prop} (w : Windows A n L D (D^4) (D^7) (rareRate D))
  (res : Reservoir R L D (D^7) (D^9)) (b : Large D n L)

namespace Windows
private theorem levels_bound {Ω I : Type} [Fintype Ω] {wt : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ wt ω) (T : Finset I) (E : ℕ → I → Ω → Prop) {e : ℝ}
    (h : ∀ i ≤ L, ∀ x ∈ T, prob wt (E i x) ≤ e) :
    prob wt (fun ω => ∃ i ∈ range (L+1), ∃ x ∈ T, E i x ω) ≤
      ((L : ℝ)+1) * #T * e := by
  simpa [mul_assoc] using prob_bounded hw (range (L+1)) (fun i ω => ∃ x ∈ T, E i x ω)
    (fun i hi => prob_bounded hw T (E i) (h i (Nat.le_of_lt_succ (mem_range.mp hi))))

include res b

set_option maxHeartbeats 800000 in
/-- The same union bound works for both draws. Each tested set of rows is
fixed before the draw, including the zero-height set in the second draw. -/
private theorem draw (hd : Dense (η D) R)
    (T : ℕ → Finset (Word n)) (he : ∀ i, ∀ y ∈ T i, w.ell y ≤ i) :
    ∃ V, w.Clear R V ∧ (∀ a, w.missed R V a ≤ ε / 2) ∧
      (∀ i ≤ L, ∀ y, w.ell y ≤ i → w.testScore R V (d n) i univ y ≤ r n) ∧
      ∀ i ≤ L, ∀ U ∈ rangeTest R (n+1) (Q n) (d n),
        (∑ y ∈ T i, w.testScore R V (q n) i U y) / Fintype.card (Word n) ≤
          testCap D i (T i) U := by
  have hr : 0 < r n := exp_pos _
  let wt := uniform (res.Samples w.level)
  let V (ω : res.Samples w.level) (a : A) := (ω a).val
  have hw : ∀ ω, 0 ≤ wt ω := uniform_nonneg
  have hc := w.prob_unclear res b.base
  have hm : prob wt (fun ω => ∃ a, ε / 2 < w.missed R (V ω) a) ≤ 1/100 :=
    (prob_some hw _ (w.miss_tail res b hd)).trans b.col_tail
  let small (i : ℕ) (y : Word n) (ω) := w.ell y ≤ i ∧ r n < w.testScore R (V ω) (d n) i univ y
  have hs : prob wt (fun ω => ∃ i ∈ range (L+1), ∃ y ∈ univ, small i y ω) ≤ 1/100 := by
    refine (levels_bound (L := L) (e := r n) hw univ small ?_).trans (by simpa using b.row_tail b.L_le)
    intro i hi y _
    by_cases hy : w.ell y ≤ i
    · exact (prob_le hw (fun _ h => h.2)).trans (w.score_small_tail res b i hi y hy)
    · simpa [small, hy, prob] using hr.le
  let tests := rangeTest R (n+1) (Q n) (d n)
  let bad (i : ℕ) (U : Finset (Word n)) (ω) :=
    testCap D i (T i) U < (∑ y ∈ T i, w.testScore R (V ω) (q n) i U y) /
      Fintype.card (Word n)
  have ht : prob wt (fun ω => ∃ i ∈ range (L+1), ∃ U ∈ tests, bad i U ω) ≤ 1/100 := by
    refine (levels_bound (L := L) (e := exp (-δ n * K n)) hw tests bad ?_).trans ?_
    · exact fun i hi U _ => w.score_test_tail res b i hi (T i) (he i) U
    · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast card_rangeTest R (n+1) (Q n) (d n))
          (by positivity)) (exp_pos _).le) (b.tail b.L_le (by positivity) b.tests_exp)
  have h := (prob_or hw _ _).trans (add_le_add hc ((prob_or hw _ _).trans
    (add_le_add hm ((prob_or hw _ _).trans (add_le_add hs ht)))))
  obtain ⟨ω, _, hh⟩ := good_of_prob_lt_one uniform_total (h.trans_lt (by norm_num))
  simp only [not_or] at hh
  obtain ⟨hclear, hmiss, hrow, htest⟩ := hh
  exact ⟨V ω, not_not.mp hclear, fun a => le_of_not_gt fun h => hmiss ⟨a, h⟩,
    fun i hi y hy => le_of_not_gt fun h =>
      hrow ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), y, mem_univ _, hy, h⟩,
    fun i hi U hU => le_of_not_gt fun h =>
      htest ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), U, hU, h⟩⟩

end Windows

/-- The rows of each positive height are sparse, and their test scores
are bounded by a two-block estimate on a larger fixed set of rows. -/
private theorem accumulate {W : Type} [Fintype W] [Nonempty W] (X : ℕ → W → ℝ) (h e : W → ℕ) (L : ℕ)
    (τ c : ℕ → ℝ) (α d Δ : ℝ)
    (hd : 0 < d) (hlo : d ≤ α) (hhi : α ≤ 1-d)
    (hΔ : 0 ≤ Δ) (herr : (3*((L:ℝ)+1)+2)*Δ ≤ (98/100)*d^2)
    (hX : ∀ i y, X i y ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ i, 0 ≤ τ i) (hts : ∑ i ∈ range L, τ i ≤ 1/100)
    (hint : ∀ i < L, τ (i+1) * c (i+1)^2 ≤ τ i ^ 2)
    (he : ∀ y, e y ≤ h y) (hle : ∀ y, h y ≤ L)
    (htail : ∀ j, 1 ≤ j → mass {y | j ≤ h y} ≤ τ j)
    (hw : 99/100 ≤ mass {y | h y = 0})
    (hzero : (∑ y with h y = 0, X 0 y) / Fintype.card W ≤ mass {y | h y = 0} * α^2 + 3*Δ)
    (hpos : ∀ j, 1 ≤ j → j ≤ L →
      (∑ y with e y ≤ j, X j y) / Fintype.card W ≤ (c j * α)^2 + 3*Δ) :
    (∑ y, X (h y) y) / Fintype.card W + 2*Δ ≤ α := by
  let m : ℝ := Fintype.card W
  have hm : 0 < m := by unfold m; positivity
  let cost (j : ℕ) := (∑ y with h y = j, X j y) / m
  have split_sum (Y : ℕ → W → ℝ) :
      (∑ y, Y (h y) y) / m =
      ∑ i ∈ range (L+1), (∑ y with h y = i, Y i y) / m := by
    simp_rw [← sum_div, sum_filter]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun y _ => by simp [Nat.lt_succ_of_le (hle y)]
  have unit (j : ℕ) : cost j ≤ mass {y | h y = j} := by
    refine div_le_div_of_nonneg_right ?_ hm.le
    simpa using sum_le_sum (s := {y | h y = j}) (fun y _ => (hX j y).2)
  let P := ∑ i ∈ range L, cost (i+1)
  have hP : P ≤ 1 - mass {y | h y = 0} := by
    refine (sum_le_sum (fun i (_ : i ∈ range L) => unit (i+1))).trans ?_
    have hh := split_sum (fun _ _ => 1)
    rw [sum_range_succ'] at hh
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, show (Fintype.card W : ℝ) = m from rfl,
      div_self hm.ne'] at hh
    exact le_sub_iff_add_le.mpr hh.ge
  have ha := hd.le.trans hlo
  have hP' : P ≤ α/100 + L * (3*Δ) := by
    have hi (i : ℕ) (hi : i ∈ range L) : cost (i+1) ≤ τ i * α + 3*Δ := by
      have hj := mem_range.mp hi
      have hx : cost (i+1) ≤ τ (i+1) :=
        (unit _).trans ((mass_mono fun y hy => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hy).2.ge⟩).trans (htail (i+1) (by omega)))
      have hy : cost (i+1) ≤ (c (i+1)*α)^2 + 3*Δ := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hm.le) (hpos (i+1) (by omega) hj)
        exact sum_le_sum_of_subset_of_nonneg
          (fun y hy => mem_filter.mpr ⟨mem_univ _, (he y).trans (mem_filter.mp hy).2.le⟩)
          (fun y _ _ => (hX _ _).1)
      by_contra! hn
      have hp := mul_nonneg (ht i) ha
      have h₁ : τ i * α < τ (i+1) := by linarith
      have h₂ : τ i * α < (c (i+1)*α)^2 := by linarith
      have hh := (mul_le_mul_of_nonneg_right h₁.le hp).trans_lt
        (mul_lt_mul_of_pos_left h₂ (hp.trans_lt h₁))
      nlinarith only [hh, mul_le_mul_of_nonneg_right (hint i hj) (sq_nonneg α)]
    refine (sum_le_sum hi).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hts ha]
  rw [split_sum X, sum_range_succ', add_comm _ (cost 0)]
  refine (add_le_add_left (add_le_add_left hzero P) _).trans ?_
  have hc : d ≤ 1-α := by linarith
  have hα := mul_nonneg ha (hd.le.trans hc)
  linarith only [herr, mul_le_mul_of_nonneg_right hw hα, mul_le_mul hlo hc hd.le ha,
    mul_nonneg ha (mul_nonneg (Nat.cast_nonneg L) hΔ),
    mul_le_mul_of_nonneg_left hP ha, mul_le_mul_of_nonneg_left hP' (hd.le.trans hc)]

include w res b

set_option maxHeartbeats 1400000 in
/-- Select columns, use the resulting lists to choose the law of the first
permutation, and sum the test scores at the selected heights. -/
theorem assemble (hd : Dense (η D) R) :
    ∃ f g : Perm (Word n), ∀ y, ∀ x ∈ ball y, R (f x) (g y) := by
  have hD := b.base
  have hτ (i) := (tailRate_pos D i).le
  let T (i) := univ.filter fun y => w.ell y ≤ i
  obtain ⟨V₁, hc, hm₁, hs₁, ht₁⟩ :=
    w.draw res b hd T (fun _ _ hy => (mem_filter.mp hy).2)
  obtain ⟨g₀⟩ := w.heights b hc
  let Z := univ.filter fun y => g₀.h y = 0
  have hz (i) (y) (hy : y ∈ Z) : w.ell y ≤ i :=
    (g₀.above y).trans ((mem_filter.mp hy).2.le.trans (Nat.zero_le _))
  obtain ⟨V₀, _, hm₀, hs₀, ht₀⟩ := w.draw res b hd (fun _ => Z) hz
  let pick (i : ℕ) := if i = 0 then V₀ else V₁
  let V (u : A) := pick (w.level u) u
  have hv {i y} (u) (hu : u ∈ w.F i y) : V u = pick i u := by simp only [V, w.F_level hu]
  let g := g₀.resample V (fun u h => by simp [V, pick, h.ne'])
  have hmiss (a : Word n) : w.missed R V a ≤ ε := by
    refine (mass_mono ?_).trans ((mass_union_le _ _).trans
      ((add_le_add (hm₀ a) (hm₁ a)).trans_eq (by ring)))
    intro x hx
    obtain ⟨u, hu, hn⟩ := (mem_filter.mp hx).2
    unfold V pick at hn
    split at hn
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u, hu, hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u, hu, hn⟩)
  obtain ⟨wt,hw,hex,hz,hs,hrate,hfix⟩ := g.lists b hd hmiss
  refine matching b hd hw hex g.zeros hz hs (fun y => w.F (g.h y) y) V
    (fun y => amplification n D (g.h y)) (fun _ => (exp_pos _).le) hrate hfix ?_ ?_
  · intro y
    rw [score_congr (V' := pick (g.h y)) hv]
    unfold pick
    split
    · exact hs₀ _ (g.le y) y (g.above y)
    · exact hs₁ _ (g.le y) y (g.above y)
  intro U hU
  let X (i : ℕ) (y : Word n) := score R ball y (w.F i y) V (amplification n D i) (q n) U
  let c (i : ℕ) := ((D^4 * D^i : ℕ) : ℝ) * D^i
  have hx (i y) : X i y = w.testScore R (pick i) (q n) i U y := score_congr hv
  have hX (i y) : X i y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨score_nonneg (exp_pos _).le, min_le_left _ _⟩
  obtain ⟨hlo,hhi⟩ := (mem_filter.mp hU).2
  refine accumulate X g.h w.ell L (tailRate D) c (1 - mass U) (d n) (δ n) (exp_pos _)
    hlo hhi (exp_pos _).le b.err hX hτ (tailRate_sum hD L)
    (fun i _ => tailRate_interpolate hD i) g.above g.le g.tail hz ?_ ?_
  · simp_rw [hx]
    simpa only [pick, Windows.testCap, ite_true, Nat.cast_one, pow_zero, one_mul] using!
      ht₀ 0 (Nat.zero_le _) U hU
  · intro i hpos hi
    have hn : i ≠ 0 := by omega
    simp_rw [hx, show pick i = V₁ from ite_eq_right hn]
    refine (ht₁ i hi U hU).trans ?_
    rw [Windows.testCap, ite_eq_right hn]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (mass_le_one _)) le_rfl

end
end DenseCube
