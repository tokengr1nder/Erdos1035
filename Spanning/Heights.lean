/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Reservoir
public import Spanning.Windows
public import Spanning.Moment
public import Spanning.Scale
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Choosing the heights, §7 of *Spanning hypercubes in graphs of high minimum degree*. -/

namespace DenseCube
open Finset Real
open scoped Classical BigOperators
noncomputable section

variable {A : Type} [DecidableEq A] {n L D B C : ℕ} {ξ τ : ℕ → ℝ}
  {R : Word n → Word n → Prop} {V : A → Word n}

namespace Windows

variable (w : Windows A n L D B C ξ)

def failures (R : Word n → Word n → Prop) (V : A → Word n) : Finset (ℕ × Word n) :=
  ((range (L+1)) ×ˢ univ).filter fun p =>
    2 ≤ p.1 ∧ mass (common R (w.J p.1 p.2) V) < exp (-(D : ℝ)^p.1)

theorem mem_failures {i : ℕ} {y : Word n} :
    (i,y) ∈ w.failures R V ↔ i ≤ L ∧ 2 ≤ i ∧
      mass (common R (w.J i y) V) < exp (-(D : ℝ)^i) := by
  simp [failures]

def near (R : Word n → Word n → Prop) (V : A → Word n) (i : ℕ) : Finset (Word n) :=
  {y | ∃ z, (i,z) ∈ w.failures R V ∧ rho z y ≤ i}

def Clear (R : Word n → Word n → Prop) (V : A → Word n) : Prop :=
  ∀ i ≤ L, mass (w.near R V i) ≤ ξ i

/-- Pad a failing window to full size within the larger window at the
given row. Counting padded sets avoids paying for the size of a ball. -/
theorem prob_unclear [Fintype A] (w : Windows A n L D B (D^7) (rareRate D))
    (r : Reservoir R L D (D^7) (D^9)) (hD : D = 2^64) :
    prob (uniform (r.Samples w.level)) (fun ω => ¬w.Clear R (fun a => (ω a).val)) ≤ 1/100 := by
  refine (prob_levels (L := L) (fun ω : r.Samples w.level => w.near R (fun a => (ω a).val))
    (fun i _ => rareRate_pos D i) ?_).trans (tailRate_sum hD _)
  intro i hi y
  by_cases hi2 : 2 ≤ i
  swap
  · simpa [prob, near, mem_failures, hi2] using mul_nonneg (rareRate_pos D i).le (tailRate_pos D i).le
  let U := (w.G i y).powersetCard (D^7 * D^i)
  let Bad (T : Finset A) (ω : r.Samples w.level) :=
    mass (common R T (fun a => (ω a).val)) < exp (-(D : ℝ)^i)
  let q := ((2 : ℝ)^(i+1))^(D^7 * D^i) * exp (-((D^9:ℕ) : ℝ) * (↑i-1) * D^i / 2)
  calc
    _ ≤ prob (uniform _) (fun ω => ∃ T ∈ U, Bad T ω) := by
      apply prob_le uniform_nonneg
      intro ω hω
      obtain ⟨z,hz,hzy⟩ := (mem_filter.mp hω).2
      obtain ⟨T,hJT,hTG,hcard⟩ := exists_subsuperset_card_eq
        (w.J_subset_G hzy) (w.J_card i z) (w.G_lower i hi y)
      refine ⟨T, mem_powersetCard.mpr ⟨hTG,hcard⟩, ?_⟩
      refine lt_of_le_of_lt (mass_mono ?_) (w.mem_failures.mp hz).2.2
      exact fun x hx => mem_common.mpr fun a ha => mem_common.mp hx a (hJT ha)
    _ ≤ #U * q := by
      apply prob_bounded uniform_nonneg U Bad
      intro T hT
      obtain ⟨ht,hcard⟩ := mem_powersetCard.mp hT
      refine le_trans ?_ (r.mixed w.level T i (by omega) hi hcard fun a ha => w.G_level (ht ha))
      rw [prob_uniform]
    _ ≤ rareRate D i * tailRate D i := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ q by unfold q; positivity))
        (window_tail hD i hi2)
      unfold U
      rw [card_powersetCard]
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (w.G_card i hi y) _)

end Windows

/-- A choice of levels whose windows leave enough labels. -/
structure Heights (w : Windows A n L D B C ξ) (R : Word n → Word n → Prop)
    (V : A → Word n) (τ : ℕ → ℝ) where
  h : Word n → ℕ
  above : ∀ y, w.ell y ≤ h y
  le : ∀ y, h y ≤ L
  step : ∀ x y, rho x y ≤ 1 → h x ≤ h y + 1
  tail : ∀ j, 1 ≤ j → mass {y | j ≤ h y} ≤ τ j
  valid : ∀ y, 2 ≤ h y → exp (-(D : ℝ)^(h y)) ≤ mass (common R (w.J (h y) y) V)

/-- No window checked by `valid` sees any coordinates at level zero. -/
def Heights.resample {w : Windows A n L D B C ξ} (g : Heights w R V τ)
    (V' : A → Word n) (h : ∀ a, 0 < w.level a → V' a = V a) : Heights w R V' τ := by
  refine ⟨g.h, g.above, g.le, g.step, g.tail, fun y hy => (g.valid y hy).trans (mass_mono ?_)⟩
  intro x hx
  refine mem_common.mpr fun a ha => ?_
  have := (w.G_level (w.J_subset_G (by simp : rho y y ≤ g.h y) ha)).2
  rw [h a (by omega)]
  exact mem_common.mp hx a ha

/-- Take the maximum of the starting level and every lower bound propagated
from a failure. Each failure pushes its own row strictly above its level. -/
theorem Windows.heights (w : Windows A n L D B C (rareRate D)) (b : Scale.Large D n L)
    (hc : w.Clear R V) : Nonempty (Heights w R V (tailRate D)) := by
  let τ := tailRate D
  let F := w.failures R V
  let h (y : Word n) := max (w.ell y) (F.sup fun p => p.1 + 1 - rho p.2 y)
  have hcone (p) (hp : p ∈ F) (y) : p.1+1-rho p.2 y ≤ h y :=
    le_trans (Finset.le_sup (f := fun p => p.1+1-rho p.2 y) hp) (le_max_right _ _)
  have hfail (i z) (hf : (i,z) ∈ F) : i < L := by
    refine lt_of_le_of_ne (w.mem_failures.mp hf).1 ?_
    rintro rfl
    exact no_member (hc i le_rfl) (rareRate_top b.base b.top) (mem_filter.mpr ⟨mem_univ z, z, hf, by simp⟩)
  have hle (y) : h y ≤ L := by
    refine max_le (w.ell_le y) (Finset.sup_le ?_)
    rintro ⟨i,z⟩ hp
    exact (Nat.sub_le _ _).trans (hfail i z hp)
  have habove (y) : w.ell y ≤ h y := le_max_left _ _
  refine ⟨⟨h,habove,hle,?_,?_,?_⟩⟩
  · intro x y hxy
    refine max_le ((w.ell_step x y hxy).trans (Nat.add_le_add_right (habove y) _))
      (Finset.sup_le ?_)
    intro p hp
    have := hcone p hp y
    have := rho_triangle p.2 x y
    omega
  · intro j hj
    let I := (range (L+1)).filter fun i => j ≤ i+1
    let E (i) := ({y | i < w.ell y} : Finset (Word n)) ∪ w.near R V i
    have hm : ({y | j ≤ h y} : Finset (Word n)) ⊆ I.biUnion E := by
      intro y hy
      apply mem_biUnion.mpr
      rcases le_max_iff.mp (mem_filter.mp hy).2 with he | hf
      · have := w.ell_le y
        exact ⟨j-1, by simp [I]; omega, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)⟩
      obtain ⟨⟨i,z⟩,hp,hh⟩ := (Finset.le_sup_iff (show (⊥ : ℕ) < j from hj)).mp hf
      change j ≤ i + 1 - rho z y at hh
      have := hfail i z hp
      exact ⟨i, by simp [I]; omega, mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,z,hp,by omega⟩)⟩
    refine (mass_mono hm).trans ((mass_biUnion_le I E).trans ?_)
    have bound (i) (hi : i ∈ I) : mass (E i) ≤ τ j * τ i := by
      obtain ⟨hi,hj'⟩ := mem_filter.mp hi
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (mass_union_le _ _).trans ((add_le_add (w.ell_tail i hl) (hc i hl)).trans
        ((two_mul _).symm.le.trans (rareRate_cost b.base i j hj')))
    refine (sum_le_sum bound).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (tailRate_pos D j).le ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => (tailRate_pos D i).le)).trans ((tailRate_sum b.base _).trans (by norm_num)))
  · intro y hy
    by_contra! hbad
    have hf : (h y,y) ∈ F := w.mem_failures.mpr ⟨hle y,hy,hbad⟩
    simpa using hcone _ hf y

end
end DenseCube
