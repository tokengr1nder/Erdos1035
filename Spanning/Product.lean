/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-! Finite averages of functions that read disjoint sets of coordinates. -/

namespace DenseCube

open Finset
open scoped BigOperators

variable {I : Type*} {U : I → Type*}

/-- The values on `S` determine the observable. -/
def DependsOn (S : Finset I) (X : (∀ i, U i) → ℝ) : Prop :=
  ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → X ω = X ω'

private lemma expect_pair {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a, b) :=
  expect_product univ univ f

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]

/-- Swapping the coordinates of `T` between two copies preserves the average. -/
theorem expect_mul_of_disjoint {S T : Finset I} {X Y : (∀ i, U i) → ℝ}
    (h : Disjoint S T) (hX : DependsOn S X) (hY : DependsOn T Y) :
    (𝔼 ω, X ω * Y ω) = (𝔼 ω, X ω) * (𝔼 ω, Y ω) := by
  let swap : (∀ i, U i) × (∀ i, U i) → (∀ i, U i) × (∀ i, U i) := fun z =>
    (fun i => if i ∈ T then z.2 i else z.1 i, fun i => if i ∈ T then z.1 i else z.2 i)
  have hinv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [swap, hi]
  have he := Fintype.expect_bijective swap hinv.bijective
    (fun z => X z.1 * Y z.2) (fun z => X z.1 * Y z.1) (by
      intro z
      exact congrArg₂ (· * ·)
        (hX z.1 (swap z).1 fun i hi => by simp [swap, disjoint_left.mp h hi])
        (hY z.2 (swap z).1 fun i hi => by simp [swap, hi]))
  rw [Fintype.expect_mul_expect]
  simpa only [expect_pair, Fintype.expect_const] using he.symm

/-- Joint moments factor when the rows read pairwise disjoint windows. -/
theorem expect_prod_of_disjoint {α : Type*} (J : Finset α) (S : α → Finset I)
    (X : α → (∀ i, U i) → ℝ) (hS : (J : Set α).PairwiseDisjoint S)
    (hX : ∀ j ∈ J, DependsOn (S j) (X j)) :
    (𝔼 ω, ∏ j ∈ J, X j ω) = ∏ j ∈ J, 𝔼 ω, X j ω := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by exact ha)] at hS
    have hd : Disjoint (S a) (J.biUnion S) := (disjoint_biUnion_right _ _ _).mpr hS.2
    have ht : ∀ j ∈ J, DependsOn (S j) (X j) :=
      fun j hj => hX j (mem_insert_of_mem hj)
    have hprod : DependsOn (J.biUnion S) (fun ω => ∏ j ∈ J, X j ω) := by
      intro ω ω' h
      exact prod_congr rfl fun j hj =>
        ht j hj ω ω' fun i hi => h i (mem_biUnion.mpr ⟨j, hj, hi⟩)
    simp_rw [prod_insert ha]
    rw [expect_mul_of_disjoint hd (hX a (mem_insert_self _ _)) hprod, ih hS.1 ht]

/-- A single coordinate is uniform on its own space. -/
theorem expect_coord (i : I) (f : U i → ℝ) :
    (𝔼 ω : ∀ j, U j, f (ω i)) = 𝔼 x, f x := by
  have h := Fintype.expect_equiv (Equiv.piSplitAt i U)
    (fun ω => f (ω i)) (fun z => f z.1) (fun _ => rfl)
  simpa only [expect_pair, Fintype.expect_const] using h

/-- Functions of distinct sample coordinates are independent. -/
theorem expect_prod_coord {α : Type*} (S : Finset α) (a : α → I) (ha : Function.Injective a)
    (f : ∀ j, U (a j) → ℝ) :
    (𝔼 ω : ∀ i, U i, ∏ j ∈ S, f j (ω (a j))) = ∏ j ∈ S, 𝔼 x, f j x := by
  have hS : (S : Set α).PairwiseDisjoint (fun i => ({a i} : Finset I)) := by
    intro i _ j _ hij
    exact disjoint_singleton_left.mpr (by simpa using ha.ne hij)
  refine (expect_prod_of_disjoint S _ (fun j ω => f j (ω (a j))) hS
    (fun j _ _ _ h => congrArg (f j) (h _ (mem_singleton_self _)))).trans ?_
  exact prod_congr rfl fun j _ => expect_coord (a j) (f j)

/-- Each specified coordinate must land in its own prescribed subset. -/
theorem prob_coords_mem [∀ i, DecidableEq (U i)] (S : Finset I) (T : ∀ i, Finset (U i)) :
    (𝔼 ω : ∀ j, U j, if ∀ i ∈ S, ω i ∈ T i then (1 : ℝ) else 0) =
      ∏ i ∈ S, (#(T i) : ℝ) / Fintype.card (U i) := by
  have h := expect_prod_coord (U := U) S id Function.injective_id
    (fun i x => if x ∈ T i then (1 : ℝ) else 0)
  simp_rw [id_eq, prod_boole] at h
  refine Eq.trans (expect_congr rfl fun ω _ => ?_) (h.trans (prod_congr rfl fun i _ => ?_))
  · split_ifs <;> rfl
  simp [Fintype.expect_eq_sum_div_card]

end DenseCube
