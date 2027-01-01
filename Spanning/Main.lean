/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
/-
Mathematics by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
"Spanning hypercubes in graphs of high minimum degree", Theorem 1 (2026).
This independent development follows the paper.
-/
module

public import Spanning.Cube
public import Spanning.Hall
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace DenseCube
open Finset
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

@[simp] theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [Word]

def ball (y : Word n) := univ.filter fun x => hammingDist x y ≤ 1

theorem dist_one {x y : Word n} : hammingDist x y = 1 ↔ ∃! i, x i ≠ y i := by
  simp [hammingDist, card_eq_one_iff_existsUnique]

theorem mem_ball {x y : Word n} : x ∈ ball y ↔ hammingDist x y ≤ 1 := by simp [ball]

@[simp] theorem mem_ball_self (y : Word n) : y ∈ ball y := by simp [mem_ball]

theorem mem_ball_comm {x y : Word n} : x ∈ ball y ↔ y ∈ ball x := by
  rw [mem_ball, mem_ball, hammingDist_comm]

theorem card_ball_le (y : Word n) : #(ball y) ≤ n + 1 := by
  let flip (i : Fin n) := Function.update y i (!(y i))
  have h : ball y ⊆ insert y (univ.image flip) := by
    intro x hx
    by_cases he : x = y
    · exact mem_insert.mpr (.inl he)
    have h₁ := hammingDist_pos.mpr he
    have h₂ := mem_ball.mp hx
    obtain ⟨i,hi,hu⟩ := dist_one.mp (show hammingDist x y = 1 by omega)
    refine mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
    exact Function.update_eq_iff.mpr ⟨(Bool.eq_not_of_ne hi).symm,
      fun j hj => (of_not_not fun hne => hj (hu j hne)).symm⟩
  exact (card_le_card h).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans (by simp)) _))

theorem card_meeting_ball_le (y : Word n) :
    #{z | y = z ∨ ¬ Disjoint (ball y) (ball z)} ≤ (n + 1) ^ 2 := by
  have sub : {z ∈ (univ : Finset (Word n)) | y = z ∨ ¬ Disjoint (ball y) (ball z)} ⊆
      (ball y).biUnion ball := by
    intro z hz
    rcases (mem_filter.mp hz).2 with rfl | h
    · exact mem_biUnion.mpr ⟨_, mem_ball_self _, mem_ball_self _⟩
    obtain ⟨x, hx, h⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x, hx, mem_ball_comm.mp h⟩
  rw [sq]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _
    (fun x _ => card_ball_le x)).trans (Nat.mul_le_mul_right _ (card_ball_le y)))

def rho (x y : Word n) : ℕ := (hammingDist x y + 1) / 2

@[simp] theorem rho_self (x : Word n) : rho x x = 0 := by simp [rho]

theorem rho_comm (x y : Word n) : rho x y = rho y x := by rw [rho, rho, hammingDist_comm]

theorem rho_triangle (x y z : Word n) : rho x z ≤ rho x y + rho y z := by
  have := hammingDist_triangle x y z
  unfold rho
  omega

theorem rho_le_one {x y z : Word n} (hx : x ∈ ball y) (hz : x ∈ ball z) : rho y z ≤ 1 := by
  have h := (hammingDist_triangle_left y z x).trans (Nat.add_le_add (mem_ball.mp hx) (mem_ball.mp hz))
  unfold rho
  omega

theorem agree_le (x y u : Word n) :
    n - hammingDist x u ≤ 2 * rho x y + (n - hammingDist y u) := by
  have := hammingDist_triangle_left y u x
  unfold rho
  omega

/-- The same product identity counts both the clock weights and their overlap. -/
theorem sum_weight {R : Type*} [CommSemiring R] (y : Word n) (z : R) :
    ∑ u : Word n, z ^ (n - hammingDist y u) = (z + 1) ^ n := by
  have coord (b : Bool) : (∑ a : Bool, if b = a then z else 1) = z + 1 := by
    cases b <;> simp [add_comm]
  calc
    _ = ∑ u : Word n, ∏ i : Fin n, if y i = u i then z else 1 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← prod_filter, prod_const]
      congr 1
      exact Nat.sub_eq_of_eq_add (by simpa [hammingDist] using
        (card_filter_add_card_filter_not (s := univ) (fun i => y i = u i)).symm)
    _ = ∏ i : Fin n, ∑ a : Bool, if y i = a then z else 1 :=
      (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i a => if y i = a then z else 1)).symm
    _ = _ := by simp only [coord, prod_const, card_univ, Fintype.card_fin]

private def parity (x : Word n) := finTwoEquiv (∑ i, finTwoEquiv.symm (x i))

private theorem parity_eq {x y : Word n} (i : Fin n) (h : ∀ j, x j ≠ y j → j = i) :
    parity x = parity y ↔ x i = y i := by
  rw [parity, parity, finTwoEquiv.injective.eq_iff, sum_eq_sum_iff_single (mem_univ i)]
  · simp
  exact fun j _ hj => congrArg _ (of_not_not fun hne => hj (h j hne))

private def dropBit (x : Word (n+1)) : Word n := fun i => x i.succ

private theorem dropBit_mem {x y : Word (n+1)} (h : hammingDist x y = 1) :
    dropBit x ∈ ball (dropBit y) := by
  obtain ⟨i, _, hu⟩ := dist_one.mp h
  rw [mem_ball, hammingDist, card_le_one_iff]
  intro j k hj hk
  exact Fin.succ_inj.mp ((hu j.succ (mem_filter.mp hj).2).trans (hu k.succ (mem_filter.mp hk).2).symm)

/-- Encode a word by parity and its tail, then apply the two prescribed permutations. -/
theorem contains_cube {V : Type*} {G : SimpleGraph V} (e : Bool × Word n ≃ V)
    (f g : Equiv.Perm (Word n))
    (h : ∀ y, ∀ x ∈ ball y, G.Adj (e (false, f x)) (e (true, g y))) :
    (SimpleGraph.hypercube (n+1)).IsContained G := by
  let φ (x : Word (n+1)) := e (parity x, if parity x then g (dropBit x) else f (dropBit x))
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro x y hxy
    change hammingDist x y = 1 at hxy
    obtain ⟨i, hi, hu⟩ := dist_one.mp hxy
    have hp := mt (parity_eq i hu).mp hi
    have hm := dropBit_mem hxy
    change G.Adj (φ x) (φ y)
    unfold φ
    rw [Bool.eq_not_of_ne hp]
    cases parity y
    · exact (h _ _ (mem_ball_comm.mp hm)).symm
    · exact h _ _ hm
  · intro x y he
    change φ x = φ y at he
    obtain ⟨hp, hv⟩ := Prod.mk.inj (e.injective he)
    rw [hp] at hv
    have ht : dropBit x = dropBit y := by split at hv <;> simpa using hv
    have hz (j) (hj : x j ≠ y j) : j = 0 := by
      cases j using Fin.cases
      · rfl
      · exact (hj (congrFun ht _)).elim
    funext j
    by_contra hn
    exact hn (by rw [hz j hn]; exact (parity_eq 0 hz).mp hp)

/-- The two-sided bound on the fraction of missing neighbors. -/
def Dense {W : Type} [Fintype W] (η : ℝ) (R : W → W → Prop) : Prop :=
  (∀ x, mass {y | ¬ R x y} ≤ η) ∧ (∀ y, mass {x | ¬ R x y} ≤ η)

def Placement (n : ℕ) (η : ℝ) : Prop :=
  ∀ R : Word n → Word n → Prop, Dense η R →
    ∃ f g : Equiv.Perm (Word n), ∀ y, ∀ x ∈ ball y, R (f x) (g y)

/-- It suffices to prove the bipartite placement theorem eventually.
Shrinking the constant disposes of the entire finite range at once. -/
theorem reduce {η : ℝ} (hη : 0 < η) (N : ℕ) (hp : ∀ n ≥ N, Placement n η) :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  let c := min (η / 2) (1 / 2 ^ N)
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro n G _ hG
  have hn : N < n := by
    by_contra! h
    let v : Fin (2 ^ n) := ⟨0, by positivity⟩
    have hdeg : (G.degree v : ℝ) + 1 ≤ 2 ^ n := by
      exact_mod_cast (show G.degree v + 1 ≤ 2 ^ n from by
        simpa using Nat.succ_le_of_lt (G.degree_lt_card_verts v))
    have hb : c * 2 ^ n ≤ 1 := calc
      _ ≤ c * 2 ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h)
        (by unfold c; positivity)
      _ ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [hG v]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let e : Bool × Word k ≃ Fin (2 ^ (k + 1)) :=
    Fintype.equivOfCardEq (by simp [pow_succ, mul_comm])
  let R (x y : Word k) := G.Adj (e (false,x)) (e (true,y))
  have bound (b : Bool) (v : Fin (2 ^ (k+1))) :
      mass {x | ¬ G.Adj v (e (b,x))} ≤ η := by
    let S := univ.filter fun x => ¬ G.Adj v (e (b,x))
    have hm : #S ≤ #(G.neighborFinset v)ᶜ :=
      card_le_card_of_injOn (fun x => e (b,x))
        (fun x hx => by simpa using (mem_filter.mp hx).2)
        (fun _ _ _ _ he => (Prod.mk.inj (e.injective he)).2)
    rw [card_compl, G.card_neighborFinset_eq_degree,
      Nat.le_sub_iff_add_le (G.degree_lt_card_verts v).le, Fintype.card_fin] at hm
    have hc : (#S : ℝ) + G.degree v ≤ 2^(k+1) := by exact_mod_cast hm
    change mass S ≤ η
    rw [mass, card_word, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    have hv := hG v
    rw [pow_succ (2 : ℝ)] at hv hc
    linarith [mul_le_mul_of_nonneg_right (show c ≤ η / 2 from min_le_left ..)
      (by positivity : (0:ℝ) ≤ 2^k)]
  have hd : Dense η R := ⟨fun x => by simpa only [R] using bound true (e (false,x)),
    fun y => by simpa only [R, G.adj_comm (e (true,y))] using bound false (e (true,y))⟩
  obtain ⟨f,g,hfg⟩ := hp k (by omega) R hd
  exact contains_cube e f g hfg

end DenseCube
