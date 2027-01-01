/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The fixed tests in §3 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree*.
-/

namespace DenseCube
open Finset
open scoped Classical BigOperators
noncomputable section

variable {W : Type} [Fintype W]

/-- Fraction of the finite space occupied by a set. -/
def mass (s : Finset W) : ℝ := s.card / (Fintype.card W : ℝ)

abbrev eventMass (A : W → Prop) := mass (univ.filter A)

theorem mass_mono {s t : Finset W} (h : s ⊆ t) : mass s ≤ mass t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity)

theorem mass_lt [Nonempty W] {s t : Finset W} (h : #s < #t) : mass s < mass t :=
  (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < Fintype.card W)).mpr (Nat.cast_lt.mpr h)

theorem mass_le_one [Nonempty W] (s : Finset W) : mass s ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < Fintype.card W)).mpr (Nat.cast_le.mpr s.card_le_univ)

/-- The columns compatible with all first-side labels prescribed by the row. -/
def support (R : W → W → Prop) (B : W → Finset W) (f : W → W) (y : W) : Finset W :=
  univ.filter fun v => ∀ x ∈ B y, R (f x) v

@[simp] theorem mem_support {R : W → W → Prop} {B : W → Finset W} {f : W → W}
    {y v : W} : v ∈ support R B f y ↔ ∀ x ∈ B y, R (f x) v := by
  simp [support]

theorem support_local {R : W → W → Prop} {B : W → Finset W} {f g : W → W}
    {y : W} (h : ∀ x ∈ B y, f x = g x) : support R B f y = support R B g y := by
  ext v
  simp only [mem_support]
  exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]

variable [DecidableEq W]

@[simp] theorem mass_compl [Nonempty W] (s : Finset W) : mass sᶜ = 1 - mass s := by
  rw [mass, mass, card_compl, Nat.cast_sub s.card_le_univ, sub_div, div_self (by positivity)]

theorem mass_expect (s : Finset W) : mass s = 𝔼 x, if x ∈ s then (1 : ℝ) else 0 := by
  simp [mass, Fintype.expect_eq_sum_div_card]

theorem mass_union_le (s t : Finset W) : mass (s ∪ t) ≤ mass s + mass t := by
  rw [mass, mass, mass, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le s t) (by positivity)

theorem mass_biUnion_le {α : Type} (I : Finset α) (T : α → Finset W) :
    mass (I.biUnion T) ≤ ∑ i ∈ I, mass (T i) := by
  simp only [mass, div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card_biUnion_le

private theorem mass_union (s t : Finset W) : mass (s ∪ t) = mass (s \ t) + mass t := by
  rw [mass, mass, mass, ← add_div, ← Nat.cast_add, card_sdiff_add_card]

/-- A rectangular array of labels describes a test before any permutation is chosen. -/
def hallTests (R : W → W → Prop) (k Q : ℕ) : Finset (Finset W) :=
  univ.image fun f : Fin Q → Fin k → W =>
    (univ.biUnion fun i => univ.filter fun v => ∀ j, R (f i j) v)ᶜ

theorem card_hallTests_le (R : W → W → Prop) (k Q : ℕ) :
    #(hallTests R k Q) ≤ Fintype.card W ^ (k*Q) :=
  card_image_le.trans (by simp [pow_mul])

omit [Fintype W] in
/-- Pad any nonempty set to a tuple of prescribed length by repetitions. -/
theorem pad {T : Finset W} {k : ℕ} (ht : T.Nonempty) (hk : #T ≤ k) :
    ∃ a : Fin k → W, univ.image a = T := by
  let _ := ht.to_subtype
  obtain ⟨e⟩ : Nonempty (↥T ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  refine ⟨Subtype.val ∘ Function.invFun e, ?_⟩
  rw [← image_image, image_univ_of_surjective (Function.invFun_surjective e.injective)]
  ext y; simp

/-- Row and column coverage together with the fixed tests imply Hall's condition. -/
theorem exists_perm_of_support_tests [Nonempty W] (R : W → W → Prop)
    (B : W → Finset W) (f : W → W) (k Q : ℕ) (d q : ℝ)
    (hne : ∀ y, (B y).Nonempty) (hk : ∀ y, #(B y) ≤ k)
    (hq : 0 < q) (hqd : q ≤ d) (hQ : 1 ≤ q * Q)
    (hrow : ∀ y, d ≤ mass (support R B f y))
    (hcol : ∀ v, eventMass (fun y => v ∉ support R B f y) ≤ 1 - d)
    (htest : ∀ U ∈ hallTests R k Q, d ≤ 1 - mass U → 1 - mass U ≤ 1 - d →
      mass {y | mass (support R B f y ∩ U) < q} ≤ 1 - mass U) :
    ∃ g : Equiv.Perm W, ∀ y, ∀ x ∈ B y, R (f x) (g y) := by
  let H := support R B f
  suffices h : ∀ S : Finset W, S.card ≤ (S.biUnion H).card by
    obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' H).mp h
    exact ⟨Equiv.ofBijective g hg.bijective_of_finite, fun y => mem_support.mp (hmem y)⟩
  intro S
  by_contra! h
  obtain ⟨v, hvS, hv⟩ := exists_mem_notMem_of_card_lt_card h
  have hcol' : mass S ≤ 1 - d := by
    refine le_trans (mass_mono ?_) (hcol v)
    intro y hy
    simp only [mem_filter, mem_univ, true_and]
    exact fun hvy => hv (mem_biUnion.mpr ⟨y,hy,hvy⟩)
  -- Maximize the number of rows covering at least q per row on average.
  let C := S.powerset.filter fun T => q * T.card ≤ mass (T.biUnion H)
  have h₁ : {v} ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hvS), by simpa [H] using hqd.trans (hrow v)⟩
  obtain ⟨T, ht, hmax⟩ := C.exists_max_image card ⟨_, h₁⟩
  obtain ⟨hsub, hgain⟩ := mem_filter.mp ht
  have hTS := mem_powerset.mp hsub
  have hpos : 0 < T.card := by simpa using hmax _ h₁
  have hT := card_pos.mp hpos
  have hbad (y) (hy : y ∈ S) : mass (H y ∩ (T.biUnion H)ᶜ) < q := by
    rw [← Finset.sdiff_eq_inter_compl]
    by_cases hyt : y ∈ T
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem H hyt)]
      simpa [mass] using hq
    by_contra! hnew
    have hi : insert y T ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hTS), ?_⟩
      rw [card_insert_of_notMem hyt, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        add_comm, biUnion_insert, mass_union]
      exact add_le_add hnew hgain
    exact Nat.not_succ_le_self T.card (by simpa only [card_insert_of_notMem hyt] using hmax _ hi)
  have hlt := (mass_mono (biUnion_subset_biUnion_of_subset_left H hTS)).trans_lt (mass_lt h)
  have hlen : T.card < Q := Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ hq).mp
    (hgain.trans_lt (hlt.trans_le ((mass_le_one S).trans hQ))))
  have hit : (T.biUnion H)ᶜ ∈ hallTests R k Q := by
    obtain ⟨a, ha⟩ := pad hT hlen.le
    choose u hu using fun y => pad (hne y) (hk y)
    refine mem_image.mpr ⟨fun i j => f (u (a i) j), mem_univ _, ?_⟩
    rw [← ha]
    ext v
    simp [H, mem_support, ← hu]
  have hu := htest _ hit
  rw [mass_compl, sub_sub_cancel] at hu
  obtain ⟨x, hx⟩ := hT
  have hlo := (hrow x).trans (mass_mono (subset_biUnion_of_mem H hx))
  refine hlt.not_ge (le_trans ?_ (hu hlo (hlt.le.trans hcol')))
  exact mass_mono fun y hy => mem_filter.mpr ⟨mem_univ _, hbad y hy⟩

end
end DenseCube
