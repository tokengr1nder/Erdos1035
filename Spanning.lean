/-
Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer proved this result
in "Spanning hypercubes in graphs of high minimum degree", Theorem 1 (2026).
They also gave the original Lean proof. This is an independent formalization
of their mathematical argument from the paper.
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Statement from FormalConjectures/ErdosProblems/1035.lean at d3dbc6f.
-- Replaced the conjecture attributes and placeholder with a proof.
/-
The Apache notice above covers the Formal Conjectures statement.
The proof and other original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Spanning.Selection
public import Spanning.Clocks

@[expose] public section

namespace DenseCube
open Scale

/-- The bipartite assertion for the large dimensions. -/
theorem large_placement {D n : ℕ} (hD : D = 2^64) (hn : D^16 ≤ n) : Placement n (η D) := by
  classical
  intro R hd
  have h : 2 ≤ D := by omega
  have hn' : D ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) D).trans hn
  let L := Nat.log D n
  have u : Large D n L := ⟨hD, hn, Nat.pow_log_le_self _ (by omega), Nat.lt_pow_succ_log_self h _⟩
  have hs := tailRate_sum hD (L+1)
  obtain ⟨w⟩ := exists_clockData u
  have hC : 48 * D^4 * D^2 ≤ D^7 := by rw [hD]; norm_num
  have hc : (∑ j ∈ Finset.range (L+1), Real.exp (-((D^9 : ℕ) : ℝ) * D^j / 2)) ≤ 1/4 := by
    refine le_trans (Finset.sum_le_sum ?_) (hs.trans (by norm_num))
    intro j _
    apply Real.exp_le_exp.mpr
    have hp : (200 : ℝ) ≤ ((D^9 : ℕ) : ℝ) := by rw [hD]; norm_num
    linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg (Nat.cast_nonneg D) j)]
  obtain ⟨r⟩ := exists_reservoir hd.2 (by linarith only [u.eta_lt]) u.small (D^7) hc
  exact assemble (w.windows (by omega) u.levels hC) r u hd

end DenseCube

namespace Erdos1035
open DenseCube

theorem erdos_1035 :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2^64 := ⟨_, rfl⟩
  have h : 0 < D := by omega
  exact reduce (η := Scale.η D) (by unfold Scale.η; positivity) (D^16)
    (fun _ hn => large_placement hD hn)

end Erdos1035
