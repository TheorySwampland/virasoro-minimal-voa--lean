/-
The singleton collapse argument extends the one in TwoSeriesGenIncl.lean
of LeanVOA faedf8eb (Copyright (c) 2026 Fedor K. Popov. All rights reserved).
Released under the Apache 2.0 license in VOA/LICENSE.
Here the full inclusion is proved for every positive index, including
constant polynomials in zero variables, without a degree window.
-/
import VOA.Examples.TwoSeriesGenInclPolynomial

namespace Atlas28.Jet

open VOA.TwoSeries VOA.TwoSeries.JetPoincareArr VOA.TwoSeries.JetPoincareVdm
open MvPolynomial Finset

theorem one : ArrangementInclusion 1 := by
  intro k N f _ hL hV
  have hf : f = 0 := by
    by_cases h : 0 < k
    · let i : Fin k := ⟨0, h⟩
      have hx := hV {i} (card_singleton i) i (mem_singleton_self i)
      have hid : collapseTo i ({i} : Finset (Fin k)) = id := funext fun j => by
        simp only [collapseTo, mem_singleton, id]
        split_ifs with hj
        · exact hj.symm
        · rfl
      rwa [hid, rename_id_apply] at hx
    · have hbot : Lid k N = ⊥ := by
        apply bot_unique
        rw [Lid, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact (h (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim
      rwa [hbot, Submodule.mem_bot] at hL
  rw [hf]
  exact Submodule.zero_mem _

theorem all {n : ℕ} (hn : 1 ≤ n) : ArrangementInclusion n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [show n = 1 by omega]
    exact one
  · exact GenIncl.arrangementInclusion h

end Atlas28.Jet

#print VOA.TwoSeries.JetPoincareArr.ArrangementInclusion
#check @Atlas28.Jet.all
#print axioms VOA.TwoSeries.GenIncl.exists_blocks_of_not_win
#print axioms VOA.TwoSeries.GenIncl.genInclusion
#print axioms VOA.TwoSeries.GenIncl.arrangementInclusion
#print axioms VOA.TwoSeries.GenIncl.symArrangementInclusion
#print axioms Atlas28.Jet.one
#print axioms Atlas28.Jet.all
