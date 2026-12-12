/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains the three general counting lemmas.
import VOA.Classification.COne.FeiginFuchsLower
import VOA.Examples.RRLowerPartition

open Finset

noncomputable section

namespace VOA.RRLower.LYGram

open VOA.InverseDS.VirasoroVerma VOA.Classification.COne

/-- `FFLower.pp` (Verma partition count) agrees with `RRLower.pp`. -/
theorem ffpp_eq (k : ℕ) : (VOA.Classification.COne.FFLower.pp k : ℤ) = pp (k : ℤ) := by
  rw [pp_eq_card, VOA.Classification.COne.FFLower.pp, card_vermaPartitions_eq]

/-- The term of a Kac-label sum, cast to `ℤ`. -/
theorem term_cast (L : ℕ) (x : Fin L × Fin L) (hx : x ∈ kacLabels L) (e : ℕ) :
    ((VOA.Classification.COne.FFLower.pp (L - (x.1.val + 1) * (x.2.val + 1)) * e : ℕ) : ℤ) =
      pp ((L : ℤ) - ((x.1.val : ℤ) + 1) * ((x.2.val : ℤ) + 1)) * e := by
  have hmem := (Finset.mem_filter.mp hx).2
  push_cast
  rw [ffpp_eq, Nat.cast_sub hmem]
  push_cast
  ring

theorem sgn_split (k X : ℤ) :
    sgn k * X = (if k = 0 then X else 0) -
      ((if k % 2 ≠ 0 ∧ k ≤ -1 then X else 0) + (if k % 2 ≠ 0 ∧ 1 ≤ k then X else 0)) +
      ((if k % 2 = 0 ∧ k ≤ -2 then X else 0) + (if k % 2 = 0 ∧ 2 ≤ k then X else 0)) := by
  unfold sgn
  split_ifs <;> omega

end VOA.RRLower.LYGram
end
