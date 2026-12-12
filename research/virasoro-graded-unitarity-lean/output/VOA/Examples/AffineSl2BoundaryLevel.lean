/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
-- Atlas 28 moves the following arithmetic from AffineSl2BoundarySingularFamily.
-- The declarations, proofs and namespace are unchanged.
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VOA.AffineSl2BoundarySingularFamily
noncomputable section

/-! ## Boundary arithmetic -/

/-- The odd denominator `p=2n+1` of the `n`th boundary level. -/
def denominator (n : ℕ) : ℕ := 2 * n + 1

/-- The `n`th boundary affine level. -/
def level (n : ℕ) : ℂ := -2 + 2 / (denominator n : ℂ)

@[simp] theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  simp [denominator]

theorem denominator_cast_ne_zero (n : ℕ) : (denominator n : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (denominator_pos n))

@[simp] theorem level_add_two (n : ℕ) : level n + 2 = 2 / (denominator n : ℂ) := by
  rw [level]
  ring

/-- Every boundary level is noncritical. -/
theorem level_noncritical (n : ℕ) : level n + 2 ≠ 0 := by
  rw [level_add_two]
  exact div_ne_zero (by norm_num) (denominator_cast_ne_zero n)

/-- Every boundary level with odd denominator at least three is nonzero.  This is the exact
extra coefficient hypothesis used by the boundary-specific Wakimoto triangularity route. -/
theorem level_ne_zero {n : ℕ} (hn : 1 ≤ n) : level n ≠ 0 := by
  rw [level]
  intro h
  have hden : (denominator n : ℂ) ≠ 0 := denominator_cast_ne_zero n
  field_simp [hden] at h
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (zero_lt_one.trans_le hn))
  apply hn0
  simpa [denominator] using! h

@[simp] theorem level_one : level 1 = (-4 / 3 : ℂ) := by
  norm_num [level, denominator]

@[simp] theorem level_two : level 2 = (-8 / 5 : ℂ) := by
  norm_num [level, denominator]

end
end VOA.AffineSl2BoundarySingularFamily
