/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
import VOA.Examples.AffineSl2Singular

-- Atlas 28 retains only general zero-mode charge relations.
open Module (End)
open VOA VOA.AffineVOA VOA.AffineLie VOA.Sl2Sing

namespace VOA.Sl2SingLY

/-! ## §1  The Cartan charge -/

/-- `h₀` kills the vacuum, written as a charge-`0` eigenvalue equation. -/
theorem H0_vac (k : ℂ) : J k colH 0 (vacuumA k) = (0 : ℂ) • vacuumA k := by
  rw [H_vac0, zero_smul]

/-- Adding an `e`-mode raises the Cartan charge by `2`. -/
theorem H0_E {k : ℂ} {v : WakModule k} {q : ℂ} (m : ℤ)
    (hv : J k colH 0 v = q • v) (r : ℂ) (hr : q + 2 = r) :
    J k colH 0 (J k colE m v) = r • J k colE m v := by
  subst hr
  rw [HEs k 0 m m (zero_add m), hv, map_smul]
  module

/-- Adding an `f`-mode lowers the Cartan charge by `2`. -/
theorem H0_F {k : ℂ} {v : WakModule k} {q : ℂ} (m : ℤ)
    (hv : J k colH 0 v = q • v) (r : ℂ) (hr : q - 2 = r) :
    J k colH 0 (J k colF m v) = r • J k colF m v := by
  subst hr
  rw [HFs k 0 m m (zero_add m), hv, map_smul]
  module

/-- Adding an `h`-mode (of nonzero mode index) leaves the Cartan charge unchanged. -/
theorem H0_H {k : ℂ} {v : WakModule k} {q : ℂ} (m : ℤ) (hm : m ≠ 0)
    (hv : J k colH 0 v = q • v) :
    J k colH 0 (J k colH m v) = q • J k colH m v := by
  rw [HHs k 0 m (by omega), hv, map_smul]


end VOA.Sl2SingLY
