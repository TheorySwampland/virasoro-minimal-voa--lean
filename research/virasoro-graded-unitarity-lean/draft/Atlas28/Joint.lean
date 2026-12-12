/-
The span-induction argument adapts VOA/Examples/AffineSl2BelowCriticalNoWall.lean,
lines 151–162, LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
The version below uses the bilinear adjoint and the actual simple quotient.
-/
import Atlas28.Creation
import VOA.Examples.TwoSeriesHodgeGoodness

/-!
# Trivial positive-current kernel in positive weight

Apply the homogeneous creation result directly to the simple quotient.
Its normalized fully invariant form separates each grade by simplicity.
-/

noncomputable section
namespace Atlas28

open VOA VOA.TwoSeries VOA.AffineVOA VOA.AffineSl2GeneralRigidity
open VOA.VertexOperatorAlgebra

variable (L : CosetLevels)

local notation "I" => QuotVOA.maxGradedIdeal (universal L.kA L.aNoncritical)

/-- No assumption on the filtration or on the signs of its layers. -/
theorem actual_joint_grade {h : ℤ} (hh : 0 < h) {x : ASpace L}
    (hx : x ∈ (AVOA L).grading h)
    (hkill : ∀ a (n : ℕ), 0 < n → aMode L a n x = 0) :
    x = 0 :=
  wakimoto_joint (affineForm L) (simple_isSimple L.kA L.aNoncritical)
    (canonicalInvariantForm_isFullyInvariant (simple_vacuum_ne_zero L.kA L.aNoncritical)
      (simple_quasiPrimary L.kA L.aNoncritical))
    (simpleForm_normalized L.kA L.aNoncritical) (k := L.kA) (I).mkQ (aMode L)
    (fun _ => rfl) (aMode_mkQ L) (aMode_adj L) hh hx hkill

/-- Exactly the `joint` field of `Atlas28.CurrentData` for the two-series affine factor. -/
theorem actual_joint (p h : ℕ) (hh : 0 < h) :
    ∀ x ∈ (affineFlag L).piece p h,
      (∀ a (n : ℕ), 0 < n → aMode L a n x = 0) → x = 0 := by
  intro x hx
  exact actual_joint_grade L (h := h) (by exact_mod_cast hh) ((affineFlag L).le_grading p h hx)

end Atlas28

#print axioms Atlas28.actual_joint
