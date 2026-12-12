/-
The span-induction argument adapts VOA/Examples/AffineSl2BelowCriticalNoWall.lean,
lines 151–162, LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
The version below uses the bilinear adjoint and the actual simple quotient.
-/
import VOA.Examples.TwoSeriesHodgeGoodness
import VOA.Examples.AffineSl2BelowCriticalFlag
import VOA.Examples.AffineSl2JointGram
import VOA.Examples.ConcreteHodgeSymmetry

/-!
# Trivial positive-current kernel in positive weight

A homogeneous lift of the vector pairs to zero against every creation image.
The positive-mode hypothesis is used only in the quotient. Li's levelwise
radical theorem then puts the lift in the maximal graded ideal.
-/

noncomputable section

namespace Atlas28

open VOA VOA.TwoSeries VOA.AffineVOA VOA.AffineSl2GeneralRigidity
open VOA.AffineSl2BelowCritical VOA.ConcreteHodge

variable (L : CosetLevels)

local notation "I" => QuotVOA.maxGradedIdeal (universal L.kA L.aNoncritical)

/-- No assumption on the filtration or on the signs of its layers. -/
theorem actual_joint_grade {h : ℤ} (hh : 0 < h) {x : ASpace L}
    (hx : x ∈ (AVOA L).grading h)
    (hkill : ∀ a (n : ℕ), 0 < n → aMode L a n x = 0) :
    x = 0 := by
  change x ∈ ((universal L.kA L.aNoncritical).grading h).map (I).mkQ at hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply (LiRadical.mem_maxGradedIdeal_iff_grading
    (universalForm_invariant L.kA L.aNoncritical)
    (universalForm_normalized L.kA L.aNoncritical) hv).mpr
  intro y hy
  have hspan := grading_le_span_creation L.aNoncritical hh hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, n, w, hn, _, rfl⟩ := hz
    rw [← simpleForm_mkQ L.kA L.aNoncritical, ← aMode_mkQ L]
    change (affineForm L).form ((I).mkQ v) (aMode L a (-(n : ℤ)) ((I).mkQ w)) = 0
    calc
      _ = -(affineForm L).form (aMode L a n ((I).mkQ v)) ((I).mkQ w) := by
        rw [aMode_adj L, neg_neg]
      _ = 0 := by rw [hkill a n hn, map_zero, LinearMap.zero_apply, neg_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- Exactly the `joint` field of `Atlas28.CurrentData` for the two-series affine factor. -/
theorem actual_joint (p h : ℕ) (hh : 0 < h) :
    ∀ x ∈ (affineFlag L).piece p h,
      (∀ a (n : ℕ), 0 < n → aMode L a n x = 0) → x = 0 := by
  intro x hx
  exact actual_joint_grade L (h := h) (by exact_mod_cast hh) ((affineFlag L).le_grading p h hx)

end Atlas28

#print axioms Atlas28.actual_joint
