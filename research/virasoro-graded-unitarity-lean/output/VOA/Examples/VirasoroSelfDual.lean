/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Leonardo Rastelli
-/
import VOA.Examples.VirasoroSimple
import VOA.Examples.LeeYangRigidity

-- Modified for Atlas 28. Only the grading and quasi-primary lemmas are required
-- here. The separate SelfDual instance and its StronglyRational import are omitted.

namespace VOA

namespace VirSimple

variable (c : ℂ)

/-- `L(c,0)₁ = 0`: the weight-one space of the simple Virasoro VOA vanishes, because it is the
image of `V(c,0)₁ = 0` under the quotient map. -/
theorem virasoroSimple_grading_one : (virasoroSimple c).grading 1 = ⊥ := by
  have h : (VirModule.virasoroVOA c).grading 1 = ⊥ := VirModule.gradingVir_one c
  rw [virasoroSimple_grading, h, Submodule.map_bot]

/-- **`L(c,0)` is of strong CFT type** (Dong–Mason, arXiv:math/0201318v1, §2, eq. (2.2)):
`L₁𝒱₁ = 0`, here vacuously since `𝒱₁ = 0`. -/
theorem virasoroSimple_qp :
    ∀ v, v ∈ (virasoroSimple c).grading 1 → (virasoroSimple c).L 1 v = 0 := by
  intro v hv
  rw [virasoroSimple_grading_one c, Submodule.mem_bot] at hv
  rw [hv, map_zero]

end VirSimple

end VOA
