/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 split from InvariantFormRadical.lean, retaining the original declarations.
import VOA.Core.BilinearForm

namespace VOA

open VOA.VertexOperatorAlgebra

namespace LiRadical

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}

variable (B : InvariantForm W) in
/-- The **level-`n` Gram form**: `B` restricted to `𝒱ₙ × 𝒱ₙ`.  Its matrix in any basis of `𝒱ₙ`
is the level-`n` Gram matrix whose determinant the Kac formula computes. -/
def gradedForm (n : ℤ) : LinearMap.BilinForm ℂ (W.grading n) :=
  B.form.compl₁₂ (W.grading n).subtype (W.grading n).subtype

@[simp] theorem gradedForm_apply (B : InvariantForm W) (n : ℤ) (a b : W.grading n) :
    gradedForm B n a b = B.form (a : 𝒱) (b : 𝒱) := rfl

end LiRadical

end VOA
