/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 keeps the three dual-number vacuum pairing declarations.
-- The Virasoro deformation application is independent of the affine proof.
import VOA.Core.BilinearForm
import VOA.Core.DeformationCentralModes

namespace VOA.VirDeformModes.NormalOrdering
open Module (End)
open VertexOperatorAlgebra Deform TrivSqZeroExt Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V}

/-- Pair each coordinate with the ordinary vacuum and package the results as
a dual number. This uses an ordinary invariant form on the original algebra. -/
noncomputable def vacuumPair (B : InvariantForm W) : (V × V) →ₗ[ℂ] DualNumber ℂ where
  toFun x := inl (B.form W.vacuum x.1) + inr (B.form W.vacuum x.2)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- The coordinate formula for the dual-number vacuum pairing. -/
theorem vacuumPair_apply (B : InvariantForm W) (x : V × V) :
    vacuumPair B x = inl (B.form W.vacuum x.1) + inr (B.form W.vacuum x.2) := rfl

/-- Pairing intertwines actual dual-scalar block action with multiplication
of dual numbers, by ordinary bilinearity in each coordinate. -/
theorem vacuumPair_scalar (B : InvariantForm W) (z : DualNumber ℂ) (x : V × V) :
    vacuumPair B (dualScalarAction z x) = z * vacuumPair B x := by
  ext <;> simp [vacuumPair_apply, dualScalarAction_apply, smul_eq_mul] <;> ring

end VOA.VirDeformModes.NormalOrdering
