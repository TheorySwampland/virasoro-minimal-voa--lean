/-
The creation span argument is adapted from AffineSl2BelowCriticalFlag.lean
and AffineSl2JointPBW.lean in LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in VOA/LICENSE.
The version here uses the integer grading of the current representation
directly and passes to the target invariant form on each grade.
-/
import Atlas28.Separation
import VOA.Examples.AffineSl2Assembly

/-!
# The positive-current kernel on a simple affine image

The homogeneous spanning theorem is used before quotienting. Only a
normalized invariant form on the simple target enters the argument.
-/

set_option maxSynthPendingDepth 3
namespace Atlas28
open VOA VOA.VertexOperatorAlgebra VOA.AffineVOA

theorem creation_weight (k : ℂ) (w : List (Fin 3 × ℕ)) :
    wordStateA k w ∈ gradingZA k (wordDegA w) := by
  induction w with
  | nil => exact vacuumA_mem_gradingZA_zero k
  | cons b w ih =>
    rw [wordStateA_cons, wordDegA_cons, show (b.2 : ℤ) + 1 + wordDegA w =
      wordDegA w - (-(b.2 : ℤ) - 1) by omega]
    exact J_mem_gradingZA k b.1 _ _ ih

theorem creation_span (k : ℂ) {n : ℤ} (hn : 0 < n) :
    gradingZA k n ≤ Submodule.span ℂ
      {x | ∃ (a : Fin 3) (m : ℕ) (y : WakModule k), 0 < m ∧
        y ∈ gradingZA k (n - m) ∧ x = J k a (-(m : ℤ)) y} := by
  refine (gradingZA_le_hspan k n).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨l, hl, rfl⟩
  cases l with
  | nil => rw [wordDegA_nil] at hl; omega
  | cons b w =>
    rw [wordDegA_cons] at hl
    refine Submodule.subset_span ⟨b.1, b.2 + 1, wordStateA k w, by omega, ?_, ?_⟩
    · rw [show n - ((b.2 + 1 : ℕ) : ℤ) = wordDegA w by omega]
      exact creation_weight k w
    · rw [wordStateA_cons, show -((b.2 + 1 : ℕ) : ℤ) = -(b.2 : ℤ) - 1 by omega]

theorem wakimoto_joint {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} (B : InvariantForm W)
    (hs : W.IsSimple) (hi : B.IsFullyInvariant) (hn : B.Normalized)
    {k : ℂ} (π : WakModule k →ₗ[ℂ] V) (N : Fin 3 → ℤ → Module.End ℂ V)
    (grade : ∀ n, W.grading n = (gradingZA k n).map π)
    (intertwine : ∀ a n x, N a n (π x) = π (J k a n x))
    (adj : ∀ a (n : ℤ) x y, B.form (N a n x) y = -B.form x (N a (-n) y))
    {h : ℤ} (hh : 0 < h) {x : V} (hx : x ∈ W.grading h)
    (hkill : ∀ a (n : ℕ), 0 < n → N a n x = 0) : x = 0 :=
  simple_joint B hs hi hn (gradingZA k) π (J k) N grade (creation_span k)
    intertwine adj hh hx hkill

end Atlas28

#check @Atlas28.creation_span
#check @Atlas28.wakimoto_joint
#print axioms VOA.AffineVOA.gradingZA_le_hspan
#print axioms Atlas28.creation_span
#print axioms Atlas28.wakimoto_joint
