import Atlas28.Connection
import VOA.Core.InvariantFormRadical

/-!
# Separation and the positive-current kernel on a simple VOA

Li's radical criterion applies directly to the target of a homogeneous
surjection. No formula relating its pairing to one on the source is needed.
-/

set_option maxSynthPendingDepth 3
namespace Atlas28
open VOA VOA.VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} (B : InvariantForm W)

/-- A normalized fully invariant form on a simple VOA separates each
grade. This does not assume any sign or filtration. -/
theorem simple_separates (hs : W.IsSimple) (hi : B.IsFullyInvariant)
    (hn : B.Normalized) {h : ℤ} {x : V} (hx : x ∈ W.grading h)
    (ho : ∀ y ∈ W.grading h, B.form x y = 0) : x = 0 := by
  have hrad := (LiRadical.isSimple_iff_leftRadical_eq_bot hi hn).mp hs
  have hm := (LiRadical.mem_maxGradedIdeal_iff_grading hi hn hx).mpr ho
  rwa [← LiRadical.leftRadical_eq_maxGradedIdeal hi hn, hrad, Submodule.mem_bot] at hm

/-- If a graded current representation covers the simple VOA and its
positive grades are spanned by creation images, then no nonzero vector
of positive grade is killed by all strictly positive modes. -/
theorem simple_joint (hs : W.IsSimple) (hi : B.IsFullyInvariant)
    (hn : B.Normalized) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (S : ℤ → Submodule ℂ U) (π : U →ₗ[ℂ] V)
    (J : Fin 3 → ℤ → Module.End ℂ U) (M : Fin 3 → ℤ → Module.End ℂ V)
    (grade : ∀ n, W.grading n = (S n).map π)
    (creation : ∀ {n : ℤ}, 0 < n → S n ≤ Submodule.span ℂ
      {x | ∃ (a : Fin 3) (m : ℕ) (y : U), 0 < m ∧
        y ∈ S (n-m) ∧ x = J a (-(m : ℤ)) y})
    (intertwine : ∀ a n x, M a n (π x) = π (J a n x))
    (adj : ∀ a (n : ℤ) x y, B.form (M a n x) y = -B.form x (M a (-n) y))
    {h : ℤ} (hh : 0 < h) {x : V} (hx : x ∈ W.grading h)
    (hkill : ∀ a (n : ℕ), 0 < n → M a n x = 0) : x = 0 := by
  rw [grade] at hx
  refine Connection.joint_kernel B S π J M creation ?_ intertwine adj hh hx hkill
  intro n v hv ho
  refine simple_separates B hs hi hn (h := n) ?_ ?_
  · rw [grade]
    exact Submodule.mem_map_of_mem hv
  · intro y hy
    rw [grade] at hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    exact ho w hw

end Atlas28

#check @Atlas28.simple_separates
#check @Atlas28.simple_joint
#print axioms VOA.LiRadical.isSimple_iff_leftRadical_eq_bot
#print axioms VOA.LiRadical.mem_maxGradedIdeal_iff_grading
#print axioms Atlas28.simple_separates
#print axioms Atlas28.simple_joint
