/-
The occupied-weight argument adapts VOA.Modules.ZhuPolynomialSimplicity,
Copyright (c) 2026 Fedor K. Popov, Apache License 2.0 (see VOA/LICENSE).
Changed here to work in a graded subspace directly and to prove the mode
claim without constructing an ordinary module or using Zhu's algebra.
-/
import VOA.Core.QuotientVOA

/-!
# A bottom vector for graded current-stable subspaces

Take the least occupied grade of the subspace itself. A positive current
mode preserves the subspace and strictly lowers that grade. This also
applies to the descended currents on a singular quotient.
-/

namespace Atlas28
open VOA

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem bottom_grade (W : VertexOperatorAlgebra V) (Q : Submodule ℂ V)
    (hgr : QuotVOA.IsGradedIdeal W Q) (hne : Q ≠ ⊥) :
    ∃ n : ℤ, Q ⊓ W.grading n ≠ ⊥ ∧ ∀ m : ℤ, m < n → Q ⊓ W.grading m = ⊥ := by
  classical
  have hex : ∃ n : ℤ, Q ⊓ W.grading n ≠ ⊥ := by
    by_contra! h
    apply hne
    rw [hgr]
    exact iSup_eq_bot.mpr h
  have hexNat : ∃ n : ℕ, Q ⊓ W.grading n ≠ ⊥ := by
    obtain ⟨n, hn⟩ := hex
    have hn0 : 0 ≤ n := by
      by_contra hneg
      apply hn
      rw [W.positivity n (not_le.mp hneg), inf_bot_eq]
    exact ⟨n.toNat, by rwa [Int.toNat_of_nonneg hn0]⟩
  refine ⟨Nat.find hexNat, Nat.find_spec hexNat, ?_⟩
  intro m hm
  by_cases hm0 : m < 0
  · rw [W.positivity m hm0, inf_bot_eq]
  have hmin := Nat.find_min hexNat (show m.toNat < Nat.find hexNat by omega)
  rw [Int.toNat_of_nonneg (not_lt.mp hm0)] at hmin
  exact not_not.mp hmin

theorem current_bottom {ι : Type*} (W : VertexOperatorAlgebra V) (Q : Submodule ℂ V)
    (hgr : QuotVOA.IsGradedIdeal W Q) (hne : Q ≠ ⊥)
    (u : ι → V) (hu : ∀ a, u a ∈ W.grading 1)
    (hcur : ∀ a m x, x ∈ Q → W.smul (u a) m x ∈ Q) :
    ∃ v, v ∈ Q ∧ v ≠ 0 ∧ ∀ a m, 1 ≤ m → W.smul (u a) m v = 0 := by
  obtain ⟨n, hn, hmin⟩ := bottom_grade W Q hgr hne
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨v, hv.1, hv0, ?_⟩
  intro a m hm
  have hmem : W.smul (u a) m v ∈ Q ⊓ W.grading (1 + n - m - 1) :=
    ⟨hcur a m v hv.1, W.smul_mem_grading (hu a) hv.2 m⟩
  rwa [hmin _ (by omega), Submodule.mem_bot] at hmem

end Atlas28

#check @Atlas28.bottom_grade
#check @Atlas28.current_bottom
#print axioms Atlas28.bottom_grade
#print axioms Atlas28.current_bottom
