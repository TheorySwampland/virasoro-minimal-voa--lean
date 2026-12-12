/-
The quotient and its homogeneous submodule use the conventions in
LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965,
VOA/Examples/TwoSeriesKoszulGr.lean, lines 62–88.
The singular conditions follow TwoSeriesSocleDualCore.lean, lines 46–55.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
-/
module

public import Atlas28.Height
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# The strict gap on an actual representative

The step U and the preceding step P range over all weights. The input
subspace D is the weight h part of U. The only intersection property
needed is that a vector in D belonging to P is already in the preceding
step at h. The quotient action is specified on representatives. In the
singular slot we only consume the rank estimate.
-/

@[expose] public section
noncomputable section
namespace Atlas28.Socle

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev Gr (U P : Submodule ℂ V) := U ⧸ P.comap U.subtype

abbrev grade (U P D : Submodule ℂ V) : Submodule ℂ (Gr U P) :=
  (D.comap U.subtype).map (P.comap U.subtype).mkQ

/-- On a representative, the current action on the quotient retains the
complex charge and kills every positive mode which drops a filtration step. -/
theorem singular_symbol (U P D : Submodule ℂ V)
    (M : Fin 3 → ℤ → Module.End ℂ V)
    (A : Fin 3 × ℕ → Module.End ℂ (Gr U P))
    (stable : ∀ a (n : ℕ), ∀ y ∈ U, M a n y ∈ U)
    (intertwine : ∀ (i : Fin 3 × ℕ) (y : U), A i (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨M i.1 i.2 y, stable i.1 i.2 y y.2⟩)
    (le : D ≤ U) {x : V} (hx : x ∈ D) (hn : x ∉ P)
    {c : ℂ} (hf : M 1 0 x = 0) (hc : M 2 0 x = c • x)
    (hkill : ∀ a (n : ℕ), 0 < n → M a n x ∈ P) :
    ∃ s : Gr U P, s ≠ 0 ∧ s ∈ grade U P D ∧ (∀ a j, A (a,j+1) s = 0) ∧
      A (1,0) s = 0 ∧ A (2,0) s = c • s := by
  let y : U := ⟨x,le hx⟩
  refine ⟨Submodule.Quotient.mk y, ?_, Submodule.mem_map.mpr ⟨y,hx,rfl⟩, ?_, ?_, ?_⟩
  · intro he
    rw [Submodule.Quotient.mk_eq_zero] at he
    exact hn he
  · intro a j
    rw [intertwine, Submodule.Quotient.mk_eq_zero]
    exact hkill a (j+1) (Nat.succ_pos j)
  · rw [intertwine, Submodule.Quotient.mk_eq_zero]
    change M 1 (↑(0 : ℕ)) x ∈ P
    rw [Nat.cast_zero, hf]
    exact Submodule.zero_mem _
  · rw [intertwine, ← Submodule.Quotient.mk_smul]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change M 2 (↑(0 : ℕ)) x = c • x
    rwa [Nat.cast_zero]

/-- The socle field at a single step, from the homogeneous rank inequality
and the concrete quotient action. The finite-dimensional ambient slot is
the image of the homogeneous part, not the entire associated graded space. -/
theorem gap_on_class {m h p : ℕ} (hh : 0 < h) (hm : 1 ≤ m)
    (R : ℕ → ℤ → Submodule ℂ V) (M : Fin 3 → ℤ → Module.End ℂ V)
    (U P : Submodule ℂ V)
    (hu : R (p+1) h ≤ U) (hp : ∀ d, R p d ≤ P)
    (hstrict : ∀ v ∈ R (p+1) h, v ∈ P → v ∈ R p h)
    (A : Fin 3 × ℕ → Module.End ℂ (Gr U P))
    (stable : ∀ a (n : ℕ), ∀ y ∈ U, M a n y ∈ U)
    (intertwine : ∀ (i : Fin 3 × ℕ) (y : U), A i (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨M i.1 i.2 y, stable i.1 i.2 y y.2⟩)
    (fd : FiniteDimensional ℂ (grade U P (R (p+1) h)))
    {ι : Type*} (len : ι → ℕ) (letter : ∀ i, Fin (len i) → Fin m)
    (S : ℂ → Submodule ℂ (Gr U P))
    (slot : ∀ c s, s ∈ S c ↔ s ∈ grade U P (R (p+1) h) ∧
      (∀ a j, A (a,j+1) s = 0) ∧ A (1,0) s = 0 ∧ A (2,0) s = c • s)
    (rank : ∀ c, Module.finrank ℂ (S c) ≤ Nat.card {i : ι //
      (socleDegree (letter i) : ℤ) = h ∧ c = -(2 * (len i : ℂ))})
    (x : V) (hx : x ∈ R (p+1) h) (hn : x ∉ R p h) (c : ℂ)
    (hf : M 1 0 x = 0) (hc : M 2 0 x = c • x)
    (hkill : ∀ a (n : ℕ), 0 < n → M a n x ∈ R p ((h : ℤ) - n)) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1)) := by
  obtain ⟨s, hne, hs⟩ := singular_symbol U P (R (p+1) h) M A stable intertwine hu hx
    (fun hprev => hn (hstrict x hx hprev)) hf hc (fun a n hpos => hp _ (hkill a n hpos))
  have hle : S c ≤ grade U P (R (p+1) h) := fun y hy => ((slot c y).mp hy).1
  exact gap_of_rank_bound hh hm c len letter _ (S c) hle (rank c) ((slot c s).mpr hs) hne

end Atlas28.Socle
end

#check @Atlas28.Socle.gap_on_class
#print axioms Atlas28.Socle.singular_symbol
#print axioms Atlas28.Socle.gap_on_class
