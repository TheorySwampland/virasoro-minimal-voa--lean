/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
-- Atlas 28 moves internalProjTo_eq_zero_of_ne' from GrowthBound.
-- The fixed-weight projection lemmas are the only ones used downstream.
import VOA.Modularity.OrderedSpan

namespace VOA

open scoped BigOperators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]
variable {W : VertexOperatorAlgebra 𝒱} {M : Type u} [AddCommGroup M] [Module ℂ M]

/-- The projection onto `M_β` kills `M_α` for `β ≠ α`. -/
theorem internalProjTo_eq_zero_of_ne' (N : OrdVModule W M) {α β : ℂ} {x : M}
    (hx : x ∈ N.weight α) (hβ : β ≠ α) : internalProjTo N.isInternal β x = 0 := by
  classical
  letI := DirectSum.IsInternal.chooseDecomposition N.weight N.isInternal
  apply Subtype.ext
  have hdec := DirectSum.decompose_of_mem_ne N.weight hx (Ne.symm hβ)
  show ((DirectSum.component ℂ ℂ (fun j => N.weight j) β)
      (DirectSum.decomposeLinearEquiv N.weight x) : N.weight β) = ((0 : N.weight β) : M)
  rw [show (DirectSum.decomposeLinearEquiv N.weight x)
      = DirectSum.decompose N.weight x from rfl, ← DirectSum.apply_eq_component, hdec]
  rfl

noncomputable def wProj (N : OrdVModule W M) (α : ℂ) : Module.End ℂ M :=
  (N.weight α).subtype.comp (internalProjTo N.isInternal α)

theorem wProj_apply_mem (N : OrdVModule W M) (α : ℂ) (x : M) : wProj N α x ∈ N.weight α :=
  (internalProjTo N.isInternal α x).2

theorem wProj_of_mem (N : OrdVModule W M) {α : ℂ} {x : M} (hx : x ∈ N.weight α) :
    wProj N α x = x :=
  congrArg Subtype.val (internalProjTo_coe N.isInternal α ⟨x, hx⟩)

theorem wProj_of_mem_ne (N : OrdVModule W M) {α β : ℂ} {x : M} (hx : x ∈ N.weight β)
    (hne : α ≠ β) : wProj N α x = 0 := by
  show ((internalProjTo N.isInternal α x : N.weight α) : M) = 0
  rw [internalProjTo_eq_zero_of_ne' N hx hne, Submodule.coe_zero]

/-- The weight projection preserves any span of homogeneous vectors. -/
theorem wProj_mem_span (N : OrdVModule W M) (F : Set M) (hF : ∀ f ∈ F, ∃ β : ℂ, f ∈ N.weight β)
    (α : ℂ) {x : M} (hx : x ∈ Submodule.span ℂ F) : wProj N α x ∈ Submodule.span ℂ F := by
  refine Submodule.span_induction (p := fun x _ => wProj N α x ∈ Submodule.span ℂ F)
    ?_ ?_ ?_ ?_ hx
  · intro f hf
    obtain ⟨β, hβ⟩ := hF f hf
    by_cases hβα : α = β
    · subst hβα; rw [wProj_of_mem N hβ]; exact Submodule.subset_span hf
    · rw [wProj_of_mem_ne N hβ hβα]; exact Submodule.zero_mem _
  · simp only [map_zero]; exact Submodule.zero_mem _
  · intro y z _ _ hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
  · intro a y _ hy; rw [map_smul]; exact Submodule.smul_mem _ a hy

/-! ## Homogeneity of the two generating sets -/

theorem Gset_homog (N : OrdVModule W M) (B : Set M) (h : ℂ)
    (hB : ∀ w ∈ B, ∃ d₀ : ℕ, w ∈ N.weight (h + d₀)) (p : ℕ) :
    ∀ f ∈ Gset N.toWeakModule B p, ∃ β : ℂ, f ∈ N.weight β := by
  rintro f ⟨l, w, hl, hw, _, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hB w hw
  exact ⟨_, wordAct_mem_weight N hl hd₀⟩

theorem wProj_mem_Gfil (N : OrdVModule W M) (B : Set M) (h : ℂ)
    (hB : ∀ w ∈ B, ∃ d₀ : ℕ, w ∈ N.weight (h + d₀)) (α : ℂ) {q : ℤ} {x : M}
    (hx : x ∈ Gfil N.toWeakModule B q) : wProj N α x ∈ Gfil N.toWeakModule B q :=
  wProj_mem_span N _ (Gset_homog N B h hB q.toNat) α hx

theorem ordSpanAllSet_homog (N : OrdVModule W M) (B : Set M) (h : ℂ)
    (hB : ∀ w ∈ B, ∃ d₀ : ℕ, w ∈ N.weight (h + d₀)) {g : ℕ} {gen : Fin g → 𝒱} {wt : Fin g → ℕ}
    (hgen : ∀ i, gen i ∈ W.grading (wt i : ℤ)) (p : ℕ) :
    ∀ f ∈ {x | ∃ (l : List (Fin g × ℕ)) (w : M), OrdPairs l ∧ p ≤ pairsLevel l ∧ w ∈ B ∧
      x = wordAct N.toWeakModule (genWord gen wt l) w}, ∃ β : ℂ, f ∈ N.weight β := by
  rintro f ⟨l, w, _, _, hw, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hB w hw
  exact ⟨_, wordAct_mem_weight N (genWord_ok hgen l) hd₀⟩

theorem wProj_mem_ordSpanAll (N : OrdVModule W M) (B : Set M) (h : ℂ)
    (hB : ∀ w ∈ B, ∃ d₀ : ℕ, w ∈ N.weight (h + d₀)) {g : ℕ} {gen : Fin g → 𝒱} {wt : Fin g → ℕ}
    (hgen : ∀ i, gen i ∈ W.grading (wt i : ℤ)) (α : ℂ) {p : ℕ} {x : M}
    (hx : x ∈ ordSpanAll N.toWeakModule B gen wt p) :
    wProj N α x ∈ ordSpanAll N.toWeakModule B gen wt p :=
  wProj_mem_span N _ (ordSpanAllSet_homog N B h hB hgen p) α hx

end VOA
