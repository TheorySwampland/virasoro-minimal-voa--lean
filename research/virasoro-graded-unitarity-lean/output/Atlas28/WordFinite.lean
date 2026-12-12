/-
The bounds on words and the finite-alphabet argument are adapted from
VOA/Examples/VirasoroGrading.lean, Section 4, LeanVOA
faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
Here the word family is arbitrary and the grading is the Atlas list sum.
-/
module

public import Atlas28.State
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Set.Finite.List

/-!
# Finite-dimensional steps and the real structure

At weight `h` the offsets are bounded and every word has length at most `h`.
Thus the ambient space may be infinite-dimensional throughout.
-/

@[expose] public section

namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

theorem offset_le_weight (w : Word) : ∀ i ∈ w, i ≤ weight w := by
  induction w with
  | nil => simp
  | cons j w ih =>
    intro i hi
    have hw : weight (j :: w) = j + 2 + weight w := by
      simp only [weight, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with he | ht
    · omega
    · have := ih i ht
      omega

/-- The weight-`h` words are contained in the image of the lists of length
at most `h` over the finite alphabet `Fin (h+1)`. -/
theorem finite_weight_eq (h : ℕ) : {w : Word | weight w = h}.Finite := by
  apply Set.Finite.subset ((List.finite_length_le (Fin (h + 1)) h).image (List.map Fin.val))
  intro w hw
  change weight w = h at hw
  let f : ℕ → Fin (h + 1) := fun i => ⟨min i h, by omega⟩
  refine ⟨w.map f, ?_, ?_⟩
  · change (w.map f).length ≤ h
    rw [List.length_map]
    exact (length_le_weight w).trans_eq hw
  · rw [List.map_map]
    refine Eq.trans ?_ (List.map_id w)
    apply List.map_congr_left
    intro i hi
    change min i h = i
    exact min_eq_left ((offset_le_weight w i hi).trans_eq hw)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (X : Word → V)

/-- The homogeneous length filtration has finite-dimensional steps even
when arbitrary linear relations are imposed on the words. -/
theorem wordSpan_finite (h p : ℕ) : FiniteDimensional ℂ (wordSpan X h p) := by
  rw [wordSpan]
  apply FiniteDimensional.span_of_finite
  apply Set.Finite.subset ((finite_weight_eq h).image X)
  rintro _ ⟨w, hw, _, rfl⟩
  exact ⟨w, hw, rfl⟩

/-- Any conjugate-linear map fixing the real words preserves every step. -/
theorem rho_mem_wordSpan (ρ : V →+ V)
    (hρ : ∀ (c : ℂ) (x : V), ρ (c • x) = (starRingEnd ℂ) c • ρ x)
    (hfix : ∀ w, ρ (X w) = X w) {h p : ℕ} {x : V} (hx : x ∈ wordSpan X h p) :
    ρ x ∈ wordSpan X h p := by
  unfold wordSpan at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, hl, rfl⟩ := hy
    rw [hfix]
    exact Submodule.subset_span ⟨w, hw, hl, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [hρ]; exact Submodule.smul_mem _ _ ha

end Atlas28
