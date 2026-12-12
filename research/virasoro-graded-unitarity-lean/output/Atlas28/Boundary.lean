/-
The swap and the length-refined insertion adapt LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965,
VOA/Examples/VirasoroPartitionBasis.lean, lines 103–148, and
VOA/Examples/VirasoroFiltrationTranslation.lean, lines 45–120.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
Here insertion is performed in the target representation. In particular
there is no dependence on PBW independence or on the choice of a basis.
-/
import Atlas28.Connection
import Atlas28.Tests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All word orders, including on a quotient

The upstream flag is an image of a span of weakly decreasing words.
Atlas allows every word. We show equality of the spans on any VOA
satisfying the given word comparison. The comparison can also be made
using a quotient map without imposing any uniqueness on its lifts.
-/

noncomputable section

namespace Atlas28.Boundary

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

/-- The parameter shift used in the final transfer. -/
theorem odd_parameter (q : ℕ) (hq : 5 ≤ q) (ho : Odd q) :
    ∃ t : ℕ, q = 2 * (t+1+1) + 1 := by
  obtain ⟨n, rfl⟩ := ho
  exact ⟨n-2, by omega⟩

theorem charge (n : ℕ) :
    (centralCharge (2*n+1) : ℂ) =
      ((1 - 3 * (2*(n : ℚ)-1)^2 / (2*n+1) : ℚ) : ℂ) := by
  apply congrArg (fun x : ℚ => (x : ℂ))
  unfold centralCharge
  push_cast
  have hn : 2*(n : ℚ)+1 ≠ 0 := by positivity
  field_simp [hn]
  ring

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (W : VertexOperatorAlgebra V)

abbrev X : Word → V := wordVector W.L W.vacuum

def sortedSpan (h p : ℕ) : Submodule ℂ V := Submodule.span ℂ
  {x | ∃ w : Word, w.Pairwise (· ≥ ·) ∧ weight w = h ∧ w.length ≤ p ∧ X W w = x}

theorem sorted_mono {h p r : ℕ} (hpr : p ≤ r) : sortedSpan W h p ≤ sortedSpan W h r := by
  apply Submodule.span_mono
  rintro _ ⟨u, hs, hw, hl, rfl⟩
  exact ⟨u, hs, hw, hl.trans hpr, rfl⟩

theorem energy_cons (n : ℕ) (u : Word) : weight (n :: u) = n+2 + weight u := by
  simp only [weight, List.map_cons, List.sum_cons]

theorem swap (i j : ℕ) (u : Word) :
    X W (i :: j :: u) =
      X W (j :: i :: u) + ((j : ℂ) - i) • X W ((i+j+2) :: u) := by
  have hc := W.L_virasoro (-(2+(i : ℤ))) (-(2+(j : ℤ)))
  rw [LieRing.of_associative_ring_bracket, ite_eq_right (by omega), add_zero,
    show -(2+(i : ℤ)) + -(2+(j : ℤ)) = -(2+((i+j+2 : ℕ) : ℤ)) by omega,
    show ((-(2+(i : ℤ)) : ℤ) : ℂ) - ((-(2+(j : ℤ)) : ℤ) : ℂ) = (j : ℂ) - i by
      push_cast; ring] at hc
  have he := LinearMap.congr_fun (sub_eq_iff_eq_add'.mp hc) (X W u)
  simpa only [X, wordVector_cons, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.smul_apply] using he

private theorem insert_in_span {h p : ℕ}
    (step : ∀ w : Word, weight w = h → w.Pairwise (· ≥ ·) → ∀ i : ℕ,
      X W (i::w) ∈ sortedSpan W (h+i+2) (w.length+1))
    (i : ℕ) {x : V} (hx : x ∈ sortedSpan W h p) :
    W.L (-(2+(i : ℤ))) x ∈ sortedSpan W (h+i+2) (p+1) := by
  unfold sortedSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hs, hw, hl, rfl⟩ := hx
    exact sorted_mono W (Nat.succ_le_succ hl) (step w hw hs i)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

theorem insert_sorted (h : ℕ) :
    ∀ w : Word, weight w = h → w.Pairwise (· ≥ ·) → ∀ i : ℕ,
      X W (i::w) ∈ sortedSpan W (h+i+2) (w.length+1) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro w hw hs i
    cases w with
    | nil =>
      have hh : h = 0 := hw.symm
      exact Submodule.subset_span ⟨[i], List.pairwise_singleton _ _, by simp [weight, hh], le_rfl, rfl⟩
    | cons j u =>
      rw [energy_cons] at hw
      obtain ⟨hj, hu⟩ := List.pairwise_cons.mp hs
      rcases lt_or_ge i j with hij|hji
      · rw [swap]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
        · have hv := ih (weight u) (by omega) u rfl hu i
          have ht := insert_in_span W (ih (weight u+i+2) (by omega)) j hv
          rw [show weight u+i+2+j+2 = h+i+2 by omega] at ht
          exact ht
        · refine Submodule.subset_span ⟨(i+j+2)::u, List.pairwise_cons.mpr ⟨?_,hu⟩, ?_, ?_, rfl⟩
          · intro b hb
            exact le_trans (hj b hb) (by omega)
          · rw [energy_cons]; omega
          · simp
      · refine Submodule.subset_span ⟨i::j::u, List.pairwise_cons.mpr ⟨?_,hs⟩, ?_, le_rfl, rfl⟩
        · intro b hb
          rcases List.mem_cons.mp hb with h|h
          · exact h.symm ▸ hji
          · exact le_trans (hj b h) hji
        · rw [energy_cons, energy_cons]; omega

theorem arbitrary_word (w : Word) : X W w ∈ sortedSpan W (weight w) w.length := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], List.Pairwise.nil, rfl, le_rfl, rfl⟩
  | cons i w ih =>
    rw [show weight (i::w) = weight w+i+2 by rw [energy_cons]; omega]
    exact insert_in_span W (insert_sorted W (weight w)) i ih

/-- Equality with the image of the sorted span for any lifting words. -/
theorem span_eq_image (π : U →ₗ[ℂ] V) (Y : Word → U) (E : Word → ℕ)
    (he : ∀ w, E w = weight w) (hy : ∀ w, X W w = π (Y w)) (h p : ℕ) :
    wordSpan (X W) h p =
      (Submodule.span ℂ {y | ∃ w : Word, w.Pairwise (· ≥ ·) ∧ (E w : ℤ) = (h : ℤ) ∧
        w.length ≤ p ∧ Y w = y}).map π := by
  have eq : wordSpan (X W) h p = sortedSpan W h p := by
    apply le_antisymm
    · rw [wordSpan, Submodule.span_le]
      rintro _ ⟨w, rfl, hl, rfl⟩
      exact sorted_mono W hl (arbitrary_word W w)
    · apply Submodule.span_mono
      rintro _ ⟨w, _, hw, hl, rfl⟩
      exact ⟨w, hw, hl, rfl⟩
  rw [eq, sortedSpan, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨w, hs, hw, hl, rfl⟩
    exact ⟨Y w, ⟨w, hs, by rw [he, hw], hl, rfl⟩, (hy w).symm⟩
  · rintro ⟨_, ⟨w, hs, hw, hl, rfl⟩, rfl⟩
    rw [he] at hw
    exact ⟨w, hs, by exact_mod_cast hw, hl, hy w⟩

variable (F : GradedFlag W) (hspan : ∀ h p : ℕ, wordSpan (X W) h p = F.piece p h)
include hspan

theorem whole_grade (h : ℕ) : wordSpan (X W) h h = W.grading h := by
  refine le_antisymm ?_ ?_
  · rw [hspan]
    exact F.le_grading h h
  · rw [← F.exhaustive]
    refine iSup_le fun p => ?_
    rw [← hspan, wordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, _, rfl⟩
    exact Submodule.subset_span ⟨w, hw, (length_le_weight w).trans_eq hw, rfl⟩

/-- Only separation of the full homogeneous form is needed to identify
the radical of representatives. There is no restricted-sign premise. -/
theorem null_iff {q h p : ℕ} {a : State}
    (B : InvariantForm W) (R : RealStructure W)
    (hc : (centralCharge q : ℂ) = W.centralCharge) (hn : B.Normalized)
    (ha : InStep h p a)
    (sep : ∀ x ∈ W.grading h, (∀ y ∈ W.grading h, B.form x y = 0) → x = 0) :
    NullAt q h a ↔ realize (X W) a = 0 := by
  have d := Connection.real_vacuum B R hc hn
  refine nullAt_iff_realize_eq_zero (X W) B.form R.rho R.antilinear
    d.fix_word d.toVacuumData.radial_eq ha ?_
  rwa [whole_grade W F hspan]

end Atlas28.Boundary
end

#check @Atlas28.Boundary.span_eq_image
#check @Atlas28.Boundary.null_iff
#print axioms Atlas28.Boundary.charge
#print axioms Atlas28.Boundary.odd_parameter
#print axioms Atlas28.Boundary.arbitrary_word
#print axioms Atlas28.Boundary.span_eq_image
#print axioms Atlas28.Boundary.null_iff
