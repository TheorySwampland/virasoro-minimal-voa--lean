/-
The descent of the current law adapts the proof of maxQuotientAffineAction
in VOA/Examples/Sl2CosetConcreteSimple.lean at LeanVOA faedf8eb.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in VOA/LICENSE.
Here it is applied to the ordinary current modes on the maximal quotient.
-/
import Atlas28.SimpleAffine
import Mathlib.Tactic.FinCases

/-!
# Affine graded unitarity from the singular-symbol estimate

The full corrected flag is stable under the compact real structure by
induction on actual corrected words. The gap is required only for a
nonzero lowest-weight symbol killed by the positive modes.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.SimpleAffine
open VOA VOA.VertexOperatorAlgebra VOA.AffineVOA VOA.AffineVOA.Inst
open VOA.AffineVOA.CorrectedR

variable (k : ℂ) (hk : k + 2 ≠ 0)

theorem law (a b : Fin 3) (i j : ℤ) :
    current k hk a i * current k hk b j - current k hk b j * current k hk a i =
      (∑ d, Lowest.fabc a b d • current k hk d (i+j)) +
        if i+j = 0 then ((i : ℂ)*k*kappa a b) • LinearMap.id else 0 := by
  have hf : AffineVOA.fabc = Lowest.fabc := by
    funext r s t
    fin_cases r <;> fin_cases s <;> fin_cases t <;> rfl
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (ideal k hk).mkQ_surjective z
  have he := congrArg (fun f : Module.End ℂ (WakModule k) => π k hk (f x))
    (current_comm k a b i j)
  rw [hf] at he
  by_cases hz : i+j = 0 <;>
    simpa only [hz, ite_true, ite_false, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_zero, map_sub, map_add, map_sum, map_smul, intertwine] using he

theorem stress_intertwine (r : ℕ) (x : WakModule k) :
    π k hk (Horizontal.stressOp k hk r x) =
      (W k hk).smul (W k hk).conformalVector (-(r : ℤ) - 1) (π k hk x) :=
  (QuotVOA.quotientVOA_mkQ_smul (QuotVOA.maxGradedIdeal_isIdeal (U k hk))
    (QuotVOA.maxGradedIdeal_isGradedIdeal (U k hk)) (U k hk).conformalVector
      (-(r : ℤ) - 1) x).symm

theorem stress (r p : ℕ) (n : ℤ) (x : Space k hk) (hx : x ∈ (flag k hk).piece p n) :
    (W k hk).smul (W k hk).conformalVector (-(r : ℤ) - 1) x ∈
      (flag k hk).piece (p+1) (n+r+2) := by
  rw [piece] at hx ⊢
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  rw [← stress_intertwine]
  exact Submodule.mem_map_of_mem ((Horizontal.universalData k hk).stress r p n v hv)

variable (R : RealStructure (W k hk))
    (hR : ∀ a n x, R.rho (current k hk a n x) =
      -current k hk (Lowest.adjointColour a) n (R.rho x))

include hR

theorem word_stable (w : List (Generator × ℕ)) :
    R.rho (π k hk (correctedWordState k hk w)) ∈
      (flag k hk).piece w.length (CorrectedSource.wordWt w) := by
  induction w with
  | nil =>
    have hx : R.rho (π k hk (correctedWordState k hk [])) = π k hk (correctedWordState k hk []) :=
      R.map_vacuum
    rw [hx, piece]
    exact Submodule.mem_map_of_mem ((Horizontal.universalWords k hk).mem [])
  | cons l w ih =>
    rw [List.length_cons]
    rcases (Horizontal.universalWords k hk).head l w with
      ⟨a, n, hn, he, hw⟩ | ⟨r, he, hw⟩
    · rw [he, hw, ← intertwine, hR]
      apply Submodule.neg_mem
      have hz := shift k hk (Lowest.adjointColour a) (-(n : ℤ)) _ _ _ ih
      rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(n : ℤ)), sub_neg_eq_add] at hz
      exact hz
    · rw [he, hw, stress_intertwine, R.map_smul, R.map_omega]
      exact stress k hk r _ _ _ ih

theorem stable (p : ℕ) (n : ℤ) (x : Space k hk) (hx : x ∈ (flag k hk).piece p n) :
    R.rho x ∈ (flag k hk).piece p n := by
  rw [piece] at hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  have hspan := (Horizontal.universalWords k hk).spans p n hv
  clear hv hx
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl, rfl⟩ := hy
    exact (flag k hk).mono _ hw (word_stable k hk R hR w)
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul, R.antilinear]; exact Submodule.smul_mem _ _ hu

/-- Boundary parameter, compact action and a single requirement on
positive-energy singular symbols. All layer signs are conclusions. -/
theorem of_gap (m : ℕ) (level : k + 2 = 2 / ((2*m+1 : ℕ) : ℂ))
    (gap : ∀ p (h : ℕ), 0 < h → ∀ x ∈ (flag k hk).piece (p+1) h, x ∉ (flag k hk).piece p h →
      ∀ c : ℂ, current k hk 1 0 x = 0 → current k hk 2 0 x = c • x →
      (∀ a (n : ℕ), 0 < n → current k hk a n x ∈ (flag k hk).piece p ((h : ℤ)-n)) →
      ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
        2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))) :
    GradedUnitary (form k hk) R (flag k hk) := by
  have A := cyclic k hk
  have hs := stable k hk R hR
  apply Connection.of_current (form k hk) R (flag k hk) hs A.symmetric
    (m := m) (M := current k hk) (z := fun a b i => (i : ℂ)*k*kappa a b)
  refine Connection.current_of_compact (form k hk) R (flag k hk) hs A.normal
    (A.conjugate R hR) A.symmetric (A.involutive R hR) m (current k hk) k kappa
    (law k hk) hR A.adj (shift k hk) ?_ ?_ gap ?_
  · intro p h hh x hx hkill
    exact joint k hk (h := h) (by exact_mod_cast hh) ((flag k hk).le_grading p h hx) hkill
  · intro p t h ht x hx
    rw [← level]
    exact sugawara k hk ht ((flag k hk).le_grading p t hx)
  · intro p h x hx
    exact Submodule.mem_sup_right (horizontal k hk 2 p h x hx)

end Atlas28.SimpleAffine

#check @Atlas28.SimpleAffine.of_gap
#print axioms Atlas28.SimpleAffine.law
#print axioms Atlas28.SimpleAffine.stable
#print axioms Atlas28.SimpleAffine.of_gap
