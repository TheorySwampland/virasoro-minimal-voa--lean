/-
The current states, maximal ideal quotient and quasi-primary argument follow
VOA/Examples/AffineSl2GeneralWordRelations.lean at LeanVOA faedf8eb.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
The induced corrected flag uses VOA/Examples/AffineSl2GoodFiltration.lean.
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under the Apache 2.0 license in VOA/LICENSE.
This version uses the general PBW vacuum and only the simple form.
-/
import Atlas28.Creation
import Atlas28.Corrected
import Atlas28.Compact
import Atlas28.PrimarySource
import Atlas28.Wakimoto

/-!
# The actual simple affine vacuum module at every noncritical level

All objects here are the maximal-ideal quotient of the universal affine
VOA. Both current and Sugawara have cost one in the flag. At this stage
there is no real parameter, spectral bound or positivity assumption.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section

namespace Atlas28.SimpleAffine
open VOA VOA.VertexOperatorAlgebra VOA.AffineVOA VOA.AffineVOA.Inst
open VOA.AffineVOA.CorrectedR

variable (k : ℂ) (hk : k + 2 ≠ 0)

abbrev U := affineSl2VOA_closed k hk
abbrev ideal := QuotVOA.maxGradedIdeal (U k hk)
abbrev Space := WakModule k ⧸ ideal k hk
abbrev W : VertexOperatorAlgebra (Space k hk) := QuotVOA.maxQuotientVOA (U k hk)
abbrev π : WakModule k →ₗ[ℂ] Space k hk := (ideal k hk).mkQ

theorem simple : (W k hk).IsSimple :=
  QuotVOA.isSimple_maxQuotientVOA' _ (closed_vacuum_ne_zero k hk)

theorem vacuum_ne : (W k hk).vacuum ≠ 0 := by
  change π k hk (U k hk).vacuum ≠ 0
  rw [π, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  exact QuotVOA.vacuum_not_mem_maxGradedIdeal _ (closed_vacuum_ne_zero k hk)

theorem quasi_primary (v : Space k hk) (hv : v ∈ (W k hk).grading 1) :
    (W k hk).L 1 v = 0 := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  change π k hk ((U k hk).L 1 x) = 0
  rw [PrimarySource.L1_grading_one k hk x hx, map_zero]

abbrev form : InvariantForm (W k hk) :=
  canonicalInvariantForm (vacuum_ne k hk) (quasi_primary k hk)

theorem normalized : (form k hk).Normalized :=
  canonicalInvariantForm_normalized (vacuum_ne k hk) (quasi_primary k hk)

theorem invariant : (form k hk).IsFullyInvariant :=
  canonicalInvariantForm_isFullyInvariant (vacuum_ne k hk) (quasi_primary k hk)

def flag : GradedFlag (W k hk) :=
  correctedAffineRQuotientFlag k hk (ideal k hk)
    (QuotVOA.maxGradedIdeal_isIdeal _) (QuotVOA.maxGradedIdeal_isGradedIdeal _)

theorem piece (p : ℕ) (n : ℤ) :
    (flag k hk).piece p n = (correctedAffineRWeightPiece k hk p n).map (π k hk) := rfl

def state (a : Fin 3) : Space k hk := π k hk (currentState k a)
def current (a : Fin 3) (n : ℤ) : Module.End ℂ (Space k hk) :=
  mode ((W k hk).Y (state k hk a)) n

theorem state_one (a : Fin 3) : state k hk a ∈ (W k hk).grading 1 :=
  Submodule.mem_map.mpr ⟨_, currentState_mem_grading k hk a, rfl⟩

theorem intertwine (a : Fin 3) (n : ℤ) (v : WakModule k) :
    current k hk a n (π k hk v) = π k hk (J k a n v) := by
  have he := QuotVOA.quotientVOA_mkQ_smul (QuotVOA.maxGradedIdeal_isIdeal (U k hk))
    (QuotVOA.maxGradedIdeal_isGradedIdeal (U k hk)) (currentState k a) n v
  rw [smul_currentState_eq_J k hk] at he
  exact he

theorem adjoint (a : Fin 3) (n : ℤ) (x y : Space k hk) :
    (form k hk).form (current k hk a n x) y = -(form k hk).form x (current k hk a (-n) y) :=
  PrimarySource.weightOne_adj (invariant k hk) (state_one k hk a)
    (quasi_primary k hk _ (state_one k hk a)) n x y

/-- Generation is transported from the span of all negative current words.
There is no independence assumption about their images on the quotient. -/
theorem cyclic : CurrentVacuum (form k hk) (current k hk) where
  normal := normalized k hk
  vacuum a n hn := by
    change current k hk a n (π k hk (vacuumA k)) = 0
    rw [intertwine, J_vacuum_nonneg k a hn.le, map_zero]
  adj := adjoint k hk
  generate P hzero hadd hsmul hvac hneg x := by
    obtain ⟨u, rfl⟩ := (ideal k hk).mkQ_surjective x
    have hu : u ∈ Submodule.span ℂ (Set.range (wordStateA k)) := by
      rw [wordStateA_span]; exact Submodule.mem_top
    change P (π k hk u)
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, rfl⟩ := hv
      induction w with
      | nil => exact hvac
      | cons a w ih =>
        rw [wordStateA_cons, ← intertwine]
        exact hneg _ _ (by omega) _ ih
    | zero => rw [map_zero]; exact hzero
    | add v w _ _ hv hw => rw [map_add]; exact hadd _ _ hv hw
    | smul c v _ hv => rw [map_smul]; exact hsmul _ _ hv

theorem joint {h : ℤ} (hh : 0 < h) {x : Space k hk} (hx : x ∈ (W k hk).grading h)
    (hkill : ∀ a (n : ℕ), 0 < n → current k hk a n x = 0) : x = 0 :=
  wakimoto_joint (form k hk) (simple k hk) (invariant k hk) (normalized k hk)
    (k := k) (π k hk) (current k hk) (fun _ => rfl)
    (intertwine k hk) (adjoint k hk) hh hx hkill

theorem sugawara {t h : ℕ} (ht : t ≤ h) {x : Space k hk} (hx : x ∈ (W k hk).grading t) :
    Lowest.contraction (current k hk) h x =
      ((k + 2) * t) • x + (-1 / 2 : ℂ) • Lowest.casimir (current k hk) x := by
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  exact wakimoto_contraction hk (current k hk) (π k hk) (intertwine k hk) ht v hv

theorem horizontal (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ (flag k hk).piece (p+1) h,
      current k hk a 0 x ∈ currentImages (current k hk) (flag k hk).piece p h :=
  Horizontal.on_image k hk (π k hk) (current k hk) (flag k hk).piece (piece k hk)
    (intertwine k hk) a p h

theorem shift (a : Fin 3) (n : ℤ) (p : ℕ) (w : ℤ) :
    ∀ x ∈ (flag k hk).piece p w,
      current k hk a n x ∈ (flag k hk).piece (p + if 0 ≤ n then 0 else 1) (w-n) := by
  intro x hx
  rw [piece] at hx ⊢
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  rw [intertwine]
  refine Submodule.mem_map_of_mem ⟨?_, J_mem_gradingZA k a n w hv.2⟩
  split_ifs with hn
  · exact CorrectedSource.correctedPiece_J_nonneg k hk a hn hv.1
  · rw [← smul_currentState_eq_J k hk a n v, Nat.add_comm p 1]
    exact mode_piece_mem_piece_add k hk (currentState_mem_piece_one k hk a) hv.1 n

end Atlas28.SimpleAffine

#check @Atlas28.SimpleAffine.cyclic
#check @Atlas28.SimpleAffine.joint
#check @Atlas28.SimpleAffine.sugawara
#check @Atlas28.SimpleAffine.horizontal
#check @Atlas28.SimpleAffine.shift
#print axioms Atlas28.SimpleAffine.simple
#print axioms Atlas28.SimpleAffine.normalized
#print axioms Atlas28.SimpleAffine.invariant
#print axioms Atlas28.SimpleAffine.adjoint
#print axioms Atlas28.SimpleAffine.cyclic
#print axioms Atlas28.SimpleAffine.joint
#print axioms Atlas28.SimpleAffine.sugawara
#print axioms Atlas28.SimpleAffine.horizontal
#print axioms Atlas28.SimpleAffine.shift
