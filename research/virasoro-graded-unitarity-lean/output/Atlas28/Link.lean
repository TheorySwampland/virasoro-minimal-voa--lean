/-
The target conjugation and the level indexing follow TwoSeriesAffine.lean
and TwoSeriesGenIncl.lean in LeanVOA faedf8eb.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in VOA/LICENSE.
This file obtains the source graded unitarity from a rank bound on the
simple quotient and takes the coset implication as a separate argument.
-/
import Atlas28.Conjugation
import Atlas28.Virasoro
import VOA.Examples.TwoSeriesLevels

/-!
# The two remaining LeanVOA inputs

At each index the rank and the transfer refer to the same simple affine
factor. The target real structure uses the boundary background charge of
the actual level data, including the special presentation at index one.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.Link

open VOA VOA.TwoSeries VOA.VirGradedUnitarity
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open Atlas28.SimpleAffine

def Rank (t : ℕ) : Prop :=
  let L := twoSeriesLevels (t+1)
  RankBound L.kA L.aNoncritical (current L.kA L.aNoncritical)
    (current_preserves L.kA L.aNoncritical) (t+1)

def Source (L : CosetLevels) : Prop :=
  GradedUnitary (form L.kA L.aNoncritical)
    (compact L.kA L.aNoncritical L.aReal) (flag L.kA L.aNoncritical)

def target (L : CosetLevels) : RealStructure (VirSimple.virasoroSimple L.c) :=
  virasoroSimpleRealStructure L.lam_spec (boundaryBackgroundCharge_fixed L.m)

def Transfer (t : ℕ) : Prop :=
  let L := twoSeriesLevels (t+1)
  Source L → VirGradedUnitary L.c (target L)

theorem level (m : ℕ) :
    (twoSeriesLevels m).kA + 2 = 2 / ((2*m+1 : ℕ) : ℂ) := by
  rw [twoSeriesLevels_kA]
  exact AffineSl2BoundarySingularFamily.level_add_two m

theorem charge (t : ℕ) :
    (centralCharge (2*(t+1+1)+1) : ℂ) = (twoSeriesLevels (t+1)).c := by
  rw [twoSeriesLevels_c]
  exact Boundary.charge (t+1+1)

theorem rank_of_modes (t : ℕ)
    (N : Fin 3 → ℤ → Module.End ℂ
      (Space (twoSeriesLevels (t+1)).kA (twoSeriesLevels (t+1)).aNoncritical))
    (st : Preserves _ (twoSeriesLevels (t+1)).aNoncritical N)
    (he : current _ (twoSeriesLevels (t+1)).aNoncritical = N)
    (hr : RankBound _ (twoSeriesLevels (t+1)).aNoncritical N st (t+1)) : Rank t := by
  subst N
  exact hr

theorem source_of_rank (t : ℕ) (hr : Rank t) : Source (twoSeriesLevels (t+1)) := by
  let L := twoSeriesLevels (t+1)
  exact compact_of_rank L.kA L.aNoncritical L.aReal (t+1) (Nat.succ_pos _) (level _) hr

/-- The transfer may use its own presentation of the current action and
of compact conjugation. Only equality on generators needs to be checked. -/
theorem source_on (L : CosetLevels) (R : RealStructure (W L.kA L.aNoncritical))
    (N : Fin 3 → ℤ → Module.End ℂ (Space L.kA L.aNoncritical))
    (he : current L.kA L.aNoncritical = N)
    (hc : ∀ a n x, R.rho (N a n x) = -N (Lowest.adjointColour a) n (R.rho x))
    (hs : Source L) : GradedUnitary (form L.kA L.aNoncritical) R (flag L.kA L.aNoncritical) := by
  subst N
  have hu := compact_unique L.kA L.aNoncritical L.aReal R hc
  intro n
  refine ⟨(hs n).1, ?_⟩
  intro p x hx hn
  obtain ⟨r, hr, hv⟩ := (hs n).2 p x hx hn
  refine ⟨r, hr, ?_⟩
  rw [signedForm_apply, gradedSesq_apply, hu]
  exact hv

theorem from_rank (hr : ∀ t : ℕ, Rank t) (ht : ∀ t : ℕ, Transfer t)
    (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  obtain ⟨t, rfl⟩ := Boundary.odd_parameter q hq hodd
  exact Virasoro.of_graded_unitary (charge t) (target (twoSeriesLevels (t+1)))
    (ht t (source_of_rank t (hr t))) h p

end Atlas28.Link

#print Atlas28.Link.Rank
#print Atlas28.Link.Source
#print Atlas28.Link.Transfer
#check @Atlas28.Link.source_on
#check @Atlas28.Link.from_rank
#print axioms VOA.TwoSeries.twoSeries_charge
#print axioms VOA.TwoSeries.twoSeriesLevels_kA
#print axioms VOA.TwoSeries.twoSeriesLevels_c
#print axioms Atlas28.Link.target
#print axioms Atlas28.Link.level
#print axioms Atlas28.Link.charge
#print axioms Atlas28.Link.rank_of_modes
#print axioms Atlas28.Link.source_of_rank
#print axioms Atlas28.Link.source_on
#print axioms Atlas28.Link.from_rank
