import Atlas28.Link
import Atlas28.Gordon
import VOA.Examples.TwoSeriesSocleCountIdentity

/-!
# The socle count and the actual Atlas quotient

The right side of the rank bound uses the literal upstream labels.
The refined counts bound dimensions of the images of Atlas steps.
The opposite inequalities follow from the *total* dimension lower
bound at a single central charge. This file does not assume that bound.
-/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28.Count

open VOA VOA.TwoSeries VOA.TwoSeriesCharacter VOA.SocleEval
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

theorem rank_card (n p : ℕ) (d : ℤ) (c : ℂ) :
    Nat.card {i : Atlas28.Socle.Index n (p+1) //
      (Atlas28.Socle.socleDegree i.2.val : ℤ) = d ∧ c = -(2 * (i.1.val : ℂ))} =
    Nat.card {i : SocleIndex n (p+1) //
      (socleDegree i.2.val : ℤ) = d ∧ c = -(2 * (i.1.val : ℂ))} := rfl

theorem label_gap {n p : ℕ} (hn : 1 ≤ n) (i : SocleIndex n p)
    (hd : 0 < socleDegree i.2.val) :
    2 * socleDegree i.2.val < (2*n+1) * (i.1.val*(i.1.val+1)) :=
  Atlas28.Socle.spin_gap i.2.val hn hd

theorem charge (n : ℕ) : (centralCharge (2*n+3) : ℂ) = (twoSeriesLevels n).c := by
  rw [show 2*n+3 = 2*(n+1)+1 by omega, twoSeriesLevels_c]
  exact Boundary.charge (n+1)

theorem simple_dim (n h : ℕ) :
    Module.finrank ℂ (Descent.Simple (2*n+3) h) =
      Module.finrank ℂ ((VirSimple.virasoroSimple (twoSeriesLevels n).c).grading h) :=
  (Virasoro.quotientEquiv (charge n) (Link.target (twoSeriesLevels n)) h).finrank_eq

theorem step_dim (n h p : ℕ) :
    Module.finrank ℂ (Descent.step (2*n+3) h p) =
      Module.finrank ℂ ((VirGoodFil.virGradedFlag (twoSeriesLevels n).c).pieceIn p h) := by
  rw [← Virasoro.quotient_step (charge n) (Link.target (twoSeriesLevels n)) h p]
  exact (LinearEquiv.finrank_map_eq _ _).symm

theorem step_le (n h p : ℕ) :
    Module.finrank ℂ (Descent.step (2*n+3) h p) ≤
      ∑ r ∈ Finset.range (p+1), socleWordCount n h r := by
  rw [step_dim]
  simp only [SocleCount.socleWordCount_eq]
  exact finrank_pieceIn_le_gordon _ _ (twoSeries_hasJetRelations_all n) h p

theorem sum_eq (n h : ℕ) :
    ((∑ r ∈ Finset.range (h+1), socleWordCount n h r : ℕ) : ℤ) = KacGram.rcq n h := by
  simp only [SocleCount.socleWordCount_eq]
  exact AG.gordon_sum_eq_rcq n h

theorem total_le (n h : ℕ) :
    (Module.finrank ℂ (Descent.Simple (2*n+3) h) : ℤ) ≤ KacGram.rcq n h := by
  rw [simple_dim, ← AG.gordon_sum_eq_rcq]
  exact_mod_cast finrank_grading_le_gordon _ _ (twoSeries_hasJetRelations_all n) h

theorem exhausted_dim (n h : ℕ) :
    Module.finrank ℂ (Descent.step (2*n+3) h h) =
      Module.finrank ℂ (Descent.Simple (2*n+3) h) := by
  rw [step_dim, simple_dim, finrank_pieceIn_eq_goodFil, goodFil_top']

theorem refined_iff (n : ℕ) :
    (∀ h : ℕ, KacGram.rcq n h ≤ (Module.finrank ℂ (Descent.Simple (2*n+3) h) : ℤ)) ↔
      ∀ h p : ℕ, Module.finrank ℂ (Descent.step (2*n+3) h p) =
        ∑ r ∈ Finset.range (p+1), socleWordCount n h r := by
  constructor
  · intro hlow h p
    have hG : GordonLowerBound (twoSeriesLevels n).c n := by
      intro d
      have hd := hlow d
      rw [simple_dim, ← AG.gordon_sum_eq_rcq] at hd
      exact_mod_cast hd
    apply le_antisymm (step_le n h p)
    rw [step_dim]
    simp only [SocleCount.socleWordCount_eq]
    exact twoSeries_hpbw_of_gordonLowerBound n hG h p
  · intro ht h
    rw [← sum_eq, ← ht, exhausted_dim]

end Atlas28.Count

#check @Atlas28.Count.rank_card
#check @Atlas28.Count.step_le
#check @Atlas28.Count.total_le
#check @Atlas28.Count.refined_iff
#print axioms VOA.TwoSeriesCharacter.AG.gordon_sum_eq_rcq
#print axioms VOA.SocleCount.socleWordGordon
#print axioms VOA.SocleCount.socleWordCount_eq
#print axioms Atlas28.Count.rank_card
#print axioms Atlas28.Count.label_gap
#print axioms Atlas28.Count.step_le
#print axioms Atlas28.Count.total_le
#print axioms Atlas28.Count.refined_iff
