import Atlas28.Count
import VOA.Examples.TwoSeriesCharacterAGIdentity

/-!
# All weights and lengths in the Atlas quotient

The opposite inequality for the total dimension comes from the actual
simple Verma module at this charge. The equality on every filtered image
then uses the all-word comparison and the upstream Gordon spanning theorem.
-/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28.ExactCount

open VOA VOA.TwoSeries VOA.TwoSeriesCharacter VOA.SocleEval
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

theorem lower (n h : ℕ) :
    KacGram.rcq n h ≤ (Module.finrank ℂ (Descent.Simple (2*n+3) h) : ℤ) := by
  rw [Count.simple_dim, twoSeriesLevels_c_eq_bsaCharge]
  exact KacGram.rcq_le_finrank n h

theorem total (n h : ℕ) :
    (Module.finrank ℂ (Descent.Simple (2*n+3) h) : ℤ) = KacGram.rcq n h :=
  le_antisymm (Count.total_le n h) (lower n h)

theorem step (n h p : ℕ) :
    Module.finrank ℂ (Descent.step (2*n+3) h p) =
      ∑ r ∈ Finset.range (p+1), socleWordCount n h r :=
  (Count.refined_iff n).mp (lower n) h p

theorem original (q : ℕ) (hq : 5 ≤ q) (ho : Odd q) (h p : ℕ) :
    Module.finrank ℂ (Descent.step q h p) =
      (gordonWordsLe ((q-3)/2) h p).card := by
  obtain ⟨t, rfl⟩ := Boundary.odd_parameter q hq ho
  rw [show (2*(t+1+1)+1-3)/2 = t+1 by omega, show 2*(t+1+1)+1 = 2*(t+1)+3 by omega,
      step, card_gordonWordsLe]
  simp only [SocleCount.socleWordCount_eq]

end Atlas28.ExactCount
end

#check @Atlas28.ExactCount.total
#check @Atlas28.ExactCount.step
#check @Atlas28.ExactCount.original
#check @VOA.TwoSeriesCharacter.KacGram.rcq_le_finrank
#print axioms VOA.TwoSeriesCharacter.KacGram.rank_boundQ
#print axioms VOA.TwoSeriesCharacter.KacGram.rcq_le_finrank
#print axioms VOA.TwoSeries.twoSeries_character
#print axioms VOA.TwoSeries.twoSeries_hpbw
#print axioms Atlas28.ExactCount.lower
#print axioms Atlas28.ExactCount.total
#print axioms Atlas28.ExactCount.step
#print axioms Atlas28.ExactCount.original
