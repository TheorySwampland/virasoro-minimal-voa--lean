import Atlas28.AffineStep
import Atlas28.Spectrum
import Atlas28.Transfer
import VOA.Examples.TwoSeriesHodgeBG

/-!
# The remaining boundary data

The level-independent calculation took place on the maximal graded
ideal quotient itself. The two-series entry supplies the real structure
with its current action and, separately, the singular-symbol bound.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28
open VOA VOA.TwoSeries

/-- The current modes are literally the descended modes on the same quotient. -/
theorem actual_modes (L : CosetLevels) :
    SimpleAffine.current L.kA L.aNoncritical = aMode L := by
  funext a n
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (SimpleAffine.ideal L.kA L.aNoncritical).mkQ_surjective x
  exact (SimpleAffine.intertwine L.kA L.aNoncritical a n v).trans (aMode_mkQ L a n v).symm

theorem affine_input (t : ℕ) : AffineInput t := by
  let L := twoSeriesLevels (t+1)
  have hl : L.kA + 2 = 2 / ((2*(t+1)+1 : ℕ) : ℂ) := by
    unfold L
    rw [twoSeriesLevels_kA, VOA.TwoSeries.level_eq]
    ring
  have hr : ∀ a n x, (affineRealStructure L).rho
      (SimpleAffine.current L.kA L.aNoncritical a n x) =
      -SimpleAffine.current L.kA L.aNoncritical (Lowest.adjointColour a) n
        ((affineRealStructure L).rho x) := by
    rw [actual_modes]
    exact aMode_rho L
  refine SimpleAffine.of_gap L.kA L.aNoncritical (affineRealStructure L) hr (t+1) hl ?_
  rw [actual_modes]
  exact gap_on_representative t

end Atlas28

#check @Atlas28.actual_modes
#check @Atlas28.affine_input
#print axioms VOA.TwoSeries.aMode_rho
#print axioms Atlas28.actual_modes
#print axioms Atlas28.affine_input
