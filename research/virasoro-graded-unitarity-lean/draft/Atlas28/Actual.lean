import Atlas28.Factor
import Atlas28.Spectrum
import VOA.Examples.TwoSeriesHodgeBG

/-!
# The remaining boundary data

The level-independent calculation took place on the maximal graded
ideal quotient itself. The two-series entry supplies the rank bound and coset
transfer. The compact involutions are compared on the very same quotient.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28
open VOA VOA.TwoSeries

/-- The current modes are literally the descended modes on the same quotient. -/
theorem actual_modes (L : CosetLevels) :
    SimpleAffine.current L.kA L.aNoncritical = aMode L := by
  exact Factor.modes_eq L

theorem rank_input (t : ℕ) : Link.Rank t :=
  Factor.rank t (actual_rank t)

theorem to_upstream (L : CosetLevels) (hs : Link.Source L) :
    GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) :=
  Factor.source L (affineRealStructure L) (aMode_rho L) hs

theorem affine_input (t : ℕ) :
    let L := twoSeriesLevels (t+1)
    GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) :=
  to_upstream (twoSeriesLevels (t+1)) (Link.source_of_rank t (rank_input t))

theorem transfer_input (t : ℕ) : Link.Transfer t :=
  fun hs => twoSeries_gradedUnitary_of_socleSpectrum (t+1)
    (to_upstream (twoSeriesLevels (t+1)) hs) (actual_spectrum t)

end Atlas28

#check @Atlas28.actual_modes
#check @Atlas28.affine_input
#print axioms VOA.TwoSeries.aMode_rho
#print axioms Atlas28.actual_modes
#print axioms Atlas28.rank_input
#print axioms Atlas28.to_upstream
#print axioms Atlas28.affine_input
#print axioms Atlas28.transfer_input
