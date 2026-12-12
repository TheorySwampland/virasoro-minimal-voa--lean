import Atlas28.Connection
import Atlas28.Horizontal
import Atlas28.Joint
import Atlas28.Spectrum
import Atlas28.Sugawara
import Atlas28.Transfer
import VOA.Examples.TwoSeriesHodgeBG

/-!
# The compact simple boundary module

Here the height, energy, horizontal-image and joint-kernel inputs are joined
to the current induction. The comparison back to GradedUnitary takes place in
the weight-space subtypes, with the bilinear form cutting out the layers.
-/

noncomputable section
namespace Atlas28

open VOA VOA.TwoSeries VOA.VertexOperatorAlgebra

namespace Direct

variable (L : CosetLevels)

abbrev radial : ASpace L → ASpace L → ℂ :=
  sesqForm (affineForm L) (affineRealStructure L)

def center (a b : Fin 3) (n : ℤ) : ℂ :=
  (n : ℂ) * L.kAct * AffineVOA.kappa a b

theorem current_law (a b : Fin 3) (i j : ℤ) :
    aMode L a i * aMode L b j - aMode L b j * aMode L a i =
      (∑ d, Lowest.fabc a b d • aMode L d (i+j)) +
        if i+j = 0 then ((i : ℂ)*L.kAct*AffineVOA.kappa a b) • LinearMap.id else 0 := by
  have hf : AffineVOA.fabc = Lowest.fabc := by
    funext a b d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl
  rw [← hf]
  exact (aAction L).current_comm a b i j

theorem data (t : ℕ) :
    CurrentData (t+1) (affineFlag (twoSeriesLevels (t+1))).piece
      (radial (twoSeriesLevels (t+1))) (aMode (twoSeriesLevels (t+1)))
      (center (twoSeriesLevels (t+1))) := by
  let L := twoSeriesLevels (t+1)
  have H := affineCompactLayerData L
  exact Connection.current_of_compact (affineForm L) (affineRealStructure L) (affineFlag L)
    H.flag (affineForm_normalized L) H.conj H.symm H.sq (t+1) (aMode L) L.kAct AffineVOA.kappa
    (current_law L) (aMode_rho L) (aMode_adj L) (aMode_flag L)
    (actual_joint L) (actual_sugawara (t+1)) (gap_on_representative t) (horizontal_image L)

end Direct

theorem affine_input_direct (t : ℕ) : AffineInput t := by
  let L := twoSeriesLevels (t+1)
  have H := affineCompactLayerData L
  exact Connection.of_current (affineForm L) (affineRealStructure L) (affineFlag L)
    H.flag H.symm (Direct.data t)

end Atlas28

#print axioms Atlas28.Direct.data
#print axioms Atlas28.affine_input_direct
