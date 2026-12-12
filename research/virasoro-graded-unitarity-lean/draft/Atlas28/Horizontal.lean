/-
The current bracket specialization and the homogeneous word presentation
use LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
VOA/Examples/AdamovicSymbolWords.lean and AdamovicSymbolDescent.lean
Copyright (c) 2026 Fedor Popov. All rights reserved.
VOA/Examples/TwoSeriesHodgeGoodness.lean
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
VOA/Examples/AffineSl2GoodFiltration.lean
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
-/
import Atlas28.Corrected
import VOA.Examples.TwoSeriesHodgeGoodness

/-!
# Horizontal modes on the actual corrected affine flag

The proof uses the universal corrected filtration and then descends by
`aMode_mkQ`. The horizontal commutator has no central term. In the mixed
commutator, a stress letter of depth `r` is `L (-r-2)`. The integer grading
of the tail therefore increases by exactly `r+2`.

No hypothesis of graded unitarity is used here. The final declaration
has the type of the `horizontal_image` field of `Atlas28.CurrentData`.
-/

noncomputable section
namespace Atlas28

open VOA VOA.TwoSeries
open VOA.AffineVOA VOA.AffineVOA.Inst VOA.AffineVOA.CorrectedR
open VOA.AffineSl2GeneralRigidity (universal)

/-- Exact inclusion for the three zero modes on the actual simple affine
quotient, at every coset level, weight and length. -/
theorem horizontal_current (L : CosetLevels) (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ (affineFlag L).piece (p+1) h,
      aMode L a 0 x ∈ currentImages (aMode L) (affineFlag L).piece p h :=
  Horizontal.on_image L.kA L.aNoncritical
    (QuotVOA.maxGradedIdeal (universal L.kA L.aNoncritical)).mkQ
    (aMode L) (affineFlag L).piece (fun _ _ => rfl) (aMode_mkQ L) a p h

/-- Specialization to the Cartan zero mode in the induction input. -/
theorem horizontal_image (L : CosetLevels) :
    ∀ p (h : ℕ), ∀ x ∈ (affineFlag L).piece (p+1) h,
      aMode L 2 0 x ∈ (affineFlag L).piece p h ⊔
        currentImages (aMode L) (affineFlag L).piece p h :=
  fun p h x hx => Submodule.mem_sup_right (horizontal_current L 2 p h x hx)

end Atlas28
end

#print axioms Atlas28.horizontal_current
#print axioms Atlas28.horizontal_image
