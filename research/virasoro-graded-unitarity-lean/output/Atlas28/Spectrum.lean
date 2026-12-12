/-
The passage from positive singular rank to a nonempty label type adapts
VOA/Examples/TwoSeriesSocleDualCore.lean, lines 338–346.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
-/
import Atlas28.Transport
import Atlas28.Membership
import VOA.Examples.TwoSeriesArakawaUnconditional

/-!
# Socle input without affine positivity

The adjacent two-series levels in the slice map are intentional. The index
of the horizontal affine representation is t+1. No graded-unitarity data
occur in the construction below.
-/

noncomputable section

namespace Atlas28

open VOA VOA.TwoSeries VOA.TwoSeries.StrictModel VOA.TwoSeries.DSSlice
open VOA.TwoSeries.SliceMap VOA.TwoSeries.ModelChar
open VOA.SocleEval VOA.SocleDual VOA.KoszulConcrete VOA.ConcreteHodge
open VOA.GradedUnitaryCohomology VOA.Sl2CosetConcrete

theorem actual_spectrum (t : ℕ) : TwoSeriesSocleSpectrum (t+1) := by
  have hn : 1 ≤ t+1 := Nat.succ_pos _
  have hd : TwoSeriesModelDetects (t+1) :=
    twoSeriesModelDetects_of_dsSlice t (dsSliceMap _ _) (twoSeries_sliceArakawa t)
  apply twoSeriesSocleSpectrum_of_models
  intro p
  exact twoSeriesSocleModel_of_strict hn hd (twoSeriesModelCharacter_all _ hn) p
    (Jet.model_spectrum hn p)

/-- The rank slot on the actual simple quotient. At the successor index,
the full filtration kernel, the descended action, the conformal subspace
and the singular subspace are the respective upstream constructions. -/
theorem actual_rank (t : ℕ) :
    let L := twoSeriesLevels (t+1)
    SimpleAffine.RankBound L.kA L.aNoncritical (aMode L) (aMode_aFil L) (t+1) :=
  Transport.bound t (actual_spectrum t)

/-- A representative of the new step whose positive currents all drop a
step has nonzero singular class. The charge is not assumed integral. -/
theorem gap_on_representative (t p h : ℕ) (hh : 0 < h)
    (x : ASpace (twoSeriesLevels (t+1)))
    (hx : x ∈ (affineFlag (twoSeriesLevels (t+1))).piece (p+1) h)
    (hn : x ∉ (affineFlag (twoSeriesLevels (t+1))).piece p h)
    (c : ℂ) (hf : aMode (twoSeriesLevels (t+1)) 1 0 x = 0)
    (hc : aMode (twoSeriesLevels (t+1)) 2 0 x = c • x)
    (hkill : ∀ a (n : ℕ), 0 < n → aMode (twoSeriesLevels (t+1)) a n x ∈
      (affineFlag (twoSeriesLevels (t+1))).piece p ((h : ℤ)-n)) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * ((t+1 : ℕ) : ℝ) + 1) * (j * ((j : ℝ) + 1)) := by
  let L := twoSeriesLevels (t+1)
  exact SimpleAffine.gap_of_rank L.kA L.aNoncritical (aMode L) (aMode_aFil L)
    (t+1) (Nat.succ_pos t) (actual_rank t) p h hh x hx hn c hf hc hkill

end Atlas28

#check @Atlas28.actual_spectrum
#check @Atlas28.actual_rank
#check @VOA.TwoSeries.SliceMap.twoSeries_sliceArakawa
#check @VOA.TwoSeries.StrictModel.twoSeriesStrictModel
#print axioms VOA.AffineSl2BoundaryCharacter.coeff_character_le_product
#print axioms VOA.TwoSeries.StrictModel.ModelSymbol.injective_of_bound
#print axioms VOA.TwoSeries.StrictModel.modelCharacterBound_of
#print axioms VOA.TwoSeries.SliceMap.twoSeries_sliceArakawa
#print axioms VOA.TwoSeries.DSSlice.twoSeriesModelDetects_of_dsSlice
#print axioms VOA.TwoSeries.ModelChar.fermSeries_eq_product
#print axioms VOA.TwoSeries.ModelChar.fermSeries_le_model
#print axioms VOA.TwoSeries.ModelChar.twoSeriesModelCharacter_all
#print axioms VOA.TwoSeries.StrictModel.twoSeriesSocleModel_of_strict
#print axioms Atlas28.Jet.model_spectrum
#print axioms VOA.TwoSeries.TwoSeriesSocleModel.grSpectrum
#print axioms VOA.TwoSeries.twoSeriesSocleSpectrum_of_models
#print axioms Atlas28.actual_spectrum
#print axioms Atlas28.actual_rank
#print axioms Atlas28.gap_on_representative
