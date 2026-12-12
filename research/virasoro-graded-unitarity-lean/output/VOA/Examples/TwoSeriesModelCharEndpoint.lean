/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
import VOA.Examples.TwoSeriesModelCharCountG

-- Atlas 28 uses the model character estimate for every positive n.
namespace VOA.TwoSeries.ModelChar

open VOA.TwoSeries.StrictModel VOA.GradedUnitaryCohomology VirGradedUnitarity
open Sl2CosetConcrete VOA.TwoSeries

noncomputable section

theorem twoSeriesModelCharacter_all (n : ℕ) (hn : 1 ≤ n) : TwoSeriesModelCharacter n := by
  intro N
  rw [← fermSeries_eq_product n]
  exact fermSeries_le_model hn N

def twoSeriesStrictModel_all {n : ℕ} (hn : 1 ≤ n) (det : TwoSeriesModelDetects n) (r : ℕ) :
    StrictModelMap n r :=
  twoSeriesStrictModel hn det (twoSeriesModelCharacter_all n hn) r

/-- **Affine GU ⇒ GU of `M(2, 2n+3)` for every `n ≥ 1`**, `#print axioms`-clean,
conditional only on `hA`, detection `TwoSeriesModelDetects n`, and the model socle data; the
model character bound is discharged. -/
theorem twoSeries_gradedUnitary_of_strictModel_det (n : ℕ) (hn : 1 ≤ n)
    (hA : GradedUnitary (affineForm (twoSeriesLevels n)) (affineRealStructure (twoSeriesLevels n))
      (affineFlag (twoSeriesLevels n)))
    (det : TwoSeriesModelDetects n) (spec : ∀ r, ModelSocleSpectrum n r) :
    VirGradedUnitary (twoSeriesLevels n).c (targetRealStructure (twoSeriesLevels n)) :=
  twoSeries_gradedUnitary_of_strictModel n hn hA det (twoSeriesModelCharacter_all n hn) spec

end

end VOA.TwoSeries.ModelChar
