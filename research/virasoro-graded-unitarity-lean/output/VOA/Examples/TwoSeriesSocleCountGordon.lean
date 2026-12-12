/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
import VOA.Examples.TwoSeriesSocleCountWords
import VOA.Examples.TwoSeriesInvariantsSocle

/-!
# The socle-word count is the Andrews–Gordon count

* `socleWordCount_eq` — `socleWordCount n N r = gordonCoeff n N r` for all `n, N, r`:
  the socle-word count (words in `0, …, n-1` weighted by inversions and tails, times
  bounded-part partitions) equals the number of partitions of `N` into `r` parts `≥ 2` with
  `f_m + f_{m+1} ≤ n`.  Proof: `gapTwoCoefficient` is a coefficient of `1/(q)_{N₁}`
  (`gap_eq`), the word sum is the content sum by MacMahon (`sum_words_eq`), the content sum is
  the peeled multisum `F_{n,1}` (`coeff_F_one_eq`), and `F_{n,1}` is the Gordon series by
  Andrews' recursion (`coeff_F_one`).
* `socleWordGordon` — **`SocleWordGordon n` is proved for every `n`.**
* `VOA.TwoSeries.twoSeries_gradedUnitary_of_socleInput` — Affine GU ⇒ GU of
  `M(2, 2n+3)`, conditional only on `hA` and the affine socle input `TwoSeriesSocleInput n`.
-/

-- Atlas 28 moves the counting proof to TwoSeriesSocleCountIdentity.
namespace VOA.TwoSeries

open VOA.SocleEval VOA.CyclicEval VOA.InvariantSymbol MvPolynomial Module
open VOA.ConcreteHodge VOA.SymbolModel VOA.GradedUnitaryCohomology VirGradedUnitarity
open Sl2CosetConcrete

/-- **Affine GU ⇒ GU of `M(2, 2n+3)`, with the combinatorial input discharged.**
`#print axioms`-clean, conditional only on `hA` and the affine socle input `S`. -/
theorem twoSeries_gradedUnitary_of_socleInput (n : ℕ)
    (hA : GradedUnitary (affineForm (twoSeriesLevels n)) (affineRealStructure (twoSeriesLevels n))
      (affineFlag (twoSeriesLevels n)))
    (S : TwoSeriesSocleInput n) :
    VirGradedUnitary (twoSeriesLevels n).c (targetRealStructure (twoSeriesLevels n)) :=
  twoSeries_gradedUnitary_of_socle n hA S (VOA.SocleCount.socleWordGordon n)

end VOA.TwoSeries
