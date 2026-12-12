/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 makes this dependency explicit.
import VOA.Examples.TwoSeriesCharacterAGFormal
import VOA.Examples.TwoSeriesCharacterAGEval
import VOA.Examples.TwoSeriesCharacterAGCombinatorics
import VOA.Examples.TwoSeriesCharacterGramRank
import VOA.Examples.TwoSeriesCharacterEndpoint

/-!
# The Andrews–Gordon identity, and the vacuum character of `M(2, 2n+3)`

* `GG n i` — the Gordon generating series `Σ gC n i m N x^m q^N`; it satisfies Andrews'
  recursion `G_{a+1} = G_a + x^a q^a G_{n+1-a}(xq)` (`GG_rec`, from `gC_succ`).
* `HH n i = FF · A_i` satisfies the same recursion (`HH_rec`, from `AA_functional` and
  `FF_functional`) with the same boundary values; the recursion has a unique solution
  (`GG_eq_HH`, induction on the `q`-degree).
* `gordon_sum_eq_rcq` — **the Andrews–Gordon identity**, coefficientwise:
  `#{partitions of N into parts ≥ 2 with f_m + f_{m+1} ≤ n} = Σ_k (-1)^k p(N - k((2n+3)k+2n+1)/2)`.
* `gordonLowerBound_twoSeries` — `GordonLowerBound c_{2,2n+3} n`, **proved** for every `n`
  (Andrews–Gordon + the proved Feigin–Fuchs rank bound `KacGram.rcq_le_finrank`).
* `twoSeries_character` — `dim L(c_{2,2n+3})_N = Σ_r gordonCoeff n N r = rcq n N`.
* `twoSeries_hpbw` — the refined PBW character input `hpbw`, proved.

Everything is proved outright.  The coset-transfer consequence
`twoSeries_gradedUnitary_of_affine_invariants_gordon_final` (Affine GU ⇒ GU of `M(2,2n+3)`,
conditional on `hA` and `hinv`) is in `TwoSeriesCharacterGU.lean`, so that this
file does not import the graded-unitarity files.
-/

namespace VOA.TwoSeries

open VirGradedUnitarity VirGoodFil
open scoped BigOperators

/-- **The total Andrews–Gordon lower bound for `M(2, 2n+3)`, proved for every `n`.** -/
theorem gordonLowerBound_twoSeries (n : ℕ) :
    VOA.TwoSeriesCharacter.GordonLowerBound (twoSeriesLevels n).c n := by
  intro N
  rw [twoSeriesLevels_c_eq_bsaCharge]
  have h1 := VOA.TwoSeriesCharacter.AG.gordon_sum_eq_rcq n N
  have h2 := VOA.TwoSeriesCharacter.KacGram.rcq_le_finrank n N
  rw [← h1] at h2
  exact_mod_cast h2

/-- **The vacuum character of `M(2, 2n+3)`**: `dim L(c_{2,2n+3})_N` equals the Andrews–Gordon
count and the Rocha-Caridi alternating sum. -/
theorem twoSeries_character (n N : ℕ) :
    Module.finrank ℂ ((VOA.VirSimple.virasoroSimple (twoSeriesLevels n).c).grading (N : ℤ)) =
      ∑ r ∈ Finset.range (N + 1), VOA.TwoSeriesCharacter.gordonCoeff n (N : ℤ) r ∧
    ((∑ r ∈ Finset.range (N + 1), VOA.TwoSeriesCharacter.gordonCoeff n (N : ℤ) r : ℕ) : ℤ) =
      VOA.TwoSeriesCharacter.KacGram.rcq n N :=
  ⟨le_antisymm
    (VOA.TwoSeriesCharacter.finrank_grading_le_gordon _ n (twoSeries_hasJetRelations_all n) N)
    (gordonLowerBound_twoSeries n N),
   VOA.TwoSeriesCharacter.AG.gordon_sum_eq_rcq n N⟩

/-- **The refined PBW character of `M(2, 2n+3)`** — exactly the `hpbw` input, proved. -/
theorem twoSeries_hpbw (n : ℕ) :
    ∀ (N : ℤ) (p : ℕ), ∑ r ∈ Finset.range (p + 1), VOA.TwoSeriesCharacter.gordonCoeff n N r ≤
      Module.finrank ℂ ((virGradedFlag (twoSeriesLevels n).c).pieceIn p N) :=
  twoSeries_hpbw_of_gordonLowerBound n (gordonLowerBound_twoSeries n)

end VOA.TwoSeries
