/-
The homogeneous lift follows VOA/Examples/TwoSeriesHodgeGoodness.lean,
and the vanishing above weight follows AffineSl2BelowCriticalCompact.lean,
LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
-/
import Atlas28.Wakimoto
import VOA.Examples.TwoSeriesHodgeGoodness

/-!
# The Sugawara identity on the two-series affine simple quotient

The starting point is the unpaired vector identity
`Lsug0_eq_finsum_L0sum` of LeanVOA. The normal ordering, truncation
and descent are handled in `Atlas28.SugawaraSum`. No form, real structure,
positive layer, or choice of section of the quotient is used here.
-/

noncomputable section

namespace Atlas28

open VOA VOA.TwoSeries VOA.AffineVOA VOA.AffineVOA.Inst
open VOA.AffineVOA.SugawaraCov VOA.AffineSl2GeneralRigidity

/-- On the actual corrected flag, each vector admits a homogeneous lift.
Modes numbered above the weight vanish on that lift, including all excess
terms when the induction cutoff strictly exceeds its weight. -/
theorem actual_sugawara_at (L : CosetLevels) (p t h : ℕ) (ht : t ≤ h)
    (x : ASpace L) (hx : x ∈ (affineFlag L).piece p t) :
    Lowest.contraction (aMode L) h x =
      ((L.kA + 2) * t) • x + (-1 / 2 : ℂ) • Lowest.casimir (aMode L) x := by
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  exact wakimoto_contraction L.aNoncritical (aMode L)
    (QuotVOA.maxGradedIdeal (universal L.kA L.aNoncritical)).mkQ
    (aMode_mkQ L) ht v hv.2

/-- `CurrentData.sugawara` at the boundary level `k = -2 + 2/(2m+1)`.
The numerical presentation of `twoSeriesLevels 1` is covered as well. -/
theorem actual_sugawara (m p t h : ℕ) (ht : t ≤ h) :
    ∀ x ∈ (affineFlag (twoSeriesLevels m)).piece p t,
      Lowest.contraction (aMode (twoSeriesLevels m)) h x =
        (2 / ((2 * m + 1 : ℕ) : ℂ) * t) • x +
          (-1 / 2 : ℂ) • Lowest.casimir (aMode (twoSeriesLevels m)) x := by
  intro x hx
  have hk : (twoSeriesLevels m).kA + 2 = 2 / ((2 * m + 1 : ℕ) : ℂ) := by
    rw [twoSeriesLevels_kA, VOA.TwoSeries.level_eq]
    ring
  rw [← hk]
  exact actual_sugawara_at (twoSeriesLevels m) p t h ht x hx

end Atlas28

#check @Atlas28.actual_sugawara
#print axioms Atlas28.actual_sugawara
