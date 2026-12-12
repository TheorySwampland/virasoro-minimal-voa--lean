/-
The homogeneous lift follows VOA/Examples/TwoSeriesHodgeGoodness.lean,
and the vanishing above weight follows AffineSl2BelowCriticalCompact.lean,
LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
-/
import Atlas28.SugawaraSum
import Atlas28.LowestCurrent
import VOA.Examples.TwoSeriesHodgeGoodness
import VOA.Examples.AffineSl2BelowCriticalFlag
import VOA.Examples.AffineSl2L0Cov
import Mathlib.Tactic.FinCases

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

private theorem contraction_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Fin 3 → ℤ → Module.End ℂ V) (h : ℕ) (x : V) :
    Lowest.contraction M h x = ∑ n ∈ Finset.Icc 1 h, SugawaraSum.pair M x n := by
  rw [Lowest.contraction, Square.X_apply, Square.modes, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Square.negMode_apply, Square.posMode, Fin.sum_univ_three]
  norm_num [Lowest.sugawaraWeight, Lowest.adjointColour, SugawaraSum.pair]

private theorem casimir_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Fin 3 → ℤ → Module.End ℂ V) (x : V) :
    Lowest.casimir M x = SugawaraSum.pair M x 0 := by
  rw [Lowest.casimir_expand]
  simp only [SugawaraSum.pair, Nat.cast_zero, neg_zero]

/-- Evaluate the normal-ordered zero mode before taking the quotient. -/
theorem universal_sugawara {k : ℂ} (hk : k + 2 ≠ 0) {t : ℕ}
    (x : WakModule k) (hx : x ∈ (universal k hk).grading t) :
    (t : ℂ) • x =
      (2 * (k + 2))⁻¹ • ∑ᶠ p : ℤ, SugawaraSum.normal (J k) x p := by
  have hκ : kappaInv = SugawaraSum.inverseForm := by
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hL := (universal k hk).L_zero_grading x hx
  rw [closed_L k hk 0, Lsug0_eq_finsum_L0sum, Int.cast_natCast] at hL
  simpa only [c0, dualCoxeter, L0sum_apply, sug0TermJ_apply, hκ, SugawaraSum.normal]
    using hL.symm

/-- On the actual corrected flag, each vector admits a homogeneous lift.
Modes numbered above the weight vanish on that lift, including all excess
terms when the induction cutoff strictly exceeds its weight. -/
theorem actual_sugawara_at (L : CosetLevels) (p t h : ℕ) (ht : t ≤ h)
    (x : ASpace L) (hx : x ∈ (affineFlag L).piece p t) :
    Lowest.contraction (aMode L) h x =
      ((L.kA + 2) * t) • x + (-1 / 2 : ℂ) • Lowest.casimir (aMode L) x := by
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  have hv' : v ∈ (universal L.kA L.aNoncritical).grading t := hv.2
  have hcut : ∀ a (n : ℕ), t < n → J L.kA a n v = 0 := by
    intro a n hn
    have hy := AffineSl2BelowCritical.J_mem_grading L.aNoncritical a n hv'
    rw [(universal L.kA L.aNoncritical).positivity _ (by omega)] at hy
    exact (Submodule.mem_bot ℂ).mp hy
  rw [contraction_pair, casimir_pair]
  exact SugawaraSum.quotient_sum (J L.kA) (aMode L)
    (QuotVOA.maxGradedIdeal (universal L.kA L.aNoncritical)).mkQ
    (aMode_mkQ L) L.aNoncritical ht v hcut (universal_sugawara L.aNoncritical v hv')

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
