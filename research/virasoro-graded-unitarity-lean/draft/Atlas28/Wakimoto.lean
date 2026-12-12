/-
The mode expansion and the grade calculation use AffineSl2VOA.lean and
AffineSl2L0Cov.lean in LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see VOA/LICENSE).
Here the result is transported to any intertwining image, with arbitrary
cutoff above the grade and no choice of invariant pairing.
-/
import Atlas28.SugawaraSum
import VOA.Examples.AffineSl2L0Cov
import Mathlib.Tactic.FinCases

/-!
# Positive-current contraction on a homogeneous affine vacuum vector

Apply the energy identity on the universal module. The upper endpoint can
exceed the original grade, as required for the lower-weight vectors in the
induction. Descent uses only the intertwining relation on current modes.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace Atlas28

open VOA VOA.AffineVOA VOA.AffineVOA.SugawaraCov

theorem universal_sugawara {k : ℂ} (hk : k + 2 ≠ 0) {t : ℕ}
    (x : WakModule k) (hx : x ∈ gradingZA k t) :
    (t : ℂ) • x =
      (2 * (k + 2))⁻¹ • ∑ᶠ p : ℤ, SugawaraSum.normal (J k) x p := by
  have hκ : kappaInv = SugawaraSum.inverseForm := by
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hL := hYA_L0 k hk x hx
  rw [YA_omega_eq, show mode (sugawaraField k) 1 = Lsug k 0 from by rw [Lsug_def]; rfl,
    Lsug0_eq_finsum_L0sum, Int.cast_natCast] at hL
  simpa only [c0, dualCoxeter, L0sum_apply, sug0TermJ_apply, hκ, SugawaraSum.normal]
    using hL.symm

theorem wakimoto_contraction {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℂ} (hk : k + 2 ≠ 0)
    (N : Fin 3 → ℤ → Module.End ℂ V) (π : WakModule k →ₗ[ℂ] V)
    (hπ : ∀ a n x, N a n (π x) = π (J k a n x))
    {t h : ℕ} (ht : t ≤ h) (x : WakModule k) (hx : x ∈ gradingZA k t) :
    Lowest.contraction N h (π x) =
      ((k + 2) * t) • π x + (-1 / 2 : ℂ) • Lowest.casimir N (π x) := by
  refine SugawaraSum.quotient_contraction (J k) N π hπ hk ht x ?_
    (universal_sugawara hk x hx)
  intro a n hn
  exact J_gradingZA_eq_zero k a (by exact_mod_cast hn) hx

end Atlas28

#check @Atlas28.universal_sugawara
#check @Atlas28.wakimoto_contraction
#print axioms VOA.AffineVOA.SugawaraCov.Lsug0_eq_finsum_L0sum
#print axioms VOA.AffineVOA.SugawaraCov.hYA_L0
#print axioms Atlas28.universal_sugawara
#print axioms Atlas28.wakimoto_contraction
