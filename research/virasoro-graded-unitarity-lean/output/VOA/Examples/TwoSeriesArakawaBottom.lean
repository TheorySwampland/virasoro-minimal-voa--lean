/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
import VOA.Examples.TwoSeriesArakawaIntertwine
-- Atlas 28 uses the previously checked general lemmas only.
import VOA.Examples.VirasoroSingularRadical

-- Atlas 28 retains the charge calculations used by the unconditional argument.
namespace VOA.TwoSeries.SliceMap

open VOA.AffineVOA VOA.AffineVOA.SugawaraCov VOA.AffineVOA.Strong MvPolynomial
open VOA.VirModule VOA.TwoSeries.DSSlice VOA.VirSimple VOA.LeeYangCharacter
open VOA.TwoSeries.StrictModel VOA.SymbolModel VOA.AffineVOA.Inst
open VOA.GradedUnitaryCohomology VirGradedUnitarity Sl2CosetConcrete
open VOA.AffineSl2BoundaryMaximalIdeal
open scoped BigOperators

noncomputable section

variable (c k : ℂ) (hk : k + 2 ≠ 0)

/-! ## §3  Charge eigenvectors have a single graded component -/

theorem h0_J_letter (r : Fin 3) (μ : ℤ) (y : WakModule k) (lam : ℂ)
    (hy : J k 2 0 y = lam • y) :
    J k 2 0 (J k (rankColor r) μ y) =
      (lam - 2 * (1 - ((r : ℕ) : ℂ))) • J k (rankColor r) μ y := by
  rcases fin3_cases r with rfl | rfl | rfl
  · show J k 2 0 (J k 1 μ y) = (lam - 2 * (1 - (((0 : Fin 3) : ℕ) : ℂ))) • J k 1 μ y
    rw [h_f_comm, hy, map_smul, zero_add]
    norm_num; module
  · show J k 2 0 (J k 2 μ y) = (lam - 2 * (1 - (((1 : Fin 3) : ℕ) : ℂ))) • J k 2 μ y
    rw [h0_h_comm, hy, map_smul]
    norm_num
  · show J k 2 0 (J k 0 μ y) = (lam - 2 * (1 - (((2 : Fin 3) : ℕ) : ℂ))) • J k 0 μ y
    rw [h0_e_comm, hy, map_smul]
    norm_num; module

theorem h0_rword (l : List RLetter) :
    J k 2 0 (rword k l) = (-2 * (chl l : ℂ)) • rword k l := by
  induction l with
  | nil => simp [J_vacuum_nonneg k 2 le_rfl]
  | cons q l ih =>
      rw [rword_cons, chl_cons]
      change J k 2 0 (J k (rankColor (ofLex q).1) _ _) = _
      rw [h0_J_letter k _ _ _ _ ih]
      change _ = _ • J k (rankColor (ofLex q).1) _ _
      congr 1
      simp only [rk]
      push_cast
      ring

theorem Wslice_h0 (y : WakModule k) (a : ℤ) :
    Wslice c k hk (J k 2 0 y) a = (-2 * (a : ℂ)) • Wslice c k hk y a := by
  have h : (Finsupp.lapply a).comp ((Wslice c k hk).comp (J k 2 0)) =
      (-2 * (a : ℂ)) • (Finsupp.lapply a).comp (Wslice c k hk) := by
    apply LinearMap.ext_on_range (rword_span_eq_top k)
    intro l
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply]
    rw [h0_rword, map_smul, Wslice, chargeLift_rword, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with he
    · rw [he]
    · simp
  exact LinearMap.congr_fun h y

theorem Wslice_sum (y : WakModule k) :
    (Wslice c k hk y).sum (fun _ v => v) = W1 c k hk y := by
  have h : (Finsupp.lsum ℕ fun _ : ℤ => (LinearMap.id : VirUniv c →ₗ[ℂ] VirUniv c)).comp
      (Wslice c k hk) = W1 c k hk := by
    apply LinearMap.ext_on_range (rword_span_eq_top k)
    intro l
    rw [LinearMap.comp_apply, Wslice, chargeLift_rword]
    simp
  have := LinearMap.congr_fun h y
  simpa using! this

/-- The two-series central charge is the Drinfeld–Sokolov charge of the next boundary level. -/
theorem twoSeries_c_eq_cDS (m : ℕ) :
    (twoSeriesLevels m).c = cDS (twoSeriesLevels (m + 1)).kA := by
  rw [twoSeriesLevels_c, twoSeriesLevels_kA, boundaryCharge, cDS, level_eq]
  unfold boundaryMinimalCentralCharge
  have h1 : ((2 * (m + 1) + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * (m + 1))
  push_cast at h1 ⊢
  have h2 : (-2 + 2 / (2 * ((m : ℂ) + 1) + 1) + 2) ≠ 0 := by
    rw [show (-2 : ℂ) + 2 / (2 * ((m : ℂ) + 1) + 1) + 2 = 2 / (2 * ((m : ℂ) + 1) + 1) by ring]
    exact div_ne_zero two_ne_zero h1
  field_simp
  ring

end

end VOA.TwoSeries.SliceMap
