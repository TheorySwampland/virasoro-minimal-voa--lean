/-
The passage from positive singular rank to a nonempty label type adapts
VOA/Examples/TwoSeriesSocleDualCore.lean, lines 338–346.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
-/
import Atlas28.Height
import VOA.Examples.TwoSeriesGenIncl

/-!
# Socle input without affine positivity

The adjacent two-series levels in the slice map are intentional. The index
of the horizontal affine representation is t+1. No graded-unitarity data
occur in the construction below.
-/

noncomputable section

namespace Atlas28

open VOA VOA.TwoSeries VOA.TwoSeries.StrictModel VOA.TwoSeries.DSSlice
open VOA.TwoSeries.SliceMap VOA.TwoSeries.ModelChar VOA.TwoSeries.StrictModel.HighDegSucc
open VOA.TwoSeries.StrictModel.HighEndpoint VOA.TwoSeries.StrictModel.PoincareZero
open VOA.SocleEval VOA.SocleDual VOA.KoszulConcrete VOA.ConcreteHodge
open VOA.GradedUnitaryCohomology VOA.Sl2CosetConcrete

theorem actual_spectrum (t : ℕ) : TwoSeriesSocleSpectrum (t+1) := by
  have hn : 1 ≤ t+1 := Nat.succ_pos _
  have hd : TwoSeriesModelDetects (t+1) :=
    twoSeriesModelDetects_of_dsSlice t (dsSliceMap _ _) (twoSeries_sliceArakawa t)
  have hj := ArrangementSym.jetPoincareCoreT0_of_symArrangement hn
    (GenIncl.symArrangementInclusion hn)
  have hh := jetPoincareHigh_of_two hn
    (jetPoincareHigh2_of_core (jetPoincareCore_of_T0 hj))
  apply twoSeriesSocleSpectrum_of_models
  intro p
  exact twoSeriesSocleModel_of_strict hn hd (twoSeriesModelCharacter_all _ hn) p
    (modelSocleSpectrum_of_membership (modelSocleMembership_of_jetPoincare hn hh p))

theorem actual_gap (t p h : ℕ) (hh : 0 < h) (c : ℂ)
    (s : GrA (twoSeriesLevels (t+1)) p)
    (hs : s ∈ sing (grRho (twoSeriesLevels (t+1)) p)
      (grDeg (twoSeriesLevels (t+1)) p) h c) (hne : s ≠ 0) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * ((t+1 : ℕ) : ℝ) + 1) * (j * ((j : ℝ) + 1)) := by
  let L := twoSeriesLevels (t+1)
  let S := sing (grRho L p) (grDeg L p) h c
  haveI := grDeg_finiteDimensional L p h
  haveI : FiniteDimensional ℂ S :=
    Submodule.finiteDimensional_of_le (show S ≤ grDeg L p h from fun _ hx => hx.1)
  have hn : S ≠ ⊥ := by
    intro he
    have hs' : s ∈ S := hs
    rw [he] at hs'
    exact hne hs'
  have hcard := lt_of_lt_of_le
    (Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hn))
    ((actual_spectrum t).rank_le p h c)
  exact Socle.gap_of_label_count hh (Nat.succ_pos t) c
    (fun i : SocleIndex (t+1) p => i.1.val) (fun i => i.2.val) hcard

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
  let y : aFil L (p+1) := ⟨x, piece_le_aFil' L (p+1) h hx⟩
  let s : GrA L (p+1) := Submodule.Quotient.mk y
  have hs : s ≠ 0 := by
    intro he
    have hy : y ∈ grKer L (p+1) := Submodule.Quotient.mk_eq_zero _ |>.mp he
    exact hn (mem_piece_of_mem_aFilL L ((affineFlag L).le_grading (p+1) h hx) hy)
  apply actual_gap t (p+1) h hh c s _ hs
  refine ⟨Submodule.mem_map.mpr ⟨y, hx, rfl⟩, ?_, ?_, ?_⟩
  · intro a i
    rw [show s = Submodule.Quotient.mk y from rfl, grRho_mk,
      Submodule.Quotient.mk_eq_zero]
    exact piece_le_aFil' L p _ (hkill a (i+1) (Nat.succ_pos i))
  · rw [show s = Submodule.Quotient.mk y from rfl, grRho_mk,
      Submodule.Quotient.mk_eq_zero]
    change aMode L 1 (↑(0 : ℕ)) x ∈ aFil L p
    rw [Nat.cast_zero, hf]
    exact Submodule.zero_mem _
  · rw [show s = Submodule.Quotient.mk y from rfl, grRho_mk,
      ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext hc

end Atlas28

#print axioms Atlas28.actual_spectrum
#print axioms Atlas28.actual_gap
#print axioms Atlas28.gap_on_representative
