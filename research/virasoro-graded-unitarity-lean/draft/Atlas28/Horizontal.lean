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
import Atlas28.HorizontalCore
import VOA.Examples.AdamovicSymbolDescent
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
open VOA.AffineSl2BelowCritical (J_mem_grading)
open VOA.ConcreteHodge (correctedPiece_J_nonneg)
open VOA.AdamovicSymbol (wordWt letterWt letterOp letterOp_current letterOp_sugawara
  correctedWordState_cons' correctedWordState_mem_grading weightPiece_le_wordSpanWt)

namespace Horizontal

variable (k : ℂ) (hk : k + 2 ≠ 0)

/-- A stress letter is a single factor of the corrected filtration. -/
def stressOp (r : ℕ) : Module.End ℂ (WakModule k) :=
  letterOp k hk (.sugawara, r)

/-- The universal current system satisfies the two required commutators
at every noncritical level. -/
theorem universalData :
    HorizontalData (J k) (correctedAffineRWeightPiece k hk)
      (stressOp k hk) VOA.AffineVOA.fabc where
  mono i j h hij := (correctedAffineRFlag k hk).mono h hij
  preserve a p h x hx := by
    refine ⟨correctedPiece_J_nonneg k hk a (le_refl 0) hx.1, ?_⟩
    have hg := J_mem_grading hk a 0 (n := h) (x := x) hx.2
    rwa [sub_zero] at hg
  stress r p h x hx := by
    let W := affineSl2VOA_closed k hk
    have hw : W.conformalVector ∈ (correctedAffineRFlag k hk).piece 1 2 :=
      ⟨conformalVector_mem_piece_one k hk, W.conformalVector_mem_grading_two⟩
    have hc : (correctedAffineRFlag k hk).ModeCompatible :=
      correctedAffineRFlag_modeCompatible k hk
    have ht := hc (p := 1) (q := p) (m := 2) (n := h) (k := -(r : ℤ) - 1)
      (u := W.conformalVector) (v := x) hw hx
    rw [Nat.add_comm 1 p, show 2 + h - (-(r : ℤ) - 1) - 1 = h + r + 2 by omega] at ht
    exact ht
  bracket a b n hn x := by
    have hc := current_comm k a b 0 (-(n : ℤ))
    rw [ite_eq_right (by omega : ¬ (0 : ℤ) + -(n : ℤ) = 0), add_zero] at hc
    have he := LinearMap.congr_fun (sub_eq_iff_eq_add.mp hc) x
    simpa only [zero_add, mul_apply_eq_comp, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply] using he
  covariance r a m x := by
    simp only [stressOp, letterOp_sugawara]
    exact Vir.Lcomm_J_apply k hk (-(r : ℤ) - 2) a m x

/-- The homogeneous spanning result is independent of the special level
used elsewhere in the Adamović symbol construction. -/
theorem universalWords :
    CorrectedWords (J k) (correctedAffineRWeightPiece k hk) (stressOp k hk)
      (correctedWordState k hk) wordWt where
  spans := weightPiece_le_wordSpanWt k hk
  mem w := ⟨correctedWordState_mem_piece k hk w le_rfl,
    correctedWordState_mem_grading k hk w⟩
  vacuum a := by
    rw [correctedWordState_nil, closed_vacuum, J_vacuum_nonneg k a (le_refl 0)]
  head := by
    rintro ⟨g, r⟩ w
    cases g with
    | current b =>
      refine Or.inl ⟨b, r+1, Nat.succ_pos _, ?_, ?_⟩
      · simp only [wordWt, List.map_cons, List.sum_cons, letterWt]
        omega
      · rw [correctedWordState_cons', letterOp_current,
          show -(r : ℤ) - 1 = -((r+1 : ℕ) : ℤ) by omega]
    | sugawara =>
      refine Or.inr ⟨r, ?_, rfl⟩
      simp only [wordWt, List.map_cons, List.sum_cons, letterWt]
      omega

end Horizontal

/-- Exact inclusion for the three zero modes on the actual simple affine
quotient, at every coset level, weight and length. -/
theorem horizontal_current (L : CosetLevels) (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ (affineFlag L).piece (p+1) h,
      aMode L a 0 x ∈ currentImages (aMode L) (affineFlag L).piece p h :=
  (Horizontal.universalData L.kA L.aNoncritical).on_quotient
    (Horizontal.universalWords L.kA L.aNoncritical)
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
