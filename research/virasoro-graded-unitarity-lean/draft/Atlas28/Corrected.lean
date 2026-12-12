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
import Atlas28.Affine
import Atlas28.CorrectedSource

/-!
# Horizontal currents in the corrected filtration

This is a level-independent calculation. Both current and stress letters
have filtration cost one. The result descends to every image on which the
currents intertwine, in particular to the actual simple quotient.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace Atlas28

open VOA VOA.AffineVOA VOA.AffineVOA.Inst VOA.AffineVOA.CorrectedR
open CorrectedSource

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
    have hg := J_mem_gradingZA k a 0 h (v := x) hx.2
    rw [sub_zero] at hg
    exact hg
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
    simpa only [zero_add, Module.End.mul_apply, LinearMap.add_apply,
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

/-- The image of every horizontal generator is spanned by one negative
current applied to a vector in the previous step at lower weight. -/
theorem on_image {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : WakModule k →ₗ[ℂ] V) (N : Fin 3 → ℤ → Module.End ℂ V)
    (S : ℕ → ℤ → Submodule ℂ V)
    (hS : ∀ p h, S p h = (correctedAffineRWeightPiece k hk p h).map π)
    (hπ : ∀ a m x, N a m (π x) = π (J k a m x))
    (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ S (p+1) h, N a 0 x ∈ currentImages N S p h :=
  (universalData k hk).on_quotient (universalWords k hk) π N S hS hπ a p h

end Horizontal
end Atlas28

#check @Atlas28.Horizontal.universalData
#check @Atlas28.Horizontal.universalWords
#check @Atlas28.Horizontal.on_image
#print axioms Atlas28.Horizontal.universalData
#print axioms Atlas28.Horizontal.universalWords
#print axioms Atlas28.Horizontal.on_image
