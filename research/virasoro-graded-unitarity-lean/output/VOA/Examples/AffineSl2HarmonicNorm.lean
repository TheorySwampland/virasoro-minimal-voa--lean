/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
-- Atlas 28 retains the arbitrary-level harmonic pairing.
import VOA.Examples.AffineSl2Singular
import VOA.Examples.AffineSl2VOAInstance
import VOA.Core.InvariantFormAdjoint
import VOA.Core.InvariantFormFHL2

namespace VOA.AffineVOA.HarmonicNorm

open VOA.VertexOperatorAlgebra
open VOA.AffineVOA.Inst
open VOA.Sl2Sing

noncomputable section

/-- The highest horizontal harmonic `e_{-1}^r 1`. -/
noncomputable def eHarmonic (k : ℂ) : ℕ → WakModule k
  | 0 => vacuumA k
  | r + 1 => J k colE (-1) (eHarmonic k r)

/-- The lowest horizontal harmonic `f_{-1}^r 1`. -/
noncomputable def fHarmonic (k : ℂ) : ℕ → WakModule k
  | 0 => vacuumA k
  | r + 1 => J k colF (-1) (fHarmonic k r)

@[simp] theorem eHarmonic_zero (k : ℂ) : eHarmonic k 0 = vacuumA k := rfl

@[simp] theorem eHarmonic_succ (k : ℂ) (r : ℕ) :
    eHarmonic k (r + 1) = J k colE (-1) (eHarmonic k r) := rfl

@[simp] theorem fHarmonic_zero (k : ℂ) : fHarmonic k 0 = vacuumA k := rfl

@[simp] theorem fHarmonic_succ (k : ℂ) (r : ℕ) :
    fHarmonic k (r + 1) = J k colF (-1) (fHarmonic k r) := rfl

/-- The horizontal Cartan weight of `e_{-1}^r 1` is `2r`. -/
theorem H0_eHarmonic (k : ℂ) (r : ℕ) :
    J k colH 0 (eHarmonic k r) = (2 * (r : ℂ)) • eHarmonic k r := by
  induction r with
  | zero => simp [H_vac0]
  | succ r ih =>
      rw [eHarmonic_succ, HEs k 0 (-1) (-1) (by norm_num), ih, map_smul]
      rw [← add_smul]
      congr 1
      push_cast
      ring

/-- The lowering mode `f_1` gives the standard harmonic recurrence. -/
theorem F1_eHarmonic_succ (k : ℂ) (r : ℕ) :
    J k colF 1 (eHarmonic k (r + 1)) =
      (((r + 1 : ℕ) : ℂ) * (k - (r : ℂ))) • eHarmonic k r := by
  induction r with
  | zero =>
      simpa using F1E1 k
  | succ r ih =>
      rw [eHarmonic_succ, FEz k 1 (-1) (by norm_num), ih, map_smul,
        H0_eHarmonic]
      rw [← eHarmonic_succ k r]
      rw [← sub_smul, ← add_smul]
      congr 1
      push_cast
      ring

/-- For a weight-one quasi-primary current, full FHL invariance says that `J_{-1}` is adjoint to
`-J_1` for the invariant bilinear form. -/
theorem form_J_negOne_left {k : ℂ} (hk : k + 2 ≠ 0)
    (B : InvariantForm (affineSl2VOA_closed k hk)) (hB : B.IsFullyInvariant)
    (hqp : ∀ v, v ∈ (affineSl2VOA_closed k hk).grading 1 →
      (affineSl2VOA_closed k hk).L 1 v = 0)
    (a : Fin 3) (x y : WakModule k) :
    B.form (J k a (-1) x) y = -B.form x (J k a 1 y) := by
  have hu := currentState_mem_grading k hk a
  have hadj := adjMode_eq_fullInvariant_rhs B hB (currentState k a) hu (-1) x y
  rw [smul_currentState_eq_J] at hadj
  have hL1 : (affineSl2VOA_closed k hk).L 1 (currentState k a) = 0 := hqp _ hu
  rw [hadj]
  simp [adjMode_def, Finset.sum_range_succ, hL1, smul_currentState_eq_J]

/-- Successive lowest/highest harmonic pairings differ by the explicit linear factor
`-(r+1)(k-r)`. -/
theorem form_fHarmonic_eHarmonic_succ {k : ℂ} (hk : k + 2 ≠ 0)
    (B : InvariantForm (affineSl2VOA_closed k hk)) (hB : B.IsFullyInvariant)
    (hqp : ∀ v, v ∈ (affineSl2VOA_closed k hk).grading 1 →
      (affineSl2VOA_closed k hk).L 1 v = 0)
    (r : ℕ) :
    B.form (fHarmonic k (r + 1)) (eHarmonic k (r + 1)) =
      -(((r + 1 : ℕ) : ℂ) * (k - (r : ℂ))) *
        B.form (fHarmonic k r) (eHarmonic k r) := by
  rw [fHarmonic_succ, form_J_negOne_left hk B hB hqp, F1_eHarmonic_succ]
  simp only [map_smul, smul_eq_mul]
  ring

/-- Closed product formula for the invariant bilinear pairing of the lowest and highest
horizontal harmonics. -/
theorem form_fHarmonic_eHarmonic {k : ℂ} (hk : k + 2 ≠ 0)
    (B : InvariantForm (affineSl2VOA_closed k hk)) (hB : B.IsFullyInvariant)
    (hn : B.Normalized)
    (hqp : ∀ v, v ∈ (affineSl2VOA_closed k hk).grading 1 →
      (affineSl2VOA_closed k hk).L 1 v = 0)
    (r : ℕ) :
    B.form (fHarmonic k r) (eHarmonic k r) =
      (-1 : ℂ) ^ r * (Nat.factorial r : ℂ) *
        ∏ j ∈ Finset.range r, (k - (j : ℂ)) := by
  induction r with
  | zero =>
      have h0 : B.form (vacuumA k) (vacuumA k) = 1 := hn.vacuum_self
      simpa using h0
  | succ r ih =>
      rw [form_fHarmonic_eHarmonic_succ hk B hB hqp, ih,
        Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      ring

end
end VOA.AffineVOA.HarmonicNorm
