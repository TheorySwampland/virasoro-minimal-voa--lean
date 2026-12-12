/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/

-- Atlas 28 selection from VOA/Examples/AffineSl2Rigidity43.lean.
-- Reduced imports and a separate namespace. All six bodies are unchanged.
-- Original source at LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
import VOA.Examples.AffineSl2VOAInstance
import VOA.Core.InvariantFormRadical

set_option maxSynthPendingDepth 3
open scoped BigOperators
open Module (End)
open VOA VOA.AffineVOA VOA.AffineLie
open VOA.VertexOperatorAlgebra VOA.AffineVOA.Inst VOA.LiRadical

namespace Atlas28.PrimarySource

/-- **Weight-one adjointness.**  For `u` of conformal weight `1` with `L₁u = 0`, full invariance
`(u₍ₙ₎a|b) = (-1)^{wt} ∑_{j ≤ wt} (1/j!)((L₁ʲu)₍₂wt-n-2-j₎a|b)` has only its `j = 0` term, and
reads `(u₍ₙ₎a|b) = -(a|u₍₋ₙ₎b)`.

This is the whole of §C's mechanism, and it is exactly the identity Linshaw–Qi's Theorem 3.1
would need in order to replace the citation to [L, Thm 4.11]. -/
theorem weightOne_adj {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    {W : VertexOperatorAlgebra 𝒱} {B : InvariantForm W}
    (hB : B.IsFullyInvariant) {u : 𝒱} (hu : u ∈ W.grading 1) (hu1 : W.L 1 u = 0)
    (n : ℤ) (a b : 𝒱) :
    B.form (W.smul u n a) b = - B.form a (W.smul u (-n) b) := by
  have h := hB 1 u hu n a b
  rw [show ((1 : ℤ)).toNat + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, pow_one, Module.End.one_apply, hu1,
    PreVertexAlgebra.smul_zero_left, map_zero, smul_zero, add_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul] at h
  rw [h, show (2 * (1 : ℤ) - n - 2 - (0 : ℕ)) = -n from by push_cast; ring]
  simp [zpow_one]

/-! ### Word degrees -/

/-- Creation words have non-negative degree. -/
theorem wordDegA_nonneg : ∀ l : List (Fin 3 × ℕ), 0 ≤ wordDegA l
  | [] => le_of_eq rfl
  | (ai :: rest) => by
      rw [wordDegA_cons]
      have := wordDegA_nonneg rest
      have h2 : (0 : ℤ) ≤ (ai.2 : ℤ) := Int.natCast_nonneg _
      omega

/-- The only creation word of degree `0` is the empty one. -/
theorem wordDegA_eq_nil_of_zero : ∀ {l : List (Fin 3 × ℕ)}, wordDegA l = 0 → l = []
  | [], _ => rfl
  | (ai :: rest), h => by
      rw [wordDegA_cons] at h
      have := wordDegA_nonneg rest
      have h2 : (0 : ℤ) ≤ (ai.2 : ℤ) := Int.natCast_nonneg _
      omega

/-- The creation words of degree `1` are exactly the single currents `J^a₍₋₁₎|0⟩`. -/
theorem wordDegA_eq_one : ∀ {l : List (Fin 3 × ℕ)}, wordDegA l = 1 → ∃ a : Fin 3, l = [(a, 0)]
  | [], h => by rw [wordDegA_nil] at h; exact absurd h (by norm_num)
  | (ai :: rest), h => by
      rw [wordDegA_cons] at h
      have hr := wordDegA_nonneg rest
      have h2 : (0 : ℤ) ≤ (ai.2 : ℤ) := Int.natCast_nonneg _
      have hn : (ai.2 : ℤ) = 0 := by omega
      have hrest : wordDegA rest = 0 := by omega
      refine ⟨ai.1, ?_⟩
      rw [wordDegA_eq_nil_of_zero hrest]
      have hz : ai.2 = 0 := by exact_mod_cast hn
      rw [← hz]

/-! ### `L₁` kills the weight-one subspace -/

/-- `ω₍₂₎` kills the degree-1 word span: a degree-1 word is a single current, and currents are
weight-1 primaries (`Vir.current_primary`). -/
theorem omega2_hspan_one (k : ℂ) (hk : k + 2 ≠ 0) {v : WakModule k} (hv : v ∈ HSpan k 1) :
    mode (YA k hk (omegaA k)) 2 v = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := hz
      obtain ⟨a, rfl⟩ := wordDegA_eq_one hl
      rw [wordStateA_cons, wordStateA_nil]
      exact_mod_cast Vir.current_primary k hk a
  | zero => rw [map_zero]
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [map_smul, ihx, smul_zero]

/-- **`L₁𝒱₁ = 0` for the affine `𝔰𝔩₂` VOA at any non-critical level.**  This is the standing
hypothesis `hqp` of `canonicalInvariantForm`, and it is what makes the canonical invariant form
available for `V^k(𝔰𝔩₂)` at all. -/
theorem L1_grading_one (k : ℂ) (hk : k + 2 ≠ 0) (v : WakModule k)
    (hv : v ∈ (affineSl2VOA_closed k hk).grading 1) :
    (affineSl2VOA_closed k hk).L 1 v = 0 := by
  have hL : (affineSl2VOA_closed k hk).L 1 = mode (YA k hk (omegaA k)) 2 := by
    rw [VertexOperatorAlgebra.L_def, closed_Y, closed_conformalVector]
    norm_num
  rw [closed_grading] at hv
  rw [hL]
  exact omega2_hspan_one k hk (gradingZA_le_hspan k 1 hv)

end Atlas28.PrimarySource

#check @Atlas28.PrimarySource.weightOne_adj
#check @Atlas28.PrimarySource.L1_grading_one
#print axioms Atlas28.PrimarySource.weightOne_adj
#print axioms Atlas28.PrimarySource.L1_grading_one
#print axioms VOA.PBWTheorem.bottom_injective
#print axioms VOA.pbw
#print axioms VOA.AffineVOA.Inst.closed_vacuum_ne_zero
