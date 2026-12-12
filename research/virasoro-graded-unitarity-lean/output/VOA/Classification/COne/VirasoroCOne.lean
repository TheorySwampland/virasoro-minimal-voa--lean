/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains the general partition bijection, Kac formula and
-- local composition series definition. All c=1 applications are omitted.
import VOA.Core.VertexOperatorAlgebra
import VOA.Examples.VirasoroScreeningKacRoots
import VOA.Examples.VirasoroVermaQuotientDimensions
import Mathlib.Combinatorics.Enumerative.Partition.Basic

open Finset
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace VOA.Classification.COne

open VOA.InverseDS.VirasoroVerma VOA.VirasoroScreening
-- `VermaPartitions n` has no `DecidableEq` instance; the library's Gram/Kac files use the same.
open scoped Classical

universe u

/-- `VermaPartitions n` (creation multisets of energy `n`) is in bijection with `Nat.Partition n`
(shift every mode index by one). -/
theorem card_vermaPartitions_eq (n : ℕ) :
    Fintype.card (VermaPartitions n) = Fintype.card n.Partition := by
  rw [← vermaMultisetPartitions_card]
  refine Fintype.card_congr
    { toFun := fun s => ⟨s.val.map (· + 1), fun {i} hi => by
          obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hi; omega,
          by simpa [vermaMultisetEnergy] using! s.property⟩
      invFun := fun p => ⟨p.parts.map (· - 1), by
          rw [vermaMultisetEnergy, Multiset.map_map]
          refine Eq.trans ?_ p.parts_sum
          congr 1
          conv_rhs => rw [← Multiset.map_id p.parts]
          refine Multiset.map_congr rfl fun i hi => ?_
          have := p.parts_pos hi
          simp only [Function.comp_apply, id]; omega⟩
      left_inv := fun s => by
          apply Subtype.ext
          simp [Multiset.map_map]
      right_inv := fun p => by
          apply Nat.Partition.ext
          simp only [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id p.parts]
          refine Multiset.map_congr rfl fun i hi => ?_
          have := p.parts_pos hi
          simp only [Function.comp_apply, id]; omega }

/-- The Kac determinant formula evaluated at `h`, unconditionally for every `t ≠ 0`. -/
theorem kac_determinant_eval (t : ℂ) (ht : t ≠ 0) (h : ℂ) (n : ℕ) :
    (vermaGramMatrix (vermaBSACharge t) h n).det =
      (∏ w : VermaPartitions n, vermaDiagonalContraction w.val) *
        (kacWeightProduct t n).eval h := by
  rw [← vermaWeightDeterminant_eval,
    verma_kac_all_of_nonreal_singular n
      (fun z hz r s hr hs _ => screening_nonreal_kac_singular z hz r s hr hs) t ht n le_rfl,
    Polynomial.eval_mul, Polynomial.eval_C]

def VirLocalCompositionSeries : Prop :=
  ∀ (c : ℂ) (M : Type u) [AddCommGroup M] [Module ℂ M] (grading : ℤ → Submodule ℂ M)
    (L : ℤ → Module.End ℂ M),
    DirectSum.IsInternal grading →
    (∀ n, FiniteDimensional ℂ (grading n)) →
    (∀ n : ℤ, n < 0 → grading n = ⊥) →
    (∀ (n : ℤ) (v : M), v ∈ grading n → L 0 v = (n : ℂ) • v) →
    (∀ (m n : ℤ) (v : M), v ∈ grading n → L m v ∈ grading (n - m)) →
    (∀ m n : ℤ, ⁅L m, L n⁆ = ((m : ℂ) - n) • L (m + n)
      + (if m + n = 0 then (((m : ℂ) ^ 3 - m) / 12 * c) • (1 : Module.End ℂ M) else 0)) →
    ∃ A : ℕ → ℕ, ∀ N : ℕ, Module.finrank ℂ (grading N) =
      ∑ h ∈ range (N + 1), A h * Module.finrank ℂ (vermaSimpleLevel c (h : ℂ) (N - h))

/-! ## The formal step -/

/-- `L_m` maps `V_n` into `V_{n-m}`. -/
theorem VertexOperatorAlgebra.L_mem_grading {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (V : VertexOperatorAlgebra 𝒱) (m n : ℤ) (v : 𝒱) (hv : v ∈ V.grading n) :
    V.L m v ∈ V.grading (n - m) := by
  have := V.grading_mode V.conformalVector V.conformal_mem v hv (m + 1)
  rw [show (2 : ℤ) + n - (m + 1) - 1 = n - m by ring] at this
  exact this

end VOA.Classification.COne
end
