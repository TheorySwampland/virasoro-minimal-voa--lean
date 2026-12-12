/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 omits the applications to minimal-model rigidity.
import VOA.Examples.VirasoroKacVacuumCoefficient

namespace VOA.InverseDS.VirasoroVerma
open VirModule
open scoped Classical

/-- Actual nonzero singular states at all relevant nonreal Kac labels imply
the full ordinary determinant identity at every nonzero parameter, including
collisions. This specializes polynomial identities, not nullspace counts. -/
theorem verma_kac_all_of_nonreal_singular (N : ℕ)
    (hs : ∀ z : ℂ, z.im ≠ 0 → ∀ r s : ℕ, 0 < r → 0 < s → r*s ≤ N →
      ∃ v : sortedSpan (vermaBSACharge z) (fusionKacWeight r s z) (r*s),
        v ≠ 0 ∧ vermaMode (vermaBSACharge z) (fusionKacWeight r s z) 1 v = 0 ∧
          vermaMode (vermaBSACharge z) (fusionKacWeight r s z) 2 v = 0)
    (t : ℂ) (ht : t ≠ 0) (k : ℕ) (hk : k ≤ N) :
    (vermaWeightGramPolynomial (vermaBSACharge t) k).det =
      Polynomial.C (∏ w : VermaPartitions k,vermaDiagonalContraction w.val) *
        kacWeightProduct t k := by
  apply vermaWeightDeterminant_kac_extend k _ t ht
  intro z hz
  apply vermaWeightDeterminant_eq_kac_of_singular _ z k hz
  intro i hi
  have hil := (Finset.mem_filter.mp hi).2
  have hw : fusionKacWeight (i.1.val+1:ℕ) (i.2.val+1:ℕ) z =
      fusionKacWeight ((i.1.val:ℂ)+1) ((i.2.val:ℂ)+1) z := by
    simp only [Nat.cast_add,Nat.cast_one]
  let S : ℂ → Prop := fun h => ∃ v : sortedSpan (vermaBSACharge z) h
      ((i.1.val+1)*(i.2.val+1)), v ≠ 0 ∧
      vermaMode (vermaBSACharge z) h 1 v = 0 ∧
      vermaMode (vermaBSACharge z) h 2 v = 0
  exact Eq.mp (congrArg S hw)
    (hs z hz (i.1.val+1) (i.2.val+1) (by omega) (by omega) (hil.trans hk))

end VOA.InverseDS.VirasoroVerma
