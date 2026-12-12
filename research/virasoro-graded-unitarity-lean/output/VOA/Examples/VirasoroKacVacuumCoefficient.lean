/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 keeps the specialization of the full determinant.
import VOA.Examples.VirasoroKacSmallLabels

namespace VOA.InverseDS.VirasoroVerma
open VirModule Polynomial
open scoped Classical

/-- A full Kac identity on nonreal parameters extends to every nonzero
parameter by continuity of the ACTUAL Gram entries. Colliding nullities are
never added; it is the already established finite polynomial identity that
is specialized. -/
theorem vermaWeightDeterminant_kac_extend (n : ℕ)
    (hs : ∀ z : ℂ, z.im ≠ 0 →
      (vermaWeightGramPolynomial (vermaBSACharge z) n).det =
        Polynomial.C (∏ w : VermaPartitions n, vermaDiagonalContraction w.val) *
          kacWeightProduct z n)
    (t : ℂ) (ht : t ≠ 0) :
    (vermaWeightGramPolynomial (vermaBSACharge t) n).det =
      Polynomial.C (∏ w : VermaPartitions n, vermaDiagonalContraction w.val) *
        kacWeightProduct t n := by
  apply Polynomial.funext
  intro h
  rw [vermaWeightDeterminant_eval, eval_mul, eval_C]
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (VirasoroWardTopology.nonreal_dense t)
  apply tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin t {z : ℂ | z.im ≠ 0})
    ((vermaKacGramDet_continuousAt n h t ht).tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_const.mul (kacWeightProduct_eval_continuousAt n h t ht)).tendsto.mono_left
      nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he := congrArg (Polynomial.eval h) (hs z hz)
  simpa only [vermaWeightDeterminant_eval, eval_mul, eval_C] using! he

end VOA.InverseDS.VirasoroVerma
