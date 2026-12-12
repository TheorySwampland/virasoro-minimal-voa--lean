/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains the two continuity lemmas for all levels.
-- The independent small-label application and its fusion states are omitted.
import VOA.Examples.VirasoroKacProduct
import VOA.Examples.VirasoroWardClosedKernel

namespace VOA.InverseDS.VirasoroVerma
open VirModule
open scoped Classical

/-- The evaluated expected product is continuous away from parameter zero.
Only a finite product of rational Kac weights occurs; coincident roots cause
no singularity in the product itself. -/
theorem kacWeightProduct_eval_continuousAt (n : ℕ) (h t : ℂ) (ht : t≠0) :
    ContinuousAt (fun z => (kacWeightProduct z n).eval h) t := by
  simp only [kacWeightProduct,Polynomial.eval_prod,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  unfold fusionKacWeight
  fun_prop (disch := exact mul_ne_zero (by norm_num) ht)

/-- Actual scalar Gram determinants vary continuously along the Kac charge
curve. The proof uses evaluation of the already proved two-variable Gram
polynomial and does not assume any determinant factorization. -/
theorem vermaKacGramDet_continuousAt (n : ℕ) (h t : ℂ) (ht : t≠0) :
    ContinuousAt (fun z => (vermaGramMatrix (vermaBSACharge z) h n).det) t := by
  have he : (fun z => (vermaGramMatrix (vermaBSACharge z) h n).det)=
      (fun z => MvPolynomial.eval (fun i : Fin 2 => if i=0 then vermaBSACharge z else h)
        (vermaGramPolynomial n).det) := by
    funext z
    simpa using! (vermaGramPolynomial_det_eval (vermaBSACharge z) h n).symm
  rw [he]
  apply (MvPolynomial.continuous_eval _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  split_ifs
  · unfold vermaBSACharge
    fun_prop (disch := assumption)
  · exact continuousAt_const

end VOA.InverseDS.VirasoroVerma
