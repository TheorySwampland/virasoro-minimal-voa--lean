import Atlas28.Boundary
import VOA.Classification.COne.VirasoroCOne

/-!
# The Kac determinant at the exact Atlas central charge

The parameter supplied to the screening computation is 2/q. Evaluation
at this real rational number follows from the nonreal parameter
calculation via the polynomial identity, before specializing the weight.
-/
noncomputable section
namespace Atlas28.Determinant

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA.InverseDS.VirasoroVerma
open scoped Classical

theorem charge (q : ℕ) (hq : 0 < q) :
    (centralCharge q : ℂ) = vermaBSACharge (2 / (q : ℂ)) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold centralCharge vermaBSACharge
  push_cast
  field_simp
  ring

theorem gram (q : ℕ) (hq : 0 < q) (h : ℂ) (d : ℕ) :
    (vermaGramMatrix (centralCharge q : ℂ) h d).det =
      (∏ w : VermaPartitions d, vermaDiagonalContraction w.val) *
        (kacWeightProduct (2 / (q : ℂ)) d).eval h := by
  rw [charge q hq]
  exact VOA.Classification.COne.kac_determinant_eval _
    (div_ne_zero (by norm_num) (by exact_mod_cast hq.ne')) h d

end Atlas28.Determinant
end

#check @Atlas28.Determinant.charge
#check @Atlas28.Determinant.gram
#check @VOA.InverseDS.VirasoroVerma.vermaLevel_finrank
#check @VOA.VirasoroScreening.screening_nonreal_kac_singular
#print axioms VOA.InverseDS.VirasoroVerma.highestVector_ne_zero
#print axioms VOA.InverseDS.VirasoroVerma.vermaLevel_finrank
#print axioms VOA.VirasoroScreening.integer_screening_nonzero_singular
#print axioms VOA.VirasoroScreening.screening_nonreal_kac_singular
#print axioms VOA.InverseDS.VirasoroVerma.verma_kac_all_of_nonreal_singular
#print axioms VOA.Classification.COne.kac_determinant_eval
#print axioms Atlas28.Determinant.charge
#print axioms Atlas28.Determinant.gram
