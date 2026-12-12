import Atlas28.Factor
import VOA.Examples.TwoSeriesAffine

/-!
# Identifying both ends of the two-series transfer

We compare the actual form, flag and compact conjugation, as well as the
target real structure. The auxiliary factor has a different level and
uses the ordinary flag. Its graded unitarity is proved upstream without
any hypothesis on the first factor.
-/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.Coset

open VOA VOA.TwoSeries VOA.VirGradedUnitarity

variable (L : CosetLevels)

theorem form_eq : SimpleAffine.form L.kA L.aNoncritical = affineForm L := rfl

theorem flag_eq : SimpleAffine.flag L.kA L.aNoncritical = affineFlag L := rfl

theorem real_eq :
    SimpleAffine.compact L.kA L.aNoncritical L.aReal = affineRealStructure L := rfl

theorem target_eq : Link.target L = targetRealStructure L := rfl

theorem source_iff :
    Link.Source L ↔ GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) := by
  unfold Link.Source
  rw [form_eq, flag_eq, real_eq]

theorem transfer_iff (t : ℕ) :
    Link.Transfer t ↔
      let A := twoSeriesLevels (t+1)
      GradedUnitary (affineForm A) (affineRealStructure A) (affineFlag A) →
        VirGradedUnitary A.c (targetRealStructure A) := by
  dsimp only [Link.Transfer]
  rw [source_iff, target_eq]

theorem from_rank (t : ℕ) (hr : Link.Rank t) :
    let A := twoSeriesLevels (t+1)
    GradedUnitary (affineForm A) (affineRealStructure A) (affineFlag A) ∧
      GradedUnitary (auxiliaryForm A) (auxiliaryRealStructure A) (auxiliaryFlag A) :=
  ⟨(source_iff _).mp (Link.source_of_rank t hr), auxiliaryGradedUnitary _⟩

end Atlas28.Coset
end

#check @Atlas28.Coset.real_eq
#check @Atlas28.Coset.source_iff
#check @Atlas28.Coset.transfer_iff
#check @Atlas28.Coset.from_rank
#check @VOA.TwoSeries.auxiliaryGradedUnitary
#check @VOA.AffineSl2BelowCritical.universal_gradedUnitary_belowCritical_unconditional
#print axioms VOA.Wak.Screening.exists_nonzero_screening_highest
#print axioms VOA.Wak.Charged.vacuum_determinant_order
#print axioms VOA.BelowCriticalNoWall.CurrentSystem.layerNondegenerate_of_lower
#print axioms VOA.AffineSl2BelowCritical.universal_gradedUnitary_belowCritical_unconditional
#print axioms VOA.TwoSeries.auxiliaryGradedUnitary
#print axioms Atlas28.Coset.form_eq
#print axioms Atlas28.Coset.flag_eq
#print axioms Atlas28.Coset.real_eq
#print axioms Atlas28.Coset.target_eq
#print axioms Atlas28.Coset.source_iff
#print axioms Atlas28.Coset.transfer_iff
#print axioms Atlas28.Coset.from_rank
