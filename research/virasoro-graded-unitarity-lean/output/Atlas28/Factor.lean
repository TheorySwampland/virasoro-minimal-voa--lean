import Atlas28.Link
import VOA.Examples.TwoSeriesFactors

/-!
# The simple affine factor of the actual coset

The translated action on the first factor uses the quotient of the same
current states, even at the first index. Read the modes directly from the
super vertex algebra used by the BRST differential. This identifies all
integer modes before passing to nonnegative modes on symbols.
-/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.Factor

open VOA VOA.TwoSeries Atlas28.SimpleAffine

variable (L : CosetLevels)

def modes (a : Fin 3) (n : ℤ) : Module.End ℂ (ASpace L) :=
  mode ((ASVA L).Y ((aAction L).current a)) n

theorem state_eq (a : Fin 3) :
    (aAction L).current a = SimpleAffine.state L.kA L.aNoncritical a := rfl

theorem modes_eq : current L.kA L.aNoncritical = modes L := rfl

theorem preserves : Preserves L.kA L.aNoncritical (modes L) := by
  rw [← modes_eq]
  exact current_preserves _ _

theorem conjugate (a : Fin 3) (n : ℤ) (x : ASpace L) :
    (compact L.kA L.aNoncritical L.aReal).rho (modes L a n x) =
      -modes L (Lowest.adjointColour a) n
        ((compact L.kA L.aNoncritical L.aReal).rho x) := by
  rw [← modes_eq]
  exact compact_current _ _ _ a n x

theorem source (R : RealStructure (AVOA L))
    (hc : ∀ a n x, R.rho (modes L a n x) = -modes L (Lowest.adjointColour a) n (R.rho x))
    (hs : Link.Source L) :
    GradedUnitary (form L.kA L.aNoncritical) R (flag L.kA L.aNoncritical) :=
  Link.source_on L R (modes L) (modes_eq L) hc hs

theorem rank (t : ℕ)
    (h : let A := twoSeriesLevels (t+1)
         RankBound A.kA A.aNoncritical (modes A) (preserves A) (t+1)) :
    Link.Rank t :=
  Link.rank_of_modes t _ (preserves _) (modes_eq _) h

end Atlas28.Factor
end

#check @Atlas28.Factor.modes_eq
#check @Atlas28.Factor.conjugate
#check @Atlas28.Factor.source
#check @Atlas28.Factor.rank
#print axioms VOA.TwoSeries.brstComplex_Q
#print axioms VOA.TwoSeries.brstComplex_cohomology_vacuum_ne_zero
#print axioms Atlas28.Factor.state_eq
#print axioms Atlas28.Factor.modes_eq
#print axioms Atlas28.Factor.preserves
#print axioms Atlas28.Factor.conjugate
#print axioms Atlas28.Factor.source
#print axioms Atlas28.Factor.rank
