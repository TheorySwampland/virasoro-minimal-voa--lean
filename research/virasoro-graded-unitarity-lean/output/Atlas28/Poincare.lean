import Atlas28.Arrangement
import VOA.Examples.TwoSeriesJetPoincareArr

/-!
# Jet Poincaré in every slot

The full arrangement input gives the jet statement for all cutoffs,
degrees and weights, including zero. Both the ideal and the target box
refer to the actual quotient of the polynomial ring by the jets of Tⁿ.
-/

noncomputable section
namespace Atlas28.Jet

open VOA.TwoSeries VOA.TwoSeries.StrictModel MvPolynomial

theorem poincare {n : ℕ} (hn : 1 ≤ n) (N k E : ℕ) : HighJet.JetPoincare n N k E :=
  JetPoincareArr.jetPoincare_of_arrangement hn (all hn) N k E

theorem in_box {n N k E : ℕ} (hn : 1 ≤ n)
    {F : TPoly} (hw : F ∈ tMonW TPoly X k (E : ℤ))
    (hd : ∀ M, N ≤ M → pderiv M F ∈ jetIdealT n) :
    Ideal.Quotient.mk (jetIdealT n) F ∈ boxW (tn n) N k (E : ℤ) :=
  poincare hn N k E F hw hd

end Atlas28.Jet

#print VOA.TwoSeries.StrictModel.jetIdealT
#print VOA.TwoSeries.StrictModel.tMonW
#print VOA.TwoSeries.StrictModel.boxW
#print VOA.TwoSeries.StrictModel.HighJet.JetPoincare
#check @Atlas28.Jet.poincare
#check @Atlas28.Jet.in_box
#print axioms VOA.TwoSeries.JetPoincareDual.pol_expand
#print axioms VOA.TwoSeries.JetPoincareArr.dot_pol_jet_n
#print axioms VOA.TwoSeries.JetPoincareArr.jetPoincare_of_arrangement
#print axioms Atlas28.Jet.poincare
#print axioms Atlas28.Jet.in_box
