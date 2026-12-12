import Atlas28.Coset
import VOA.Examples.TwoSeriesSocleDual

/-!
# Both uses of one and the same socle spectrum

Only the positive-step rank inequality is needed on the source side.
The implication from the source to the target uses the entire spectrum,
including transversality, through the upstream invariant calculation.
-/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
noncomputable section
namespace Atlas28.Transport
open VOA VOA.TwoSeries VOA.SocleDual VOA.VirGradedUnitarity
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

theorem modes (L : CosetLevels) :
    SimpleAffine.current L.kA L.aNoncritical = aMode L :=
  Factor.modes_eq L

theorem grade (L : CosetLevels) (p : ℕ) (d : ℤ) :
    SimpleAffine.atWeight L.kA L.aNoncritical p d = grDeg L (p+1) d := rfl

theorem action (L : CosetLevels) (p : ℕ) :
    SimpleAffine.action L.kA L.aNoncritical (aMode L) (aMode_aFil L) p = grRho L (p+1) :=
  rfl

theorem singular (L : CosetLevels) (p : ℕ) (d : ℤ) (c : ℂ) :
    Socle.singular (SimpleAffine.action L.kA L.aNoncritical (aMode L) (aMode_aFil L) p)
      (SimpleAffine.atWeight L.kA L.aNoncritical p) d c =
    sing (grRho L (p+1)) (grDeg L (p+1)) d c := rfl

theorem bound (t : ℕ) (S : TwoSeriesSocleSpectrum (t+1)) :
    let L := twoSeriesLevels (t+1)
    SimpleAffine.RankBound L.kA L.aNoncritical (aMode L) (aMode_aFil L) (t+1) := by
  intro L p d c
  exact S.rank_le (p+1) d c

theorem rank (t : ℕ) (S : TwoSeriesSocleSpectrum (t+1)) : Link.Rank t :=
  Factor.rank t (bound t S)

theorem transfer (t : ℕ) (S : TwoSeriesSocleSpectrum (t+1)) : Link.Transfer t :=
  (Coset.transfer_iff t).mpr fun hA =>
    twoSeries_gradedUnitary_of_socleSpectrum (t+1) hA S

theorem target (t : ℕ) (S : TwoSeriesSocleSpectrum (t+1)) :
    let L := twoSeriesLevels (t+1)
    VirGradedUnitary L.c (targetRealStructure L) :=
  (transfer t S) (Link.source_of_rank t (rank t S))

theorem original (S : ∀ t, TwoSeriesSocleSpectrum (t+1))
    (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) :=
  Link.from_rank (fun t => rank t (S t)) (fun t => transfer t (S t)) q hq hodd h p

end Atlas28.Transport
end

#check @Atlas28.Transport.singular
#check @Atlas28.Transport.target
#check @Atlas28.Transport.original
#check @VOA.TwoSeries.TwoSeriesSocleSpectrum.rank_le
#check @VOA.TwoSeries.TwoSeriesSocleSpectrum.transverse
#check @VOA.TwoSeries.twoSeries_gradedUnitary_of_socleSpectrum
#check @VOA.LevelOneUnitary.bUnitary
#print axioms VOA.LevelOneUnitary.bUnitary
#print axioms VOA.TwoSeries.auxiliaryGradedUnitary
#print axioms VOA.TwoSeries.creation_shift
#print axioms VOA.TwoSeries.harmonicVacuumNormalized_proved
#print axioms VOA.TwoSeries.harmonicCreationAdjoint_proved
#print axioms VOA.TwoSeries.harmonicWordsReal_proved
#print axioms VOA.TwoSeries.twoSeries_gradedUnitary_of_affine_hodgeFree
#print axioms VOA.TwoSeries.endpoint_oddZero
#print axioms VOA.TwoSeries.koszulResidual_endpoint
#print axioms VOA.TwoSeries.rank_leadCohom_le_affineInvariants
#print axioms VOA.TwoSeries.twoSeries_gradedUnitary_of_affine_invariants
#print axioms VOA.TwoSeries.twoSeries_gradedUnitary_of_affine_invariants_gordon_final
#print axioms VOA.TwoSeries.twoSeries_affineInvariants_rank_le_socleWordCount
#print axioms VOA.TwoSeries.TwoSeriesSocleSpectrum.exists_duals
#print axioms VOA.TwoSeries.twoSeries_gradedUnitary_of_socleSpectrum
#print axioms Atlas28.Transport.modes
#print axioms Atlas28.Transport.grade
#print axioms Atlas28.Transport.action
#print axioms Atlas28.Transport.singular
#print axioms Atlas28.Transport.bound
#print axioms Atlas28.Transport.rank
#print axioms Atlas28.Transport.transfer
#print axioms Atlas28.Transport.target
#print axioms Atlas28.Transport.original
