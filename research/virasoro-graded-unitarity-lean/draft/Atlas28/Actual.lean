import Atlas28.Coset
import Atlas28.Spectrum
import VOA.Examples.TwoSeriesHodgeBG

/-!
# The two-series boundary data and the simple quotient

The level-independent calculation took place on the maximal graded
ideal quotient itself. The two-series entry supplies the rank bound and coset
transfer. The compact involutions are compared on the very same quotient.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28
open VOA VOA.TwoSeries VOA.VirGradedUnitarity
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

/-- The current modes are literally the descended modes on the same quotient. -/
theorem actual_modes (L : CosetLevels) :
    SimpleAffine.current L.kA L.aNoncritical = aMode L := by
  exact Transport.modes L

theorem rank_input (t : ℕ) : Link.Rank t :=
  Transport.rank t (actual_spectrum t)

theorem to_upstream (L : CosetLevels) (hs : Link.Source L) :
    GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) :=
  (Coset.source_iff L).mp hs

theorem affine_input (t : ℕ) :
    let L := twoSeriesLevels (t+1)
    GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) :=
  (Coset.from_rank t (rank_input t)).1

theorem transfer_input (t : ℕ) : Link.Transfer t :=
  Transport.transfer t (actual_spectrum t)

theorem virasoro_input (t : ℕ) :
    let L := twoSeriesLevels (t+1)
    VirGradedUnitary L.c (targetRealStructure L) :=
  Transport.target t (actual_spectrum t)

/-- Both conclusions on the actual quotient by the full homogeneous
radial kernel. At length zero the earlier step is the zero subspace. -/
theorem on_quotient (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let G : Descent.Simple q h → Descent.Simple q h → ℂ := Descent.form (planeEntry q h)
    (∀ x ∈ Descent.step q h p, (∀ y ∈ Descent.step q h p, G x y = 0) → x = 0) ∧
    (∀ x ∈ Descent.step q h p, x ≠ 0 → (∀ y ∈ Descent.earlier q h p, G x y = 0) →
      0 < (-1 : ℝ)^p * (G x x).re) :=
  (Descent.quotient_iff q h p).mp (Transport.original actual_spectrum q hq hodd h p)

end Atlas28

#check @Atlas28.actual_modes
#check @Atlas28.affine_input
#check @Atlas28.virasoro_input
#check @Atlas28.on_quotient
#print axioms VOA.TwoSeries.aMode_rho
#print axioms Atlas28.actual_modes
#print axioms Atlas28.rank_input
#print axioms Atlas28.to_upstream
#print axioms Atlas28.affine_input
#print axioms Atlas28.transfer_input
#print axioms Atlas28.virasoro_input
#print axioms Atlas28.on_quotient
