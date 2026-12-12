import Atlas28.Virasoro
import VOA.Examples.TwoSeriesGenIncl

namespace Atlas28

open VOA VOA.TwoSeries VOA.VirGradedUnitarity VOA.GradedUnitaryCohomology
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

/-- The remaining affine theorem has exactly the premise of the final
Popov–Rastelli transfer, with positive boundary index t+1. -/
def AffineInput (t : ℕ) : Prop :=
  let L := twoSeriesLevels (t+1)
  GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L)

theorem from_affine (ha : ∀ t : ℕ, AffineInput t)
    (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  obtain ⟨n, rfl⟩ := hodd
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = t+1+1 := ⟨n-2, by omega⟩
  subst n
  have hc : (centralCharge (2*(t+1+1)+1) : ℂ) = (twoSeriesLevels (t+1)).c :=
    (Virasoro.central_eq _).trans (twoSeriesLevels_c _).symm
  exact Virasoro.of_graded_unitary hc _
    (JetPoincareTwo.twoSeries_gradedUnitary_of_affine_final t (ha t)) h p

end Atlas28
