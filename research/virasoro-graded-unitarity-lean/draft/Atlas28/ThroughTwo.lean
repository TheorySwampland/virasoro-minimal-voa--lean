import Atlas28.Virasoro
import VOA.Examples.VirasoroLengthTwoLayerPositive

namespace Atlas28.Virasoro

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA.VirGradedUnitarity

/-- The unconditional length-two endpoint on the actual Atlas tests. -/
theorem through_two (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) (hp : p ≤ 2) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  obtain ⟨n, rfl⟩ := hodd
  have hn : 2 ≤ n := by omega
  exact (real_vacuum (central_eq n) (boundaryVirasoroRealStructure n)).of_radial h p
    (sign _ fun k i hi => (boundary_gradedUnitaryThroughTwo n hn k).2 i (hi.trans hp))

end Atlas28.Virasoro

#print axioms Atlas28.Virasoro.through_two
