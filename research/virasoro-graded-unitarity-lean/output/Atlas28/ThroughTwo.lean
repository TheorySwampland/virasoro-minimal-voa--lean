import Atlas28.Virasoro
import VOA.Examples.VirasoroLengthTwoLayerPositive

set_option maxSynthPendingDepth 3
namespace Atlas28.Virasoro

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA.VirGradedUnitarity

theorem central_eq (n : ℕ) : (centralCharge (2*n+1) : ℂ) = boundaryCharge n :=
  Boundary.charge n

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

/-- All presently unconditional steps, including the repeated layers. -/
theorem two_or_stabilized (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q)
    (h p : ℕ) (hr : p ≤ 2 ∨ h / 2 < p) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  rcases hr with hp|hp
  · exact through_two q hq hodd h p hp
  · exact graded_unitary_stabilized q h p hp

theorem through_weight_five (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q)
    (h p : ℕ) (hh : h ≤ 5) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  exact two_or_stabilized q hq hodd h p (by omega)

theorem two_on_quotient (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q)
    (h p : ℕ) (hp : p ≤ 2) :
    let G : Descent.Simple q h → Descent.Simple q h → ℂ := Descent.form (planeEntry q h)
    (∀ x ∈ Descent.step q h p, (∀ y ∈ Descent.step q h p, G x y = 0) → x = 0) ∧
    (∀ x ∈ Descent.step q h p, x ≠ 0 → (∀ y ∈ Descent.earlier q h p, G x y = 0) →
      0 < (-1 : ℝ)^p * (G x x).re) :=
  (Descent.quotient_iff q h p).mp (through_two q hq hodd h p hp)

end Atlas28.Virasoro

#check @Atlas28.Virasoro.through_two
#check @Atlas28.Virasoro.two_or_stabilized
#check @Atlas28.Virasoro.through_weight_five
#check @Atlas28.Virasoro.two_on_quotient
#print axioms VOA.VirGradedUnitarity.boundary_gradedUnitaryThroughTwo
#print axioms Atlas28.Virasoro.through_two
#print axioms Atlas28.Virasoro.two_or_stabilized
#print axioms Atlas28.Virasoro.through_weight_five
#print axioms Atlas28.Virasoro.two_on_quotient
