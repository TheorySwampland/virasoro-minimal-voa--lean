import Atlas28.Actual

namespace ResearchAtlas.Atlas0028VirasoroGradedUnitarity

/-- Atlas 28. Each length step is nondegenerate on the simple quotient. Each
successive orthogonal layer of the plane pairing has the prescribed sign. -/
theorem graded_unitary (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  exact Atlas28.Link.from_rank Atlas28.rank_input Atlas28.transfer_input q hq hodd h p

end ResearchAtlas.Atlas0028VirasoroGradedUnitarity
