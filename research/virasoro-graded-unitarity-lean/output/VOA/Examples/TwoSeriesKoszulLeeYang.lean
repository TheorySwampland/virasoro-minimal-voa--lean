/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains the finite-subspace rank lemma only.
import VOA.Examples.TwoSeriesKoszulInvariants


namespace VOA.TwoSeries

open scoped TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

noncomputable section

/-- A space all of whose finite-dimensional subspaces have dimension `≤ g` has rank `≤ g`. -/
theorem rank_le_of_finiteDimensional_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    {g : ℕ} (h : ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → Module.finrank ℂ W ≤ g) :
    Module.rank ℂ V ≤ g := by
  apply rank_le
  intro s hs
  rw [← finrank_span_finset_eq_card hs]
  exact h _ inferInstance

end
end VOA.TwoSeries
