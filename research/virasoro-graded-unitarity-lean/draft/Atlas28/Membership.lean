/-
Adapted from VOA/Examples/TwoSeriesHighEndpoint.lean (rank_vMem_le and
modelSocleMembership_of_jetPoincare) for the all-slot Poincaré theorem.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
-/
import Atlas28.Poincare
import VOA.Examples.TwoSeriesHighReduce
import VOA.Examples.TwoSeriesBoxFusion

/-!
# Model membership from the all-slot jet calculation

The only split is at N = r, where the degree r - N stops being positive.
All positive polynomial degrees use the same Poincaré argument.
-/

noncomputable section
namespace Atlas28.Jet
open VOA.TwoSeries.StrictModel

theorem membership_in_box {n r N : ℕ} (hn : 1 ≤ n) (hN : N < r) (d : ℤ) :
    vMem (Rn n) (tn n) r d (2 * N) ≤ boxW (tn n) N (r - N) (d - r) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ r = N + k := ⟨r - N, by omega, by omega⟩
  rw [show N + k - N = k by omega]
  exact HighReduce.vMem_le_box_of_jetPoincare hn hk d fun E _ => poincare hn N k E

theorem membership {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : ModelSocleMembership n r :=
  modelSocleMembership_of_below hn fun d N hN =>
    (Submodule.rank_mono (membership_in_box hn hN d)).trans (boxCount_all n hn r d N hN)

theorem model_spectrum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : ModelSocleSpectrum n r :=
  modelSocleSpectrum_of_membership (membership hn r)

end Atlas28.Jet

#check @Atlas28.Jet.membership_in_box
#check @Atlas28.Jet.membership
#check @Atlas28.Jet.model_spectrum
#print axioms VOA.TwoSeries.StrictModel.HighReduce.vMem_le_box_of_jetPoincare
#print axioms VOA.TwoSeries.StrictModel.boxCount_all
#print axioms Atlas28.Jet.membership_in_box
#print axioms Atlas28.Jet.membership
#print axioms Atlas28.Jet.model_spectrum
