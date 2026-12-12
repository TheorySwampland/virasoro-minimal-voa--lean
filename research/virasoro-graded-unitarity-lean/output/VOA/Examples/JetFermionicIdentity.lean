/-
Copyright (c) 2026 Fedor Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor Popov
-/
-- Atlas 28 uses the Gaussian sum identity for arbitrary n.
import VOA.Commutative.QBinomialFiniteSum
import VOA.Examples.JetFermionicMoment
import VOA.Examples.JetProductCount

namespace VOA.JetFermionic

open VOA.QSeries VOA.LocallyFinitePowerSeriesSum VOA.JetProduct
open scoped BigOperators

noncomputable section

theorem sum_gaussian_eq_pairSum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), gaussian (PowerSeries.X : PowerSeries ℚ) n k =
      qFactorial PowerSeries.X n * pairSum n := by
  rw [pairSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [gaussian_eq_qFactorial_ratio n k hkn]
  dsimp only
  ring

end
end VOA.JetFermionic
