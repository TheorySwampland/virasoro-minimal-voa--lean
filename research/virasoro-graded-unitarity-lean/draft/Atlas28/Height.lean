/-
The definitions clusterAtLeast, inversions and socleDegree below are taken from
VOA/Examples/TwoSeriesInvariantsSocle.lean, LeanVOA
faedf8eb9e3fe275d3ac09e645aac694e496e965, in a separate namespace.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in output/VOA/LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# The degree of a positive-current singular vector

A descending pair crosses the threshold given by the value of its first
letter. Retaining the pair together with this threshold gives an injection
into a disjoint union of rectangles. This proves the sharp upper bound of
the filtered-sign argument, including the empty alphabet of thresholds
for m = 1. No hypothesis about unitarity enters this calculation.
-/

@[expose] public section
namespace Atlas28.Socle

open Finset

def clusterAtLeast {n N₁ : ℕ} (x : Fin N₁ → Fin n) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j => t ≤ (x j : ℕ)).card

def inversions {n N₁ : ℕ} (x : Fin N₁ → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin N₁ × Fin N₁ => p.1 < p.2 ∧ x p.2 < x p.1).card

def socleDegree {n N₁ : ℕ} (x : Fin N₁ → Fin n) : ℕ :=
  N₁ + ∑ t ∈ Finset.Ico 1 n, (clusterAtLeast x t ^ 2 + clusterAtLeast x t) + inversions x

variable {m j : ℕ} (x : Fin j → Fin m)

theorem cluster_le (t : ℕ) : clusterAtLeast x t ≤ j := by
  unfold clusterAtLeast
  exact (Finset.card_filter_le _ _).trans (by simp)

private def rectangle (t : ℕ) : Finset (Fin j × Fin j) :=
  (univ.filter fun i => t ≤ (x i : ℕ)) ×ˢ (univ.filter fun i => ¬ t ≤ (x i : ℕ))

private theorem card_rectangle (t : ℕ) :
    (rectangle x t).card = clusterAtLeast x t * (j - clusterAtLeast x t) := by
  have hc := Finset.card_filter_add_card_filter_not (univ : Finset (Fin j))
    (fun i => t ≤ (x i : ℕ))
  rw [card_univ, Fintype.card_fin] at hc
  unfold clusterAtLeast
  rw [rectangle, card_product]
  exact congrArg (fun k => (univ.filter fun i => t ≤ (x i : ℕ)).card * k) (by omega)

theorem inversions_le :
    inversions x ≤ ∑ t ∈ Ico 1 m, clusterAtLeast x t * (j - clusterAtLeast x t) := by
  have hc : ((Ico 1 m).sigma (rectangle x)).card =
      ∑ t ∈ Ico 1 m, clusterAtLeast x t * (j - clusterAtLeast x t) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ => card_rectangle x t
  rw [← hc, inversions]
  apply Finset.card_le_card_of_injOn (fun p : Fin j × Fin j =>
    (⟨(x p.1 : ℕ), p⟩ : Σ _ : ℕ, Fin j × Fin j))
  · intro p hp
    have hlt : (x p.2 : ℕ) < (x p.1 : ℕ) := (Finset.mem_filter.mp hp).2.2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, (x p.1).isLt⟩, ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_univ _, le_rfl⟩,
       Finset.mem_filter.mpr ⟨mem_univ _, not_le.mpr hlt⟩⟩
  · intro p _ q _ he
    exact congrArg (fun z : Σ _ : ℕ, Fin j × Fin j => z.2) he

/-- The quadratic term in the degree cancels the negative quadratic
term from the rectangle estimate at each threshold. -/
theorem degree_le : socleDegree x ≤ j + (m - 1) * (j * (j + 1)) := by
  rw [socleDegree, add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_left (inversions_le x) _).trans ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _t ∈ Ico 1 m, j * (j + 1) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hc := cluster_le x t
      let c := clusterAtLeast x t
      change c ^ 2 + c + c * (j - c) ≤ j * (j + 1)
      calc
        _ = c * (c + (j-c) + 1) := by ring
        _ = c * (j+1) := by rw [Nat.add_sub_of_le hc]
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [sum_const, Nat.card_Ico, smul_eq_mul]

theorem spin_gap (hm : 1 ≤ m) (hx : 0 < socleDegree x) :
    2 * socleDegree x < (2 * m + 1) * (j * (j + 1)) := by
  have hb := degree_le x
  have hj : 0 < j := by
    by_contra hj
    replace hj := Nat.le_of_not_gt hj
    have hz := Nat.eq_zero_of_le_zero hj
    simp [hz] at hb
    omega
  have hh : socleDegree x ≤ m * (j * (j+1)) := by
    apply hb.trans
    calc
      j + (m - 1) * (j * (j + 1)) ≤ j * (j + 1) + (m - 1) * (j * (j + 1)) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right j (Nat.succ_pos _)) _
      _ = (1 + (m-1)) * (j * (j+1)) := by rw [add_mul, one_mul]
      _ = _ := by rw [Nat.add_sub_of_le hm]
  rw [add_mul, one_mul, mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
    (Nat.lt_add_of_pos_right (Nat.mul_pos hj (Nat.succ_pos _)))

/-- Use only the rank bound component of the socle theorem. The labels
below have exactly its degree and complex charge constraints. -/
theorem gap_of_label_count {ι : Type*} {h : ℕ} (hh : 0 < h) (hm : 1 ≤ m)
    (c : ℂ) (len : ι → ℕ) (letter : ∀ i, Fin (len i) → Fin m)
    (hc : 0 < Nat.card {i : ι // (socleDegree (letter i) : ℤ) = h ∧
      c = -(2 * (len i : ℂ))}) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1)) := by
  obtain ⟨⟨i, hi, hj⟩⟩ := (Nat.card_pos_iff.mp hc).1
  have he : socleDegree (letter i) = h := by exact_mod_cast hi
  refine ⟨len i, hj, ?_⟩
  rw [← he]
  exact_mod_cast spin_gap (letter i) hm (he.symm ▸ hh)

end Atlas28.Socle
