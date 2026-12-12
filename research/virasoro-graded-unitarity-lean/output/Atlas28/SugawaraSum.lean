/-
The inverse form and the normal ordering are adapted from
VOA/Examples/AffineSl2VOA.lean and AffineSl2L0Cov.lean. The two finite
index sets are adapted from AffineSl2BelowCriticalCompact.lean, in
LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
The calculation here is vector valued, at an arbitrary higher cutoff,
and descends along an intertwiner before any choice of form or layers.
-/
module

public import Atlas28.Projected
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two halves of the Sugawara zero mode

For an input vector of weight `t`, the cutoff can be any `h ≥ t`. The
indices `p = n` and `p = -n-1` of the normal ordering correspond to
current numbers `n+1` and `n`. Consequently the horizontal term occurs
once and each strictly positive mode occurs twice.
-/

@[expose] public section
noncomputable section

namespace Atlas28.SugawaraSum

open Finset

/-- Pair the two integer half-lines with a common sequence of current terms. -/
theorem pair_halves {V : Type*} [AddCommMonoid V] (f : ℤ → V) (P : ℕ → V) (h : ℕ)
    (hpos : ∀ n : ℕ, f n = P (n + 1)) (hneg : ∀ n : ℕ, f (-(n : ℤ) - 1) = P n)
    (hcut : ∀ n : ℕ, h < n → P n = 0) :
    (∑ᶠ p : ℤ, f p) = (∑ n ∈ Icc 1 h, P n) + (∑ n ∈ Icc 1 h, P n) + P 0 := by
  let S₁ : Finset ℤ := (range h).map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩
  have hinj : Function.Injective (fun n : ℕ => -(n : ℤ) - 1) := by
    intro a b hab
    change -(a : ℤ) - 1 = -(b : ℤ) - 1 at hab
    omega
  let S₂ : Finset ℤ := (range (h + 1)).map ⟨fun n : ℕ => -(n : ℤ) - 1, hinj⟩
  have hd : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro p h₁ h₂
    simp only [S₁, S₂, mem_map, Function.Embedding.coeFn_mk] at h₁ h₂
    obtain ⟨a, _, ha⟩ := h₁
    obtain ⟨b, _, hb⟩ := h₂
    omega
  have hs : Function.support f ⊆ ↑(S₁ ∪ S₂) := by
    intro p hp
    apply Finset.mem_coe.mpr
    rw [mem_union]
    by_cases h₀ : 0 ≤ p
    · let n := p.toNat
      have he : (n : ℤ) = p := by dsimp [n]; omega
      have hn : n < h := by
        by_contra hbad
        apply hp
        rw [← he, hpos, hcut (n + 1) (by omega)]
      exact Or.inl (mem_map.mpr ⟨n, mem_range.mpr hn, he⟩)
    · let n := (-p - 1).toNat
      have he : -(n : ℤ) - 1 = p := by dsimp [n]; omega
      have hn : n < h + 1 := by
        by_contra hbad
        apply hp
        rw [← he, hneg, hcut n (by omega)]
      exact Or.inr (mem_map.mpr ⟨n, mem_range.mpr hn, he⟩)
  rw [finsum_eq_sum_of_support_subset f hs, sum_union hd]
  simp only [S₁, S₂, sum_map, Function.Embedding.coeFn_mk, hpos, hneg]
  have hr : (∑ n ∈ Icc 1 h, P n) = ∑ i ∈ range h, P (i + 1) := by
    rw [show Icc 1 h = Ico 1 (h + 1) by rfl, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => congrArg P (Nat.add_comm 1 i)
  rw [sum_range_succ' P, hr, add_assoc]

/-- Inverse normalized Killing form in the order `e, f, H`. -/
def inverseForm : Fin 3 → Fin 3 → ℂ
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 2 => 1 / 2
  | _, _ => 0

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (M : Fin 3 → ℤ → Module.End ℂ V)

/-- Single normal-ordered summand in LeanVOA's coefficient convention. -/
def normal (x : V) (p : ℤ) : V :=
  ∑ a : Fin 3, ∑ b : Fin 3, inverseForm a b •
    (if 0 ≤ p then M a (-p - 1) (M b (p + 1) x)
      else M b (p + 1) (M a (-p - 1) x))

/-- The horizontal Casimir for `n=0`, or a positive current contraction. -/
def pair (x : V) (n : ℕ) : V :=
  M 1 (-(n : ℤ)) (M 0 n x) + M 0 (-(n : ℤ)) (M 1 n x) +
    (1 / 2 : ℂ) • M 2 (-(n : ℤ)) (M 2 n x)

theorem normal_nonneg (x : V) (n : ℕ) : normal M x n = pair M x (n + 1) := by
  simp only [normal, pair, Fin.sum_univ_three, ite_eq_left (show (0 : ℤ) ≤ n by omega),
    Nat.cast_add, Nat.cast_one, show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega]
  norm_num [inverseForm] <;> abel

theorem normal_neg (x : V) (n : ℕ) : normal M x (-(n : ℤ) - 1) = pair M x n := by
  simp only [normal, pair, Fin.sum_univ_three,
    ite_eq_right (show ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 by omega),
    show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega,
    show -(-(n : ℤ) - 1) - 1 = (n : ℤ) by omega]
  norm_num [inverseForm]

/-- A vector identity, with no pairing and no definiteness hypothesis. -/
theorem positive_sum {k : ℂ} (hk : k + 2 ≠ 0) {t h : ℕ} (ht : t ≤ h) (x : V)
    (hcut : ∀ a (n : ℕ), t < n → M a n x = 0)
    (hzero : (t : ℂ) • x = (2 * (k + 2))⁻¹ • ∑ᶠ p : ℤ, normal M x p) :
    (∑ n ∈ Icc 1 h, pair M x n) = ((k + 2) * t) • x + (-1 / 2 : ℂ) • pair M x 0 := by
  have hz : ∀ n : ℕ, h < n → pair M x n = 0 := by
    intro n hn
    have htn : ∀ a, M a n x = 0 := fun a => hcut a n (lt_of_le_of_lt ht hn)
    simp only [pair, htn, map_zero, smul_zero, add_zero]
  have hs := pair_halves (normal M x) (pair M x) h (normal_nonneg M x) (normal_neg M x) hz
  let y := ∑ n ∈ Icc 1 h, pair M x n
  have he : (2 * (k + 2) * (t : ℂ)) • x = y + y + pair M x 0 := by
    rw [mul_smul, hzero, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul]
    exact hs
  have split (z : V) : (1 / 2 : ℂ) • (y + y + z) + (-1 / 2 : ℂ) • z = y := by
    rw [smul_add, smul_add, add_assoc ((1 / 2 : ℂ) • y + (1 / 2 : ℂ) • y),
      ← add_smul, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      show (1 / 2 : ℂ) + -1 / 2 = 0 by norm_num, one_smul, zero_smul, add_zero]
  calc
    y = (1 / 2 : ℂ) • (y + y + pair M x 0) + (-1 / 2 : ℂ) • pair M x 0 :=
      (split _).symm
    _ = _ := by
      rw [← he, smul_smul,
        show (1 / 2 : ℂ) * (2 * (k + 2) * t) = (k + 2) * t by ring]

/-- Pass to any intertwining image. The input to the zero-mode identity is
the lift `x`, so even the choice of a splitting of the quotient is unnecessary. -/
theorem quotient_sum (N : Fin 3 → ℤ → Module.End ℂ W) (π : V →ₗ[ℂ] W)
    (intertwine : ∀ a n x, N a n (π x) = π (M a n x)) {k : ℂ} (hk : k + 2 ≠ 0)
    {t h : ℕ} (ht : t ≤ h) (x : V)
    (hcut : ∀ a (n : ℕ), t < n → M a n x = 0)
    (hzero : (t : ℂ) • x = (2 * (k + 2))⁻¹ • ∑ᶠ p : ℤ, normal M x p) :
    (∑ n ∈ Icc 1 h, pair N (π x) n) =
      ((k + 2) * t) • π x + (-1 / 2 : ℂ) • pair N (π x) 0 := by
  have hpair : ∀ n, π (pair M x n) = pair N (π x) n := by
    intro n
    simp only [pair, map_add, map_smul, intertwine]
  simpa only [map_sum, map_add, map_smul, hpair] using
    congrArg π (positive_sum M hk ht x hcut hzero)

theorem contraction_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Fin 3 → ℤ → Module.End ℂ V) (h : ℕ) (x : V) :
    Lowest.contraction M h x = ∑ n ∈ Finset.Icc 1 h, pair M x n := by
  rw [Lowest.contraction, Square.X_apply, Square.modes, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Square.negMode_apply, Square.posMode, Fin.sum_univ_three]
  norm_num [Lowest.sugawaraWeight, Lowest.adjointColour, pair]

theorem casimir_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Fin 3 → ℤ → Module.End ℂ V) (x : V) :
    Lowest.casimir M x = pair M x 0 := by
  rw [Lowest.casimir_expand]
  simp only [pair, Nat.cast_zero, neg_zero]

/-- The positive-mode Sugawara formula in the normalization of the
current induction, including the horizontal term with coefficient -1/2. -/
theorem quotient_contraction (N : Fin 3 → ℤ → Module.End ℂ W) (π : V →ₗ[ℂ] W)
    (intertwine : ∀ a n x, N a n (π x) = π (M a n x)) {k : ℂ} (hk : k + 2 ≠ 0)
    {t h : ℕ} (ht : t ≤ h) (x : V)
    (hcut : ∀ a (n : ℕ), t < n → M a n x = 0)
    (hzero : (t : ℂ) • x = (2 * (k + 2))⁻¹ • ∑ᶠ p : ℤ, normal M x p) :
    Lowest.contraction N h (π x) =
      ((k + 2) * t) • π x + (-1 / 2 : ℂ) • Lowest.casimir N (π x) := by
  rw [contraction_pair, casimir_pair]
  exact quotient_sum M N π intertwine hk ht x hcut hzero

end Atlas28.SugawaraSum
end

#check @Atlas28.SugawaraSum.quotient_contraction
#print axioms Atlas28.SugawaraSum.pair_halves
#print axioms Atlas28.SugawaraSum.positive_sum
#print axioms Atlas28.SugawaraSum.quotient_sum
#print axioms Atlas28.SugawaraSum.quotient_contraction
