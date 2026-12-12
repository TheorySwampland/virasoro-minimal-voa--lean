/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains just the general exponent and box lemmas.
import VOA.Examples.TwoSeriesJetPoincareDual
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

namespace VOA.TwoSeries.JetPoincareTwo

open MvPolynomial Finset JetPoincareVdm JetPoincareDual StrictModel HighJet LiftDegN

noncomputable section

/-! ### Exponent vectors and multisets -/

theorem weight_toMS {k : ℕ} (w : ℕ → ℕ) (B : Finset (Fin k)) (e : Fin k →₀ ℕ) :
    Finsupp.weight w (toMS B e) = ∑ i ∈ B, w (e i) := by
  rw [toMS, map_sum]
  exact sum_congr rfl fun i _ => by rw [Finsupp.weight_single, one_smul]

theorem degree_toMS {k : ℕ} (B : Finset (Fin k)) (e : Fin k →₀ ℕ) :
    (toMS B e).degree = #B := by
  rw [toMS, map_sum]
  simp [Finsupp.degree_single]

theorem mem_support_toMS {k : ℕ} {B : Finset (Fin k)} {e : Fin k →₀ ℕ} {m : ℕ}
    (hm : m ∈ (toMS B e).support) : ∃ i ∈ B, e i = m := by
  classical
  obtain ⟨i, hi, hm'⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hm)
  refine ⟨i, hi, ?_⟩
  have := Finsupp.support_single_subset hm'
  rw [mem_singleton] at this
  exact this.symm

/-- The exponent vectors of `k` points with exponent sum `d`. -/
def Ek (k d : ℕ) : Finset (Fin k →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple k d).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_Ek {k d : ℕ} {e : Fin k →₀ ℕ} : e ∈ Ek k d ↔ ∑ i, e i = d := by
  rw [Ek, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.Nat.mem_antidiagonalTuple] at hx
    simpa using! hx
  · intro h
    refine ⟨Finsupp.equivFunOnFinite e, ?_, by simp⟩
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa using! h

theorem mem_Lid_of {k N : ℕ} {f : XP k} (h : ∀ e ∈ f.support, ∃ i, N ≤ e i) : f ∈ Lid k N := by
  have hL : Lid k N = Ideal.span ((fun s => monomial s (1 : ℂ)) ''
      Set.range fun i : Fin k => Finsupp.single i N) := by
    rw [Lid, ← Set.range_comp]
    congr 1
    ext x
    simp [X_pow_eq_monomial]
  rw [hL, mem_ideal_span_monomial_image]
  intro e he
  obtain ⟨i, hi⟩ := h e he
  refine ⟨Finsupp.single i N, ⟨i, rfl⟩, fun j => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hij
  · subst hij; exact hi
  · exact Nat.zero_le _

theorem weight_wT_toMS {k : ℕ} (e : Fin k →₀ ℕ) :
    Finsupp.weight wT (toMS univ e) = e.degree + k := by
  rw [weight_toMS, Finsupp.degree_eq_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### The box span -/

/-- The span of the `T`-monomials of degree `k`, weight `E` in `T_0, …, T_{N-1}`. -/
def boxSpan (N k E : ℕ) : Submodule ℂ TPoly :=
  Submodule.span ℂ {P | ∃ s : ℕ →₀ ℕ, P = monomial s 1 ∧ s.degree = k ∧
    Finsupp.weight wT s = E ∧ ∀ m ∈ s.support, m < N}

theorem mk_mem_boxW_of_mem_boxSpan {n N k E : ℕ} {P : TPoly} (hP : P ∈ boxSpan N k E) :
    Ideal.Quotient.mk (jetIdealT n) P ∈ boxW (tn n) N k (E : ℤ) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨s, rfl, hk, hE, hN⟩ := hP
    exact mk_mem_boxW_of_vars (monomial_mem_tMonW s 1 hk hE)
      (by rw [vars_monomial one_ne_zero]; exact hN)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul c P _ hP =>
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul, Ideal.Quotient.mkₐ_eq_mk]
    exact Submodule.smul_mem _ c hP

end
end VOA.TwoSeries.JetPoincareTwo
