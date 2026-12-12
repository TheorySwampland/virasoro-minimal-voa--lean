/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 regroups declarations from the files named below.
-- Every declaration keeps its original namespace, signature and proof.
import VOA.Examples.TwoSeriesJetRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VOA.TwoSeries.StrictModel
open MvPolynomial
noncomputable section
section Line
variable (R : Type) [CommRing R] [Algebra ℂ R]

-- From TwoSeriesMembershipLine.lean
/-- The `ℂ`-span of the products `t_{m₁} ⋯ t_{m_k}` of total weight `Σ (m_i + 1) = e`. -/
def tMonW (t : ℕ → R) (k : ℕ) (e : ℤ) : Submodule ℂ R :=
  Submodule.span ℂ
    {x | ∃ l : List ℕ, l.length = k ∧ (((l.map fun m => m + 1).sum : ℕ) : ℤ) = e ∧
      (l.map t).prod = x}

end Line
section Box
variable {R : Type} [CommRing R] [Algebra ℂ R]

-- From TwoSeriesMembershipEndpoint.lean
/-- The span of the products `t_{m₁} ⋯ t_{m_k}` of weight `Σ (m_i + 1) = e` with all `m_i < N`. -/
def boxW (t : ℕ → R) (N k : ℕ) (e : ℤ) : Submodule ℂ R :=
  Submodule.span ℂ {x | ∃ l : List ℕ, l.length = k ∧ (((l.map fun m => m + 1).sum : ℕ) : ℤ) = e ∧
    (∀ m ∈ l, m < N) ∧ (l.map t).prod = x}

end Box

namespace InclLow

-- From TwoSeriesInclLow.lean
theorem boxW_map (n N k : ℕ) (e : ℤ) :
    (boxW (X : ℕ → TPoly) N k e).map (Ideal.Quotient.mkₐ ℂ (jetIdealT n)).toLinearMap ≤
      boxW (tn n) N k e := by
  rw [boxW, Submodule.map_span_le]
  rintro _ ⟨l, hl, he, hN, rfl⟩
  refine Submodule.subset_span ⟨l, hl, he, hN, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  rfl

/-- Kill the jets `T_m` with `m ∉ S`. -/
def cut (S : ℕ → Prop) [DecidablePred S] : TPoly →ₐ[ℂ] TPoly :=
  aeval fun m => if S m then X m else 0

theorem cut_listProd (S : ℕ → Prop) [DecidablePred S] (l : List ℕ) :
    cut S (l.map X).prod = if ∀ x ∈ l, S x then (l.map X).prod else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, cut, aeval_X]
    by_cases hx : S x
    · simp only [hx, if_true, List.forall_mem_cons, true_and]
      split_ifs <;> simp
    · simp [hx]

theorem cut_eq_self {S : ℕ → Prop} [DecidablePred S] {F : TPoly} (h : ∀ m ∈ F.vars, S m) :
    cut S F = F := by
  conv_rhs => rw [← aeval_X_left_apply F]
  change eval₂Hom (algebraMap ℂ TPoly) _ F = eval₂Hom (algebraMap ℂ TPoly) _ F
  refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
  rw [if_pos (h i hi)]

-- From TwoSeriesInclLow.lean
theorem cut_tMonW_le_boxW (N k : ℕ) (e : ℤ) :
    (tMonW TPoly X k e).map (cut (· < N)).toLinearMap ≤ boxW X N k e := by
  rw [tMonW, Submodule.map_span_le]
  rintro _ ⟨l, hl, he, rfl⟩
  rw [AlgHom.toLinearMap_apply, cut_listProd]
  split_ifs with h
  · exact Submodule.subset_span ⟨l, hl, he, h, rfl⟩
  · exact Submodule.zero_mem _

end InclLow

namespace LiftDegN

-- From TwoSeriesLiftDegN.lean
/-- The weight `T_m ↦ m + 1`. -/
abbrev wT : ℕ → ℕ := fun m => m + 1

/-- The weight-`E` component. -/
abbrev pw (E : ℕ) : TPoly →ₗ[ℂ] TPoly := weightedHomogeneousComponent wT E

theorem isWH_listProd : ∀ l : List ℕ,
    IsWeightedHomogeneous wT ((l.map X).prod : TPoly) (l.map fun m => m + 1).sum
  | [] => by simpa using! isWeightedHomogeneous_one (R := ℂ) wT
  | x :: l => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (isWeightedHomogeneous_X ℂ wT x).mul (isWH_listProd l)

theorem pw_tMonW {k E : ℕ} {F : TPoly} (hF : F ∈ tMonW TPoly X k (E : ℤ)) : pw E F = F := by
  induction hF using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l, -, he, rfl⟩ := hP
    have he' : (l.map fun m => m + 1).sum = E := by exact_mod_cast he
    exact (he' ▸ isWH_listProd l).weightedHomogeneousComponent_same
  | zero => exact map_zero _
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ]
  | smul c P _ hP => rw [map_smul, hP]

end LiftDegN

namespace HighJet
open InclLow LiftDegN

-- From TwoSeriesHighJet.lean
/-- The jet `(Tⁿ)_j`. -/
abbrev jg (n j : ℕ) : TPoly := PowerSeries.coeff j (tSer ^ n)

theorem jetIdealT_eq (n : ℕ) : jetIdealT n = Ideal.span (Set.range (jg n)) := rfl

theorem jg_mem (n j : ℕ) : jg n j ∈ jetIdealT n := Ideal.subset_span ⟨j, rfl⟩

-- From TwoSeriesHighJet.lean
/-! ### `T`-monomial spans and homogeneity -/

theorem isWH_listProd_aff (a b : ℕ) : ∀ l : List ℕ,
    IsWeightedHomogeneous (fun m => a + b * m) ((l.map MvPolynomial.X).prod : TPoly)
      (l.length * a + b * l.sum)
  | [] => by simpa using! isWeightedHomogeneous_one (R := ℂ) (fun m : ℕ => a + b * m)
  | x :: l => by
    rw [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    have := (isWeightedHomogeneous_X ℂ (fun m => a + b * m) x).mul (isWH_listProd_aff a b l)
    convert this using 1
    ring

theorem sum_map_succ (l : List ℕ) : (l.map fun m => m + 1).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- `T`-monomials of degree `k` and weight `E` are weighted homogeneous for `m ↦ a + b m`. -/
theorem tMonW_isWH (a b : ℕ) {k E : ℕ} {F : TPoly} (hF : F ∈ tMonW TPoly MvPolynomial.X k (E : ℤ)) :
    IsWeightedHomogeneous (fun m => a + b * m) F (k * a + b * (E - k)) := by
  induction hF using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l, hl, he, rfl⟩ := hP
    have h := isWH_listProd_aff a b l
    have he' : (l.map fun m => m + 1).sum = E := by exact_mod_cast he
    rw [sum_map_succ] at he'
    have : k * a + b * (E - k) = l.length * a + b * l.sum := by
      rw [hl]; congr 2; omega
    rw [this]; exact h
  | zero => exact isWeightedHomogeneous_zero ℂ _ _
  | add P Q _ _ hP hQ => exact hP.add hQ
  | smul c P _ hP => exact (weightedHomogeneousSubmodule ℂ _ _).smul_mem c hP

theorem homogeneous_of_tMonW {k E : ℕ} {F : TPoly}
    (hF : F ∈ tMonW TPoly MvPolynomial.X k (E : ℤ)) : F.IsHomogeneous k := by
  have h := tMonW_isWH 1 0 hF
  have hw : (fun m : ℕ => 1 + 0 * m) = (1 : ℕ → ℕ) := by funext m; simp
  rw [hw] at h
  simpa using! h

/-! ### Monomials as list products -/

theorem prod_map_X_toMultiset (s : ℕ →₀ ℕ) :
    ((Finsupp.toMultiset s).map (MvPolynomial.X : ℕ → TPoly)).prod = monomial s 1 := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton,
      X_pow_eq_monomial, monomial_mul, one_mul]

theorem sum_map_toMultiset (g : ℕ → ℕ) (s : ℕ →₀ ℕ) :
    ((Finsupp.toMultiset s).map g).sum = Finsupp.weight g s := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih, Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
      map_add]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]

/-- A monomial of degree `k` and weight `E` lies in `tMonW`. -/
theorem monomial_mem_tMonW {k E : ℕ} (s : ℕ →₀ ℕ) (c : ℂ) (hk : Finsupp.degree s = k)
    (hE : Finsupp.weight wT s = E) :
    monomial s c ∈ tMonW TPoly MvPolynomial.X k (E : ℤ) := by
  have h1 : monomial s c = c • monomial s (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Finsupp.toMultiset s).toList, ?_, ?_, ?_⟩)
  · have h := sum_map_toMultiset (fun _ => 1) s
    rw [← Finsupp.degree_eq_weight_one, hk, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one] at h
    rw [Multiset.length_toList, h]
  · have h := sum_map_toMultiset wT s
    rw [hE] at h
    rw [← h]
    conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset s)]
    rw [Multiset.map_coe, Multiset.sum_coe]
  · rw [← prod_map_X_toMultiset]
    conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset s)]
    rw [Multiset.map_coe, Multiset.prod_coe]

-- From TwoSeriesHighJet.lean
/-- A `T`-polynomial in `T_0, …, T_{N-1}` maps into the box of `R_n`. -/
theorem mk_mem_boxW_of_vars {n N k E : ℕ} {F : TPoly}
    (hF : F ∈ tMonW TPoly MvPolynomial.X k (E : ℤ)) (hv : ∀ m ∈ F.vars, m < N) :
    Ideal.Quotient.mk (jetIdealT n) F ∈ boxW (tn n) N k (E : ℤ) := by
  have h := cut_tMonW_le_boxW N k (E : ℤ) (Submodule.mem_map.mpr ⟨F, hF, rfl⟩)
  rw [AlgHom.toLinearMap_apply, cut_eq_self hv] at h
  have := boxW_map n N k (E : ℤ) (Submodule.mem_map.mpr ⟨F, h, rfl⟩)
  rwa [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at this

-- From TwoSeriesHighJet.lean
/-- **The jet-ideal Poincaré lemma** in the slot `(N, k, E)`: a `T`-polynomial of degree `k` and
weight `E` all of whose derivatives `∂/∂T_M` with `M ≥ N` lie in the jet ideal `J_n` is, modulo
`J_n`, a polynomial in `T_0, …, T_{N-1}` (it lands in the box of `R_n`). -/
def JetPoincare (n N k E : ℕ) : Prop :=
  ∀ F ∈ tMonW TPoly MvPolynomial.X k (E : ℤ), (∀ M, N ≤ M → pderiv M F ∈ jetIdealT n) →
    Ideal.Quotient.mk (jetIdealT n) F ∈ boxW (tn n) N k (E : ℤ)

end HighJet

namespace HighDegSucc
open LiftDegN

-- From TwoSeriesHighDegSucc.lean
theorem eq_zero_of_wt_lt {F : TPoly} {k E : ℕ} (hk : F.IsHomogeneous k)
    (hw : IsWeightedHomogeneous wT F E) (h : E < k) : F = 0 := by
  rw [as_sum F]
  refine Finset.sum_eq_zero fun s hs => ?_
  exfalso
  have h1 : Finsupp.weight 1 s = k := hk (mem_support_iff.mp hs)
  have h2 : Finsupp.weight wT s = E := hw (mem_support_iff.mp hs)
  have hle : Finsupp.weight 1 s ≤ Finsupp.weight wT s := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.one_apply, smul_eq_mul, mul_one, wT]; nlinarith
  omega

end HighDegSucc
end
end VOA.TwoSeries.StrictModel
