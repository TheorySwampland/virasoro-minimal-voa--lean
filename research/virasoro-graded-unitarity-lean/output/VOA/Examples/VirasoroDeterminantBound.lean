-- Adapted for Atlas 28 from jcguu95/Lean_VOA at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-- Original module paths restored from VOA/Maintained/Examples/Examples/VirasoroGramDegree.lean. See VOA/NOTICE.md.
/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 moves general matrix statements from VirasoroGramDegree
-- and VirasoroGramDivisibility. The proofs and names are unchanged.
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace VOA.VirDeformModes.NormalOrdering
open Polynomial

/-- With separate degree bounds for each factor, the coefficient at the sum
of the bounds is the product of the corresponding coefficients. No factor is
required to attain its bound, so vanishing leading entries are handled too. -/
theorem coeff_prod_sum_bounds {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (by simp))
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun i hi => h i (by simp [hi])))),
      ih (fun i hi => h i (by simp [hi]))]

/-- For any polynomial matrix with a degree bound depending only on the
column, the determinant coefficient at the sum of the bounds is the determinant
of the matrix of column-top coefficients. This isolates the remaining leading
coefficient calculation from the permutation expansion. -/
theorem coeff_det_sum_column_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (d : ι → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.coeff (∑ j, d j) = Matrix.det (fun i j => (M i j).coeff (d j)) := by
  have hR : Matrix.det (fun i j => (M i j).coeff (d j) : Matrix ι ι ℂ) =
      ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, (M (σ i) i).coeff (d i) :=
    Matrix.det_apply _
  rw [hR, Matrix.det_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hc := coeff_prod_sum_bounds Finset.univ (fun j => M (σ j) j) d
    (fun j _ => h (σ j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hs, one_smul] using! hc
  · simpa only [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg] using! congrArg Neg.neg hc

/-- Each row vanishing at c contributes one factor X-c to the determinant.
The proof factors these rows entry by entry, retaining the quotient matrix. -/
theorem pow_X_sub_C_dvd_det_of_zero_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, (M i j).eval c = 0) :
    (X-Polynomial.C c)^s.card ∣ M.det := by
  classical
  let v : ι → Polynomial ℂ := fun i => if i ∈ s then X-Polynomial.C c else 1
  let Q : Matrix ι ι (Polynomial ℂ) := fun i j =>
    if i ∈ s then M i j /ₘ (X-Polynomial.C c) else M i j
  have he : M = Matrix.of (fun i j => v i * Q i j) := by
    apply Matrix.ext
    intro i j
    by_cases hi : i ∈ s
    · simpa [v, Q, hi] using!
        (mul_divByMonic_eq_iff_isRoot.mpr (h i hi j)).symm
    · simp [v, Q, hi]
  have hv : (∏ i, v i) = (X-Polynomial.C c)^s.card := by
    simp [v, Finset.prod_ite_mem_eq, Finset.prod_const]
  refine ⟨Q.det, ?_⟩
  rw [he, Matrix.det_mul_column, hv]

/-- Invertible constant row changes preserve determinant divisibility.
Their determinant is a nonzero constant polynomial, hence a unit that cancels. -/
theorem pow_X_sub_C_dvd_det_of_null_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) (s : Finset ι)
    (U : Matrix ι ι ℂ) (hU : U.det ≠ 0)
    (h : ∀ i ∈ s, ∀ j, ∑ k, U i k * (M k j).eval c = 0) :
    (X-Polynomial.C c)^s.card ∣ M.det := by
  let A : Matrix ι ι (Polynomial ℂ) := U.map Polynomial.C * M
  have ha : ∀ i ∈ s, ∀ j, (A i j).eval c = 0 := by
    intro i hi j
    simpa [A, Matrix.mul_apply, Polynomial.eval_finsetSum] using! h i hi j
  have hd := pow_X_sub_C_dvd_det_of_zero_rows A c s ha
  have hu : IsUnit (Polynomial.C U.det : Polynomial ℂ) :=
    (isUnit_iff_ne_zero.mpr hU).map Polynomial.C
  change (X-Polynomial.C c)^s.card ∣ (U.map Polynomial.C * M).det at hd
  have hmap : (U.map Polynomial.C).det = Polynomial.C U.det :=
    (Polynomial.C.map_det U).symm
  rw [Matrix.det_mul, hmap] at hd
  exact hu.dvd_mul_left.mp hd

/-- A subset of the rows of a coefficient-space basis may be used as null
relations. Their cardinality gives a proved lower bound for the determinant's
vanishing order, with no deformation data involved. -/
theorem pow_X_sub_C_dvd_det_of_basis_null_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) (s : Finset ι)
    (b : Module.Basis ι ℂ (ι → ℂ))
    (h : ∀ i ∈ s, ∀ j, ∑ k, b i k * (M k j).eval c = 0) :
    (X-Polynomial.C c)^s.card ∣ M.det := by
  have hu : IsUnit (Matrix.of (fun i j => b i j)) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp b.linearIndependent
  have hd : (Matrix.of (fun i j => b i j)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  exact pow_X_sub_C_dvd_det_of_null_rows M c s _ hd h

/-- Any finite linearly independent family of ordinary null rows supplies
its cardinality many determinant factors. The proof completes that family to
a basis; no basis-completion assumption is left to the caller. -/
theorem pow_X_sub_C_dvd_det_of_independent_null_rows
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) (v : τ → ι → ℂ)
    (hv : LinearIndependent ℂ v)
    (h : ∀ i j, ∑ k, v i k * (M k j).eval c = 0) :
    (X-Polynomial.C c)^(Fintype.card τ) ∣ M.det := by
  classical
  let hs := hv.linearIndepOn_id
  let b₀ := Module.Basis.extend hs
  letI : Finite (hs.extend (Set.subset_univ (Set.range v))) :=
    Module.Finite.finite_basis b₀
  letI : Fintype (hs.extend (Set.subset_univ (Set.range v))) := Fintype.ofFinite _
  let e : hs.extend (Set.subset_univ (Set.range v)) ≃ ι :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fintype_fun_eq_card])
  let a : τ ↪ ι := {
    toFun := fun j => e ⟨v j, hs.subset_extend _ (Set.mem_range_self j)⟩
    inj' := by
      intro i j hij
      apply hv.injective
      exact congrArg Subtype.val (e.injective hij) }
  let b := b₀.reindex e
  have hb : ∀ j, b (a j) = v j := by
    intro j
    change b₀.reindex e (e ⟨v j, hs.subset_extend _ (Set.mem_range_self j)⟩) = v j
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [b₀, Module.Basis.extend_apply_self]
  have hd := pow_X_sub_C_dvd_det_of_basis_null_rows M c (Finset.univ.map a) b (by
    intro i hi j
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hi
    rw [hb]
    exact h t j)
  simpa using! hd

/-- The full specialized left nullspace forces that many powers of X-c
in the determinant. A finite basis of the nullspace provides the independent
rows; its inclusion in coefficient space is injective. -/
theorem pow_X_sub_C_nullity_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) :
    (X-Polynomial.C c)^(Module.finrank ℂ
      (LinearMap.ker (M.map (Polynomial.eval c)).vecMulLinear)) ∣ M.det := by
  let K := LinearMap.ker (M.map (Polynomial.eval c)).vecMulLinear
  let b := Module.finBasis ℂ K
  have hv := b.linearIndependent.map' K.subtype K.ker_subtype
  have hh : ∀ i j, ∑ k, (K.subtype (b i)) k * (M k j).eval c = 0 := by
    intro i j
    have hb := (b i).property
    have he := LinearMap.mem_ker.mp hb
    exact congrFun he j
  have hd := pow_X_sub_C_dvd_det_of_independent_null_rows M c _ hv hh
  simpa using! hd

/-- For a nonzero polynomial determinant, its root multiplicity is at least
the dimension of the specialized nullspace. This is only a lower bound;
it does not assert that the root is simple. -/
theorem nullity_le_det_rootMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (c : ℂ) (hM : M.det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (M.map (Polynomial.eval c)).vecMulLinear) ≤
      M.det.rootMultiplicity c := by
  exact (Polynomial.le_rootMultiplicity_iff hM).mpr (pow_X_sub_C_nullity_dvd_det M c)

end VOA.VirDeformModes.NormalOrdering
