/-
The local inner product installation and the finite-spectrum argument adapt
VOA/Examples/ConcreteHodgeTensor.lean and VOA/Examples/TwoSeriesSocleDualCore.lean
from LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license described in input/leanvoa/LICENSE.
-/
module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith

/-!
# A negative generalized eigenvector of lowest horizontal weight

This is the finite-dimensional step of the lowest-weight argument in
`interface.md`. The form convention here agrees with LeanVOA, with a conjugate-linear
first slot. We use the Rayleigh minimum for the pair of forms, then minimize the real
part of the charge on the resulting eigenspace. The latter argument is the finite
spectrum argument of LeanVOA's `VOA.SocleDual.exists_sing_of_ne`, with
the minimum taken before applying the lowering operator.
-/

@[expose] public section
namespace Atlas28

open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A Hermitian form, given as a function so that restricted pairings can be used directly. -/
structure HermitianData (G : V → V → ℂ) : Prop where
  symm : ∀ x y, star (G x y) = G y x
  add_right : ∀ x y z, G x (y + z) = G x y + G x z
  smul_right : ∀ (a : ℂ) x y, G x (a • y) = a * G x y

namespace HermitianData

variable {g : V → V → ℂ}

theorem add_left (hg : HermitianData g) (x y z : V) :
    g (x + y) z = g x z + g y z := by
  rw [← hg.symm z (x + y), hg.add_right, star_add, hg.symm, hg.symm]

theorem smul_left (hg : HermitianData g) (a : ℂ) (x y : V) :
    g (a • x) y = conj a * g x y := by
  rw [← hg.symm y (a • x), hg.smul_right, star_mul, hg.symm, mul_comm, starRingEnd_apply]

theorem neg_left (hg : HermitianData g) (x y : V) : g (-x) y = -g x y := by
  simpa using hg.smul_left (-1) x y

theorem zero_left (hg : HermitianData g) (x : V) : g 0 x = 0 := by
  simpa using hg.smul_left 0 x x

theorem nonneg (hg : HermitianData g) (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re) (v : V) :
    0 ≤ (g v v).re := by
  by_cases hv : v = 0
  · rw [hv, hg.zero_left, Complex.zero_re]
  · exact (hpos v hv).le

/-- Turn the auxiliary positive form into a local inner product. -/
@[instance_reducible]
noncomputable def core (hg : HermitianData g) (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re) :
    InnerProductSpace.Core ℂ V where
  inner := g
  conj_inner_symm x y := hg.symm y x
  re_inner_nonneg := hg.nonneg hpos
  add_left := hg.add_left
  smul_left x y a := hg.smul_left a x y
  definite x hx := by
    by_contra h
    have hh := hpos x h
    rw [hx, Complex.zero_re] at hh
    exact lt_irrefl _ hh

end HermitianData

section Metric

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The Riesz representative and its symmetry in the auxiliary inner product. -/
private theorem hermitian_representative {G : W → W → ℂ} (hG : HermitianData G) :
    ∃ T : Module.End ℂ W, T.IsSymmetric ∧ ∀ x y, inner ℂ (T x) y = G x y := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let L : W → W →ₗ[ℂ] ℂ := fun x =>
    { toFun := G x
      map_add' := hG.add_right x
      map_smul' := fun a y => hG.smul_right a x y }
  let r : W → W := fun x =>
    (InnerProductSpace.toDual ℂ W).symm (LinearMap.toContinuousLinearMap (L x))
  have hr (x y : W) : inner ℂ (r x) y = G x y :=
    InnerProductSpace.toDual_symm_apply (x := y) (y := LinearMap.toContinuousLinearMap (L x))
  let T : Module.End ℂ W :=
    { toFun := r
      map_add' := by
        intro x y
        refine ext_inner_right ℂ fun z => ?_
        rw [inner_add_left, hr, hr, hr, hG.add_left]
      map_smul' := by
        intro a x
        change r (a • x) = a • r x
        refine ext_inner_right ℂ fun y => ?_
        rw [inner_smul_left, hr, hr, hG.smul_left] }
  refine ⟨T, ?_, hr⟩
  intro x y
  change inner ℂ (r x) y = inner ℂ x (r y)
  rw [← inner_conj_symm x (r y), hr, hr, starRingEnd_apply, hG.symm]

/-- A failing direction gives a nonpositive Rayleigh minimum. -/
private theorem exists_nonpositive_rayleigh {G : W → W → ℂ} (hG : HermitianData G)
    (x : W) (hx : x ≠ 0) (hbad : (G x x).re ≤ 0) :
    ∃ θ : ℝ, θ ≤ 0 ∧ ∃ v : W, v ≠ 0 ∧ ∀ w, G v w = (θ : ℂ) * inner ℂ v w := by
  let : Nontrivial W := ⟨⟨x, 0, hx⟩⟩
  obtain ⟨T, hs, ht⟩ := hermitian_representative hG
  let q : {y : W // y ≠ 0} → ℝ := fun y => (inner ℂ (T y) y).re / ‖(y : W)‖ ^ 2
  let T' : W →L[ℂ] W := LinearMap.toContinuousLinearMap T
  have hb : BddBelow (Set.range q) := by
    refine ⟨-‖T'‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (T'.rayleighQuotient_le_norm (y : W))).1
  let θ : ℝ := ⨅ y, q y
  have hθ : θ ≤ 0 := by
    refine (ciInf_le hb ⟨x, hx⟩).trans ?_
    change (inner ℂ (T x) x).re / ‖x‖ ^ 2 ≤ 0
    rw [ht]
    exact div_nonpos_of_nonpos_of_nonneg hbad (sq_nonneg _)
  have he : T.HasEigenvalue (θ : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  refine ⟨θ, hθ, v, hv.2, fun w => ?_⟩
  rw [← ht, Module.End.mem_eigenspace_iff.mp hv.1, inner_smul_left, Complex.conj_ofReal]

end Metric

variable [FiniteDimensional ℂ V]

/-- Generalized negative eigenvector for two forms, with no prior norm on the layer.
Nondegeneracy of the first form excludes the zero minimum. -/
theorem exists_negative_direction {G g : V → V → ℂ} (hG : HermitianData G)
    (hg : HermitianData g) (hnd : ∀ v, (∀ w, G v w = 0) → v = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re)
    (hbad : ¬ ∀ v, v ≠ 0 → 0 < (G v v).re) :
    ∃ θ : ℝ, θ < 0 ∧ ∃ v : V, v ≠ 0 ∧ ∀ w, G v w = (θ : ℂ) * g v w := by
  push Not at hbad
  obtain ⟨x, hx, hxx⟩ := hbad
  let C : InnerProductSpace.Core ℂ V := hg.core hpos
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.toCore
  obtain ⟨θ, hθ, v, hv, he⟩ := exists_nonpositive_rayleigh hG x hx hxx
  refine ⟨θ, lt_of_le_of_ne hθ ?_, v, hv, he⟩
  intro hθ0
  apply hv
  apply hnd
  intro w
  rw [he, hθ0, Complex.ofReal_zero, zero_mul]

/-- Extract a lowest charge inside a nonzero stable subspace. The finite spectrum
is minimized before applying the lowering map, so a single commutator suffices. -/
theorem exists_lowest_in (F H : Module.End ℂ V) (K : Submodule ℂ V)
    (hK : ∃ v ∈ K, v ≠ 0)
    (hf : ∀ x ∈ K, F x ∈ K) (hh : ∀ x ∈ K, H x ∈ K)
    (hHF : ∀ x, H (F x) = F (H x) - (2 : ℂ) • F x) :
    ∃ v ∈ K, v ≠ 0 ∧ F v = 0 ∧ ∃ c : ℂ, H v = c • v := by
  obtain ⟨u, hu, hu0⟩ := hK
  let : Nontrivial K := ⟨⟨⟨u, hu⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩⟩
  let T : Module.End ℂ K := H.restrict hh
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image {a : ℂ | T.HasEigenvalue a}
    Complex.re (Module.End.finite_hasEigenvalue T) (Module.End.exists_eigenvalue T)
  have hc' : T.HasEigenvalue c := hc
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  have hvH : H (v : V) = c • (v : V) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
  refine ⟨v, v.property, fun h => hv.2 (Subtype.ext h), ?_, c, hvH⟩
  by_contra hF
  have hd : T.HasEigenvalue (c - 2) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨F v, hf v v.property⟩) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change H (F (v : V)) = (c - 2) • F (v : V)
      rw [hHF, hvH, map_smul, sub_smul]
    · exact fun h => hF (congrArg Subtype.val h)
  have hlt := hmin _ hd
  simp only [Complex.sub_re, Complex.re_ofNat] at hlt
  linarith

omit [FiniteDimensional ℂ V] in
/-- A lowest vector of even charge in a positive auxiliary form has charge `-2j`.
Only the `F,E` adjoint relation is needed. -/
theorem lowest_charge {g : V → V → ℂ} (hg : HermitianData g)
    (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re)
    (E F H : Module.End ℂ V) (hf : ∀ x y, g (F x) y = g x (E y))
    (hEF : ∀ x, E (F x) - F (E x) = H x)
    (heven : ∀ (c : ℂ) (v : V), v ≠ 0 → H v = c • v → ∃ n : ℤ, c = 2 * (n : ℂ))
    (v : V) (hv : v ≠ 0) (hF : F v = 0) (c : ℂ) (hH : H v = c • v) :
    ∃ j : ℕ, H v = -(2 * (j : ℂ)) • v := by
  obtain ⟨n, rfl⟩ := heven c v hv hH
  have hneg : H v = -F (E v) := by rw [← hEF, hF, map_zero, zero_sub]
  have hscalar : g (H v) v = ((2 * (n : ℝ) : ℝ) : ℂ) * g v v := by
    rw [hH, hg.smul_left]
    simp only [map_mul, map_ofNat, map_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have hdiag : ((2 * (n : ℝ) : ℝ) : ℂ) * g v v = -g (E v) (E v) := by
    rw [← hscalar, hneg, hg.neg_left, hf]
  have he := congrArg Complex.re hdiag
  rw [Complex.re_ofReal_mul, Complex.neg_re] at he
  have hn : n ≤ 0 := by
    by_contra! hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlt := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hn') (hpos v hv)
    rw [he] at hlt
    exact (neg_nonpos.mpr (hg.nonneg hpos (E v))).not_gt hlt
  refine ⟨(-n).toNat, ?_⟩
  have hcast : (((-n).toNat : ℕ) : ℂ) = -(n : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hn), Int.cast_neg]
  rw [hcast, mul_neg, neg_neg, hH]

omit [FiniteDimensional ℂ V] in
/-- In a positive inner product the charge of a Cartan eigenvector is real. -/
theorem real_charge {g : V → V → ℂ} (hg : HermitianData g)
    (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re)
    (H : Module.End ℂ V) (hgH : ∀ x y, g (H x) y = g x (H y))
    (v : V) (hv : v ≠ 0) (c : ℂ) (hc : H v = c • v) : (c.re : ℂ) = c := by
  have hn : g v v ≠ 0 := by
    intro hz
    have h := hpos v hv
    rw [hz, Complex.zero_re] at h
    exact lt_irrefl _ h
  apply Complex.conj_eq_iff_re.mp
  apply mul_right_cancel₀ hn
  rw [← hg.smul_left, ← hg.smul_right, ← hc, hgH]

/-- A negative generalized eigenspace contains a lowest vector with a real charge.
No integrality or parity of the ambient charge spectrum is required. -/
theorem exists_negative_lowest_real {G g : V → V → ℂ}
    (hG : HermitianData G) (hg : HermitianData g)
    (hnd : ∀ v, (∀ w, G v w = 0) → v = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re)
    (E F H : Module.End ℂ V)
    (hGF : ∀ x y, G (F x) y = G x (E y)) (hgF : ∀ x y, g (F x) y = g x (E y))
    (hGH : ∀ x y, G (H x) y = G x (H y)) (hgH : ∀ x y, g (H x) y = g x (H y))
    (hHF : ∀ x, H (F x) = F (H x) - (2 : ℂ) • F x)
    (hbad : ¬ ∀ v, v ≠ 0 → 0 < (G v v).re) :
    ∃ v : V, v ≠ 0 ∧ ∃ θ : ℝ, θ < 0 ∧ (∀ w, G v w = (θ : ℂ) * g v w) ∧
      ∃ r : ℝ, F v = 0 ∧ H v = (r : ℂ) • v := by
  obtain ⟨θ, hθ, v, hv, hve⟩ := exists_negative_direction hG hg hnd hpos hbad
  let K : Submodule ℂ V :=
    { carrier := {x | ∀ w, G x w = (θ : ℂ) * g x w}
      zero_mem' := by
        intro w
        rw [hG.zero_left, hg.zero_left, mul_zero]
      add_mem' := by
        intro x y hx hy w
        rw [hG.add_left, hg.add_left, hx w, hy w, mul_add]
      smul_mem' := by
        intro a x hx w
        rw [hG.smul_left, hg.smul_left, hx w, mul_left_comm] }
  have stable (M N : Module.End ℂ V) (hM : ∀ x y, G (M x) y = G x (N y))
      (hm : ∀ x y, g (M x) y = g x (N y)) : ∀ x ∈ K, M x ∈ K := by
    intro x hx w
    rw [hM, hm, hx (N w)]
  obtain ⟨u, hu, hu0, huF, c, huc⟩ :=
    exists_lowest_in F H K ⟨v, hve, hv⟩ (stable F E hGF hgF) (stable H H hGH hgH) hHF
  refine ⟨u, hu0, θ, hθ, hu, c.re, huF, ?_⟩
  rw [real_charge hg hpos H hgH u hu0 c huc, huc]

/-- A wrong sign on a layer produces a common negative generalized eigenvector
of the two forms which is also a lowest-weight vector for the horizontal action. -/
theorem exists_negative_lowest {G g : V → V → ℂ} (hG : HermitianData G)
    (hg : HermitianData g) (hnd : ∀ v, (∀ w, G v w = 0) → v = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < (g v v).re)
    (E F H : Module.End ℂ V)
    (hGF : ∀ x y, G (F x) y = G x (E y)) (hgF : ∀ x y, g (F x) y = g x (E y))
    (hGH : ∀ x y, G (H x) y = G x (H y)) (hgH : ∀ x y, g (H x) y = g x (H y))
    (hHF : ∀ x, H (F x) = F (H x) - (2 : ℂ) • F x)
    (hEF : ∀ x, E (F x) - F (E x) = H x)
    (heven : ∀ (c : ℂ) (v : V), v ≠ 0 → H v = c • v → ∃ n : ℤ, c = 2 * (n : ℂ))
    (hbad : ¬ ∀ v, v ≠ 0 → 0 < (G v v).re) :
    ∃ v : V, v ≠ 0 ∧ ∃ θ : ℝ, θ < 0 ∧ (∀ w, G v w = (θ : ℂ) * g v w) ∧
      ∃ j : ℕ, F v = 0 ∧ H v = -(2 * (j : ℂ)) • v := by
  obtain ⟨u, hu0, θ, hθ, hu, r, huF, huH⟩ :=
    exists_negative_lowest_real hG hg hnd hpos E F H hGF hgF hGH hgH hHF hbad
  obtain ⟨j, hj⟩ := lowest_charge hg hpos E F H hgF hEF heven u hu0 huF r huH
  exact ⟨u, hu0, θ, hθ, hu, j, huF, hj⟩

end Atlas28
