/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
-- Atlas 28 keeps the VOASubalgebra construction through toVOA.
import VOA.Modules.FiniteGenerationProof

namespace VOA

open scoped BigOperators

-- Lean 4.35 port: newer Mathlib makes the commutator Lie ring of an associative ring a local instance only.
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-! ## Vertex operator subalgebras -/

/-- **A vertex operator subalgebra**: a subspace containing `𝟙` and `ω`, closed under all products
`u₍ₙ₎v`, and **graded** (stable under the projections onto the homogeneous pieces). -/
structure VOASubalgebra (W : VertexOperatorAlgebra 𝒱) where
  carrier : Submodule ℂ 𝒱
  vacuum_mem : W.vacuum ∈ carrier
  conformal_mem : W.conformalVector ∈ carrier
  smul_mem : ∀ u ∈ carrier, ∀ (n : ℤ), ∀ v ∈ carrier, W.smul u n v ∈ carrier
  graded : ∀ (n : ℤ), ∀ v ∈ carrier, piHom W n v ∈ carrier

namespace VOASubalgebra

variable {W : VertexOperatorAlgebra 𝒱} (S : VOASubalgebra W)

/-- Every coefficient of `Y(u,z)` preserves the subalgebra when `u` does. -/
theorem coeff_mem {u : 𝒱} (hu : u ∈ S.carrier) (k : ℤ) {x : 𝒱} (hx : x ∈ S.carrier) :
    W.Y u k x ∈ S.carrier := by
  have := S.smul_mem u hu (-k - 1) x hx
  rwa [PreVertexAlgebra.smul_def, mode_apply, show -(-k - 1) - 1 = k from by ring] at this

/-- The restricted state–field correspondence `Y_S(u,z)`, `u ∈ S`. -/
noncomputable def YS : S.carrier →ₗ[ℂ] FormalDist (Module.End ℂ S.carrier) where
  toFun u := fun k => (W.Y u k).restrict (fun x hx => S.coeff_mem u.2 k hx)
  map_add' u v := by
    funext k
    ext x
    simp only [Submodule.coe_add, map_add, LinearMap.restrict_apply]
    rfl
  map_smul' c u := by
    funext k
    ext x
    simp only [Submodule.coe_smul, map_smul, LinearMap.restrict_apply, RingHom.id_apply]
    rfl

@[simp] theorem YS_apply_coe (u : S.carrier) (k : ℤ) (x : S.carrier) :
    ((S.YS u k x : S.carrier) : 𝒱) = W.Y u k x := rfl

@[simp] theorem mode_YS_coe (u : S.carrier) (n : ℤ) (x : S.carrier) :
    ((mode (S.YS u) n x : S.carrier) : 𝒱) = mode (W.Y u) n x := rfl

/-- The induced grading `Sₙ = S ∩ 𝒱ₙ`. -/
def gradingS (n : ℤ) : Submodule ℂ S.carrier := (W.grading n).comap S.carrier.subtype

theorem mem_gradingS {n : ℤ} {x : S.carrier} : x ∈ S.gradingS n ↔ (x : 𝒱) ∈ W.grading n := Iff.rfl

/-- The induced grading is finite-dimensional. -/
instance gradingS_finrank (n : ℤ) : FiniteDimensional ℂ (S.gradingS n) := by
  haveI := W.finrank n
  refine Module.Finite.of_injective (LinearMap.codRestrict (W.grading n)
    (S.carrier.subtype.comp (S.gradingS n).subtype) (fun x => x.2)) ?_
  intro x y hxy
  have := congrArg Subtype.val hxy
  try simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
  exact Subtype.ext (Subtype.ext this)

/-- The induced grading is an internal direct sum. -/
theorem gradingS_isInternal : DirectSum.IsInternal S.gradingS := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · -- independence: pull back the independence of `W.grading` along the injective `subtype`
    have hW := W.isInternal.submodule_iSupIndep
    refine iSupIndep_def.mpr (fun i => ?_)
    rw [Submodule.disjoint_def]
    intro x hxi hxrest
    have h1 : (x : 𝒱) ∈ W.grading i := hxi
    have h2 : (x : 𝒱) ∈ ⨆ (j) (_ : j ≠ i), W.grading j := by
      have hmap : Submodule.map S.carrier.subtype (⨆ (j) (_ : j ≠ i), S.gradingS j)
          ≤ ⨆ (j) (_ : j ≠ i), W.grading j := by
        rw [Submodule.map_iSup]
        refine iSup_mono (fun j => ?_)
        rw [Submodule.map_iSup]
        refine iSup_mono (fun _ => ?_)
        exact Submodule.map_comap_le _ _
      exact hmap ⟨x, hxrest, rfl⟩
    have := (iSupIndep_def.mp hW i)
    rw [Submodule.disjoint_def] at this
    exact Subtype.ext (this _ h1 h2)
  · -- spanning: every `x ∈ S` is the (finite) sum of its homogeneous projections, all in `S`
    rw [eq_top_iff]
    intro x _
    classical
    have hdec := DirectSum.sum_support_decompose W.grading (x : 𝒱)
    have hx : x = ∑ n ∈ (DirectSum.decompose W.grading (x : 𝒱)).support,
        (⟨piHom W n (x : 𝒱), S.graded n x x.2⟩ : S.carrier) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hdec.symm
    rw [hx]
    refine Submodule.sum_mem _ (fun n _ => ?_)
    exact Submodule.mem_iSup_of_mem n (piHom_mem W n (x : 𝒱))

/-- Restricted commutators agree with the commutator's restriction, degree by degree. -/
theorem mulBySubPow_bracket_coe (u v : S.carrier) (N : ℕ) (m n : ℤ) (x : S.carrier) :
    ((mulBySubPow N (bracketDist (S.YS u) (S.YS v)) m n x : S.carrier) : 𝒱)
      = mulBySubPow N (bracketDist (W.Y u) (W.Y v)) m n x := by
  induction N generalizing m n with
  | zero =>
      simp only [mulBySubPow, LinearMap.id_apply, bracketDist_apply, LinearMap.sub_apply,
        Module.End.mul_apply, Submodule.coe_sub]
      rfl
  | succ N ih =>
      simp only [mulBySubPow, LinearMap.comp_apply, mulBySub_apply, LinearMap.sub_apply,
        Submodule.coe_sub, ih]

/-- **A vertex operator subalgebra is a vertex operator algebra**, with the restricted
state–field correspondence, the induced grading, and the same central charge. -/
noncomputable def toVOA : VertexOperatorAlgebra S.carrier where
  grading := S.gradingS
  isInternal := S.gradingS_isInternal
  finrank := S.gradingS_finrank
  Y := S.YS
  vacuum := ⟨W.vacuum, S.vacuum_mem⟩
  vacuum_mem := by rw [mem_gradingS]; exact W.vacuum_mem
  grading_mode := by
    intro k l u hu v hv n
    rw [mem_gradingS] at hu hv ⊢
    rw [mode_YS_coe]
    exact W.grading_mode u hu v hv n
  vacuum_Y := by
    funext k
    ext x
    rw [YS_apply_coe, W.vacuum_Y, FormalDist.one_apply, FormalDist.one_apply]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  creation := by
    intro u
    refine ⟨Subtype.ext ?_, fun n hn => Subtype.ext ?_⟩
    · rw [mode_YS_coe]; exact (W.creation u).1
    · rw [mode_YS_coe, Submodule.coe_zero]; exact (W.creation u).2 n hn
  locality := by
    intro u v
    obtain ⟨N, hN⟩ := W.locality u v
    refine ⟨N, ?_⟩
    funext m n
    ext x
    rw [S.mulBySubPow_bracket_coe u v N m n x, hN]
    rfl
  regularity := by
    intro u v
    obtain ⟨N, hN⟩ := W.regularity u v
    exact ⟨N, fun n hn => Subtype.ext (by rw [mode_YS_coe, hN n hn]; rfl)⟩
  conformalVector := ⟨W.conformalVector, S.conformal_mem⟩
  conformal_mem := by rw [mem_gradingS]; exact W.conformal_mem
  centralCharge := W.centralCharge
  virasoro := by
    intro m n
    ext x
    have h := congrArg (fun T : Module.End ℂ 𝒱 => T (x : 𝒱)) (W.virasoro m n)
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply] at h ⊢
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, mode_YS_coe]
    rw [h]
    split_ifs <;> simp
  L0_grading := by
    intro n v hv
    rw [mem_gradingS] at hv
    exact Subtype.ext (by rw [mode_YS_coe, Submodule.coe_smul]; exact W.L0_grading v hv)
  translation := by
    intro v
    funext k
    ext x
    rw [YS_apply_coe]
    change W.Y (mode (W.Y W.conformalVector) 0 v) k x = _
    rw [W.translation v, deriv_apply, deriv_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    simp
  vacuum_grade := by
    ext x
    rw [mem_gradingS, W.vacuum_grade, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by rw [Submodule.coe_smul]; exact hc)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hc, Submodule.coe_smul]⟩
  positivity := by
    intro n hn
    ext x
    rw [mem_gradingS, W.positivity n hn]
    simp

theorem toVOA_centralCharge : S.toVOA.centralCharge = W.centralCharge := rfl

end VOASubalgebra

end VOA
