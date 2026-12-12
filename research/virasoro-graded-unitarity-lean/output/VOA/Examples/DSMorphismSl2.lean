/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
-- Atlas 28 retains the tensor, support and parity statements.
-- The morphism to the triplet-lattice example is not used here.
import VOA.Examples.DSReductionSl2

namespace VOA.DSMor
open scoped TensorProduct
open Module (End)

section TensorGrading

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- **The canonical weight operator of an internal `ℂ`-grading**: the endomorphism acting on the
`h`-component by the scalar `h`.  Built from the decomposition supplied by `IsInternal`, so it
needs no extra input. -/
noncomputable def wtOp (G : ℂ → Submodule ℂ A) (hG : DirectSum.IsInternal G) : End ℂ A :=
  letI := hG.chooseDecomposition G
  (DirectSum.toModule ℂ ℂ A (fun h => h • (G h).subtype)).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

/-- Each graded piece sits inside the corresponding eigenspace of `wtOp`.  This is the
"separating operator" whose absence `Core/TensorVOA`'s closing note conjectures. -/
theorem grading_le_eigen_wtOp (G : ℂ → Submodule ℂ A) (hG : DirectSum.IsInternal G) (h : ℂ) :
    G h ≤ Module.End.eigenspace (wtOp G hG) h := by
  letI := hG.chooseDecomposition G
  intro x hx
  rw [Module.End.mem_eigenspace_iff]
  show (DirectSum.toModule ℂ ℂ A (fun j => j • (G j).subtype))
      ((DirectSum.decomposeLinearEquiv G) x) = h • x
  have hdec : (DirectSum.decomposeLinearEquiv G) x
      = DirectSum.of (fun j => (G j : Submodule ℂ A)) h ⟨x, hx⟩ := by
    change DirectSum.decompose G x = _
    exact DirectSum.decompose_coe (ℳ := fun j => (G j : Submodule ℂ A)) (⟨x, hx⟩ : G h)
  rw [hdec, show (DirectSum.of (fun j => (G j : Submodule ℂ A)) h ⟨x, hx⟩)
      = DirectSum.lof ℂ ℂ (fun j => (G j : Submodule ℂ A)) h ⟨x, hx⟩ from rfl,
    DirectSum.toModule_lof]
  rfl

/-- The **total** weight operator `L₀ ⊗ 1 + 1 ⊗ L₀` on the tensor product. -/
noncomputable def L0tot (LA : End ℂ A) (LB : End ℂ B) : End ℂ (A ⊗[ℂ] B) :=
  TensorProduct.map LA (LinearMap.id) + TensorProduct.map (LinearMap.id) LB

/-- A product of eigenspaces lands in the eigenspace of `L0tot` for the *sum* of the
eigenvalues.  This is the whole content: weights add under the convolution. -/
theorem tenSub_le_eigen (LA : End ℂ A) (LB : End ℂ B) (h₁ h₂ : ℂ)
    (P : Submodule ℂ A) (Q : Submodule ℂ B)
    (hP : P ≤ Module.End.eigenspace LA h₁) (hQ : Q ≤ Module.End.eigenspace LB h₂) :
    TensorVA.tenSub P Q ≤ Module.End.eigenspace (L0tot LA LB) (h₁ + h₂) := by
  intro u hu
  refine TensorVA.tenSub_induction (P := P) (Q := Q)
    (motive := fun w => w ∈ Module.End.eigenspace (L0tot LA LB) (h₁ + h₂))
    (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    (fun c x hx => Submodule.smul_mem _ c hx) ?_ hu
  intro a ha b hb
  have hA : LA a = h₁ • a := Module.End.mem_eigenspace_iff.mp (hP ha)
  have hB : LB b = h₂ • b := Module.End.mem_eigenspace_iff.mp (hQ hb)
  rw [Module.End.mem_eigenspace_iff, L0tot, LinearMap.add_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul, hA, hB]
  simp only [LinearMap.id_coe, id_eq, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    add_smul]

/-- Independence of the convolution grading, from any pair of separating weight operators. -/
theorem tenGrading_iSupIndep_of_eigen (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B)
    (LA : End ℂ A) (LB : End ℂ B)
    (hA : ∀ h : ℂ, V.grading h ≤ Module.End.eigenspace LA h)
    (hB : ∀ h : ℂ, W.grading h ≤ Module.End.eigenspace LB h) :
    iSupIndep (TensorVA.tenGrading V W) := by
  refine (Module.End.eigenspaces_iSupIndep (L0tot LA LB)).mono ?_
  intro h
  refine iSup_le fun h₁ => ?_
  have := tenSub_le_eigen LA LB h₁ (h - h₁) (V.grading h₁) (W.grading (h - h₁))
    (hA h₁) (hB (h - h₁))
  rwa [show h₁ + (h - h₁) = h from by ring] at this

/-- **`TensorGradingHyp.iSupIndep` is a theorem, not a hypothesis.**  The convolution weight
components of a tensor product of vertex superalgebras are independent, unconditionally. -/
theorem tenGrading_iSupIndep (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B) :
    iSupIndep (TensorVA.tenGrading V W) :=
  tenGrading_iSupIndep_of_eigen V W (wtOp V.grading V.isInternal) (wtOp W.grading W.isInternal)
    (grading_le_eigen_wtOp V.grading V.isInternal) (grading_le_eigen_wtOp W.grading W.isInternal)

/-- Hence the convolution weight grading is an internal direct sum, unconditionally. -/
theorem tenGrading_isInternal (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B) :
    DirectSum.IsInternal (TensorVA.tenGrading V W) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨tenGrading_iSupIndep V W, TensorVA.tenGrading_iSup_eq_top V W⟩

/-- **`TensorGradingHyp` is a one-clause hypothesis.**  Only finite-dimensionality of the
convolution weight spaces has to be supplied by hand; independence comes for free. -/
theorem tensorGradingHyp_of_finrank (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B)
    (hfin : ∀ h : ℂ, FiniteDimensional ℂ (TensorVA.tenGrading V W h)) :
    TensorVA.TensorGradingHyp V W where
  iSupIndep := tenGrading_iSupIndep V W
  finrank := hfin

end TensorGrading

section UnitEmbed

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- `Y(𝟙,z)` is the identity field, coefficientwise, for a bare vertex superalgebra.  (The
repository has this for `VertexOperatorAlgebra` and `SuperVertexOperatorAlgebra` only.) -/
theorem Y_vacuum_applySVA (W : SuperVertexAlgebra B) (j : ℤ) (v : B) :
    (W.Y W.vacuum) j v = if j = 0 then v else 0 := by
  rw [W.vacuum_Y]
  show (1 : FormalDist (End ℂ B)) j v = _
  rw [FormalDist.one_apply]
  split_ifs with h
  · rfl
  · rfl

/-- **The unit embedding** `ι : A → A ⊗ B`, `x ↦ x ⊗ 𝟙_B`. -/
noncomputable def unitEmbed (W : SuperVertexAlgebra B) : A →ₗ[ℂ] A ⊗[ℂ] B :=
  (TensorProduct.mk ℂ A B).flip W.vacuum

@[simp] theorem unitEmbed_apply (W : SuperVertexAlgebra B) (x : A) :
    unitEmbed W x = x ⊗ₜ[ℂ] W.vacuum := rfl

/-- **The unit embedding is injective** whenever `𝟙_B ≠ 0`: a dual functional `f` with
`f 𝟙_B = 1` produces the retraction `x ⊗ b ↦ f(b) • x`. -/
theorem unitEmbed_injective (W : SuperVertexAlgebra B) (hW : W.vacuum ≠ 0) :
    Function.Injective (unitEmbed (A := A) W) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hW
  have hret : ∀ x : A,
      (TensorProduct.rid ℂ A) (TensorProduct.map (LinearMap.id (R := ℂ) (M := A)) f
        (unitEmbed W x)) = x := by
    intro x
    rw [unitEmbed_apply, TensorProduct.map_tmul, hf]
    simp
  intro x y hxy
  rw [← hret x, ← hret y, hxy]

end UnitEmbed

section Finrank

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- `tenSub P Q` is the image of `P ⊗ Q` under the inclusion of both factors. -/
theorem tenSub_eq_range (P : Submodule ℂ A) (Q : Submodule ℂ B) :
    TensorVA.tenSub P Q = LinearMap.range (TensorProduct.map P.subtype Q.subtype) := by
  refine le_antisymm ?_ ?_
  · rw [TensorVA.tenSub, Submodule.span_le]
    rintro t ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩ : P) ⊗ₜ[ℂ] (⟨b, hb⟩ : Q), by rw [TensorProduct.map_tmul]; rfl⟩
  · rintro t ⟨u, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
        rw [TensorProduct.map_tmul]
        exact TensorVA.tmul_mem_tenSub a.2 b.2
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- A product of finite-dimensional weight spaces is finite-dimensional. -/
theorem tenSub_finiteDimensional (P : Submodule ℂ A) (Q : Submodule ℂ B)
    [FiniteDimensional ℂ P] [FiniteDimensional ℂ Q] :
    FiniteDimensional ℂ (TensorVA.tenSub P Q) := by
  rw [tenSub_eq_range]
  infer_instance

/-- `⊥ ⊗ Q = ⊥`. -/
theorem tenSub_bot_left (Q : Submodule ℂ B) : TensorVA.tenSub (⊥ : Submodule ℂ A) Q = ⊥ := by
  rw [TensorVA.tenSub, Submodule.span_eq_bot]
  rintro t ⟨a, ha, b, _, rfl⟩
  rw [Submodule.mem_bot] at ha
  rw [ha, TensorProduct.zero_tmul]

/-- `P ⊗ ⊥ = ⊥`. -/
theorem tenSub_bot_right (P : Submodule ℂ A) : TensorVA.tenSub P (⊥ : Submodule ℂ B) = ⊥ := by
  rw [TensorVA.tenSub, Submodule.span_eq_bot]
  rintro t ⟨a, _, b, hb, rfl⟩
  rw [Submodule.mem_bot] at hb
  rw [hb, TensorProduct.tmul_zero]

/-- **Weight support in `ℕ`**: the grading vanishes outside the non-negative integers. -/
def NatSupported (G : ℂ → Submodule ℂ A) : Prop :=
  ∀ h : ℂ, (¬ ∃ n : ℕ, (n : ℂ) = h) → G h = ⊥

/-- If a convolution weight `h` is itself not a natural number, no splitting contributes. -/
theorem tenGrading_eq_bot_of_not_nat (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B)
    (hV : NatSupported V.grading) (hW : NatSupported W.grading) {h : ℂ}
    (hh : ¬ ∃ n : ℕ, (n : ℂ) = h) : TensorVA.tenGrading V W h = ⊥ := by
  rw [TensorVA.tenGrading, iSup_eq_bot]
  intro h₁
  by_cases h1 : ∃ n : ℕ, (n : ℂ) = h₁
  · obtain ⟨n, rfl⟩ := h1
    rw [hW (h - (n : ℂ)) (by
      rintro ⟨m, hm⟩
      exact hh ⟨n + m, by push_cast; linear_combination hm⟩), tenSub_bot_right]
  · rw [hV h₁ h1, tenSub_bot_left]

/-- **The `finrank` clause of `TensorGradingHyp`, for `ℕ`-supported factors.**  Only the
`N + 1` splittings `h = i + (N − i)` with `0 ≤ i ≤ N` can contribute, and each contributes a
finite-dimensional piece. -/
theorem tenGrading_finiteDimensional_of_natSupported (V : SuperVertexAlgebra A)
    (W : SuperVertexAlgebra B) (hV : NatSupported V.grading) (hW : NatSupported W.grading)
    (h : ℂ) : FiniteDimensional ℂ (TensorVA.tenGrading V W h) := by
  classical
  by_cases hh : ∃ n : ℕ, (n : ℂ) = h
  · obtain ⟨N, rfl⟩ := hh
    set S : Fin (N + 1) → Submodule ℂ (A ⊗[ℂ] B) := fun i =>
      TensorVA.tenSub (V.grading ((i : ℕ) : ℂ)) (W.grading (((N : ℕ) : ℂ) - ((i : ℕ) : ℂ)))
      with hSdef
    haveI hSfin : ∀ i : Fin (N + 1), FiniteDimensional ℂ (S i) := by
      intro i
      haveI := V.finrank ((i : ℕ) : ℂ)
      haveI := W.finrank (((N : ℕ) : ℂ) - ((i : ℕ) : ℂ))
      rw [hSdef]
      exact tenSub_finiteDimensional _ _
    have hle : TensorVA.tenGrading V W ((N : ℕ) : ℂ) ≤ ⨆ i, S i := by
      rw [TensorVA.tenGrading]
      refine iSup_le fun h₁ => ?_
      by_cases h1 : ∃ n : ℕ, (n : ℂ) = h₁
      · obtain ⟨n, rfl⟩ := h1
        by_cases hn : n ≤ N
        · exact le_iSup S (⟨n, by omega⟩ : Fin (N + 1))
        · rw [hW (((N : ℕ) : ℂ) - ((n : ℕ) : ℂ)) (by
            rintro ⟨m, hm⟩
            have hc : ((m + n : ℕ) : ℂ) = ((N : ℕ) : ℂ) := by
              push_cast
              linear_combination hm
            have hNm : m + n = N := by exact_mod_cast hc
            omega), tenSub_bot_right]
          exact bot_le
      · rw [hV h₁ h1, tenSub_bot_left]
        exact bot_le
    exact Submodule.finiteDimensional_of_le hle
  · rw [tenGrading_eq_bot_of_not_nat V W hV hW hh]
    infer_instance

/-- **The one-hypothesis form of `TensorGradingHyp`**: two `ℕ`-supported vertex superalgebras
have a legitimate convolution bigrading, with nothing left to assume. -/
theorem tensorGradingHyp_of_natSupported (V : SuperVertexAlgebra A) (W : SuperVertexAlgebra B)
    (hV : NatSupported V.grading) (hW : NatSupported W.grading) :
    TensorVA.TensorGradingHyp V W :=
  tensorGradingHyp_of_finrank V W
    (tenGrading_finiteDimensional_of_natSupported V W hV hW)

end Finrank

/-! ### Discharging the hypotheses for the Drinfeld–Sokolov pair -/

/-- A positive-energy ordinary vertex algebra is `ℕ`-supported in the `ℂ`-graded reading:
`gradingC` is `⊥` off the integers, and `⊥` at the negative ones. -/
theorem natSupported_toSuper {A : Type*} [AddCommGroup A] [Module ℂ A] (V : PreVertexAlgebra A)
    (hpos : ∀ n : ℤ, n < 0 → V.grading n = ⊥) : NatSupported V.toSuper.grading := by
  intro h hh
  show V.gradingC h = ⊥
  by_cases hz : ∃ n : ℤ, (n : ℂ) = h
  · obtain ⟨n, rfl⟩ := hz
    rw [V.gradingC_intCast]
    refine hpos n ?_
    by_contra hn
    have hnn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    exact hh ⟨n.toNat, by exact_mod_cast hnn⟩
  · exact V.gradingC_of_not_int hz

/-- **The affine factor is `ℕ`-supported**: `V^k(𝔰𝔩₂)` is of CFT type, by
`AffineVOA.gradingZA_positivity`. -/
theorem natSupported_affSVA (k : ℂ) (hk : k + 2 ≠ 0) :
    NatSupported (DSsl2.affSVA k hk).grading :=
  natSupported_toSuper (AffineVOA.Vir.affineVA k hk)
    (fun n hn => AffineVOA.gradingZA_positivity k n hn)

/-- **The ghost factor is `ℕ`-supported**: `gradingGh h` is spanned by the words of ghost weight
`h`, and `ghWeight l` is a natural number, so there are no words at all off `ℕ`. -/
theorem natSupported_bcGhostSVA : NatSupported Ghost.bcGhostSVA.grading := by
  intro h hh
  show Ghost.gradingGh h = ⊥
  rw [Ghost.gradingGh, Submodule.span_eq_bot]
  rintro x ⟨l, hl, rfl⟩
  exact absurd ⟨Ghost.ghWeight l, hl⟩ hh

/-- The purely even reading of an ordinary vertex algebra is parity-compatible: its parity
involution is the identity (`DSsl2.parityInvol_toSuper`). -/
theorem parityCompatible_toSuper {A : Type*} [AddCommGroup A] [Module ℂ A] (V : PreVertexAlgebra A) :
    TensorVA.ParityCompatible V.toSuper := by
  intro h u hu
  rw [DSsl2.parityInvol_toSuper V, LinearMap.id_coe, id_eq]
  exact hu

/-- **The ghost system is parity-compatible.**  Each spanning word `stWordSF l` is
parity-homogeneous (parity `= |l| mod 2`, by `SympFerm.stWordSF_mem_evenOdd`), so `(-1)^F` acts
on it by a scalar and cannot move it out of its weight space. -/
theorem parityCompatible_bcGhostSVA : TensorVA.ParityCompatible Ghost.bcGhostSVA := by
  intro h u hu
  have hu' : u ∈ Submodule.span ℂ (SympFerm.stWordSF '' Ghost.ghWtWordsAt h) := hu
  clear hu
  induction hu' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      have hpar : SympFerm.stWordSF l
          ∈ (TensorVA.parGr Ghost.bcGhostSVA).parity ((l.length : ℕ) : ZMod 2) :=
        SympFerm.stWordSF_mem_evenOdd l
      rw [(TensorVA.parGr Ghost.bcGhostSVA).parityInvol_homog hpar]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Everything in a purely even vertex algebra is even. -/
theorem mem_parity_zero_toSuper {A : Type*} [AddCommGroup A] [Module ℂ A] (V : PreVertexAlgebra A)
    (u : A) : u ∈ V.toSuper.parity 0 := by
  show u ∈ (ParityGrading.even A).parity 0
  rw [ParityGrading.even_parity_zero]
  exact Submodule.mem_top

end VOA.DSMor
