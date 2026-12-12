-- Adapted for Atlas 28 from jcguu95/Lean_VOA at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-- Original module paths restored from VOA/Maintained/Examples/Examples/LYGramRank.lean. See VOA/NOTICE.md.
/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
import VOA.Examples.LYGramCount
import VOA.Examples.RRLowerGram

-- Atlas 28 retains the general BSA continuity and matrix arguments.
-- The singular specialization used below is the uniform two-series proof.
open Finset

noncomputable section

namespace VOA.RRLower.LYGram

open VOA.InverseDS.VirasoroVerma VOA.VirasoroScreening VOA.Classification.COne
open VOA.Classification.COne.FFLower
open Polynomial Filter Topology
open scoped Classical

/-! ## Continuity at `t₀` -/

theorem bsaSource_cont0 (N r : ℕ) (cf hf : ℂ → ℂ) (a : ℂ)
    (ih : ∀ j < r, ∀ i : VermaPartitions j,
      ContinuousAt (fun t => lc (cf t) (hf t) j (vermaBSAState (cf t) (hf t) t N j) i) a)
    (i : VermaPartitions r) :
    ContinuousAt (fun t => lc (cf t) (hf t) r (vermaBSASource (cf t) (hf t) t N r) i) a := by
  have he : ∀ t, lc (cf t) (hf t) r (vermaBSASource (cf t) (hf t) t N r) i =
      ∑ j : Fin r, ∑ ν : VermaPartitions j,
        lc (cf t) (hf t) j (vermaBSAState (cf t) (hf t) t N j) ν * wc r ((r - 1 - j) :: ν.val) i := by
    intro t
    rw [vermaBSASource, lc_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j : ℕ) : ℤ) - (r : ℤ) = -((r - 1 - j : ℕ) : ℤ) - 1 := by omega
    rw [hj, lc_mode_neg _ _ j (r - 1 - j) r (by omega) _ (vermaBSAState_mem_level _ _ t N j),
      Finset.sum_apply]
    rfl
  simp only [he]
  refine cAt_sum _ _ _ fun j _ => cAt_sum _ _ _ fun ν _ => ?_
  exact (ih j j.isLt ν).mul continuousAt_const

theorem bsaState_cont0 (N : ℕ) (cf hf : ℂ → ℂ) (a : ℂ) :
    ∀ r, ∀ i : VermaPartitions r,
      ContinuousAt (fun t => lc (cf t) (hf t) r (vermaBSAState (cf t) (hf t) t N r) i) a := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      have he : ∀ t, lc (cf t) (hf t) 0 (vermaBSAState (cf t) (hf t) t N 0) i = wc 0 [] i := by
        intro t
        rw [vermaBSAState_zero, ← negWord_nil,
          lc_eq_of_levelState _ _ _ _ _ (levelState_wc _ _ 0 [] rfl)]
      simp only [he]
      exact continuousAt_const
    · have he : ∀ t, lc (cf t) (hf t) r (vermaBSAState (cf t) (hf t) t N r) i =
          (-t / ((r : ℂ) * ((N : ℂ) - (r : ℂ)))) *
            lc (cf t) (hf t) r (vermaBSASource (cf t) (hf t) t N r) i := by
        intro t
        rw [vermaBSAState_eq_source _ _ _ N r hpos, lc_smul]
        rfl
      simp only [he]
      refine ContinuousAt.mul ?_ (bsaSource_cont0 N r cf hf a (fun j hj => ih j hj) i)
      exact (continuousAt_id.neg).div_const _

theorem bsaS_cont0 (N : ℕ) (a : ℂ) (i : VermaPartitions N) :
    ContinuousAt (fun t => bsaS t N i) a :=
  bsaSource_cont0 N N _ _ a (fun j _ => bsaState_cont0 N _ _ a j) i

theorem eq_at {F1 F2 : ℂ → ℂ} {a : ℂ} (h1 : ContinuousAt F1 a) (h2 : ContinuousAt F2 a)
    (h : ∀ᶠ t in 𝓝[≠] a, F1 t = F2 t) : F1 a = F2 a :=
  tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
    ((h2.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ ht => ht.symm))

/-! ## Corank of a polynomial matrix bounds the order of its determinant -/

/-- **Corank ≤ order.** If `P(c₀)` is symmetric with kernel of dimension `k`, then
`(X - c₀)^k` divides `det P`. -/
theorem pow_dvd_det_of_ker {ρ : Type} [Fintype ρ] (P : Matrix ρ ρ ℂ[X]) (c0 : ℂ)
    (hsym : (P.map (Polynomial.eval c0)).transpose = P.map (Polynomial.eval c0)) :
    ∃ Q : ℂ[X], P.det =
      (X - Polynomial.C c0) ^ Module.finrank ℂ (LinearMap.ker (P.map (Polynomial.eval c0)).mulVecLin) * Q := by
  set W := LinearMap.ker (P.map (Polynomial.eval c0)).mulVecLin with hW
  let bW := Module.finBasis ℂ W
  let v : Fin (Module.finrank ℂ W) → ρ → ℂ := fun j => (bW j : ρ → ℂ)
  have hv : LinearIndependent ℂ v := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨ρ', _, e, f, hM⟩ := exists_complement v hv
  have hb : ∀ k, (P.map (Polynomial.eval c0)).mulVec (Sum.elim v f (Sum.inl k)) = 0 := by
    intro k
    exact LinearMap.mem_ker.mp (bW k).2
  obtain ⟨Q, hQ, -⟩ := block_det e P c0 hsym (Sum.elim v f) hb
  set d := (Matrix.of fun i k => Sum.elim v f (e.symm k) i).det with hd
  refine ⟨Polynomial.C ((d ^ 2)⁻¹) * Q, ?_⟩
  rw [Fintype.card_fin] at hQ
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero _ hM
  calc P.det = Polynomial.C ((d ^ 2)⁻¹) * (Polynomial.C (d ^ 2) * P.det) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hd2, Polynomial.C_1, one_mul]
    _ = _ := by rw [hQ]; ring

/-- A compression `Fᵀ G F` has rank at most `rank G`. -/
theorem rank_compress_le {ι ρ : Type} [Fintype ι] [Fintype ρ] (G : Matrix ι ι ℂ)
    (f : ρ → ι → ℂ) :
    (Matrix.of fun j j' : ρ => f j ⬝ᵥ G.mulVec (f j')).rank ≤ G.rank := by
  set F : Matrix ι ρ ℂ := Matrix.of fun i j => f j i with hF
  have heq : (Matrix.of fun j j' : ρ => f j ⬝ᵥ G.mulVec (f j')) = F.transpose * G * F := by
    ext j j'
    simp only [Matrix.of_apply, hF, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [heq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The vacuum Gram matrix with the central charge as the polynomial variable. -/
def GC (n : ℕ) : Matrix (VermaPartitions n) (VermaPartitions n) ℂ[X] :=
  vermaAlgebraGramMatrix (Polynomial.X : ℂ[X]) (Polynomial.C 0) n

theorem GC_map_eval (c : ℂ) (n : ℕ) : (GC n).map (Polynomial.eval c) = vermaGramMatrix c 0 n := by
  have he := vermaAlgebraGramMatrix_eval (Polynomial.X : ℂ[X]) (Polynomial.C 0)
    (Polynomial.aeval c) n
  have e1 : (Polynomial.aeval c) (Polynomial.C (0 : ℂ)) = 0 := by simp
  rw [aeval_X, e1] at he
  rw [← he]
  ext i j
  simp [GC]

/-- The complement block as a polynomial matrix in `c`. -/
def PD (n : ℕ) {ρ : Type} [Fintype ρ] (f : ρ → VermaPartitions n → ℂ) : Matrix ρ ρ ℂ[X] :=
  Matrix.of fun j j' => pairX (GC n) (f j) (f j')

theorem PD_map_eval (n : ℕ) {ρ : Type} [Fintype ρ] (f : ρ → VermaPartitions n → ℂ) (c : ℂ) :
    (PD n f).map (Polynomial.eval c) =
      Matrix.of fun j j' : ρ => f j ⬝ᵥ (vermaGramMatrix c 0 n).mulVec (f j') := by
  ext j j'
  simp only [PD, Matrix.map_apply, Matrix.of_apply, eval_pairX, GC_map_eval]

theorem PD_symm (n : ℕ) {ρ : Type} [Fintype ρ] (f : ρ → VermaPartitions n → ℂ) (c : ℂ) :
    ((PD n f).map (Polynomial.eval c)).transpose = (PD n f).map (Polynomial.eval c) := by
  rw [PD_map_eval]
  ext j j'
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, vermaGramMatrix_symm, dotProduct_comm]

theorem card_vp_one : Fintype.card (VermaPartitions 1) = 1 := by
  have h := ffpp_eq 1
  have h1 : pp ((1 : ℕ) : ℤ) = 1 := by decide
  rw [h1] at h
  exact_mod_cast h

end VOA.RRLower.LYGram
end
