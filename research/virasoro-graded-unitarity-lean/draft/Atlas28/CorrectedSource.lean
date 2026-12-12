/-
Copyright (c) 2026 Fedor Popov. All rights reserved.
Released under Apache 2.0 license as described in VOA/LICENSE.
Authors: Fedor Popov

Atlas 28 selection from LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Only the universal lemmas from the four files named below are included.
The imports, local context and namespace have changed. The definitions
and proofs are preserved. See work/current_word.py for the extraction.
-/
import VOA.Examples.AffineSl2GoodFiltration

set_option maxSynthPendingDepth 3
noncomputable section

namespace Atlas28.CorrectedSource

open VOA VOA.VertexOperatorAlgebra
open VOA.AffineVOA VOA.AffineVOA.Inst VOA.AffineVOA.CorrectedR

section
variable {ι : Type*} {N : Type*} [AddCommGroup N] [Module ℂ N]

-- From VOA/Examples/JetStrictSqueeze.lean
/-- If `P e ≤ J e` with `J` independent, the `d`-component of an element of `⨆ P` that lies
in `J d` lies in `P d`. -/
theorem mem_of_mem_iSup_indep {J P : ι → Submodule ℂ N} (hJ : iSupIndep J)
    (hPJ : ∀ e, P e ≤ J e) {d : ι} {y : N} (hy : y ∈ J d) (hy' : y ∈ ⨆ e, P e) : y ∈ P d := by
  rw [iSup_split_single P d] at hy'
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy'
  have hb' : b ∈ ⨆ (e) (_ : e ≠ d), J e :=
    (iSup_mono fun e => iSup_mono fun _ => hPJ e) hb
  have hbd : b ∈ J d := by
    have := sub_mem hy (hPJ d ha)
    rwa [add_sub_cancel_left] at this
  have hb0 : b = 0 := (Submodule.disjoint_def.mp (hJ d)) b hbd hb'
  rw [hb0, add_zero]; exact ha

end

variable (k : ℂ) (hk : k + 2 ≠ 0)

-- From VOA/Examples/BRSTGoodnessMatter.lean
/-- **A nonnegative current mode does not raise the corrected degree of a word.** -/
theorem correctedWord_J_nonneg (a : Fin 3) {n : ℤ} (hn : 0 ≤ n) :
    ∀ w : List (Generator × ℕ),
      J k a n (correctedWordState k hk w) ∈ correctedAffineRPiece k hk w.length
  | [] => by
      rw [correctedWordState_nil, closed_vacuum, J_vacuum_nonneg k a hn]
      exact Submodule.zero_mem _
  | (.current b, r) :: rest => by
      have ih := correctedWord_J_nonneg a hn rest
      have hrest := correctedWordState_mem_piece k hk rest (p := rest.length) le_rfl
      have hw : correctedWordState k hk ((.current b, r) :: rest) =
          J k b (-(r : ℤ) - 1) (correctedWordState k hk rest) := by
        rw [correctedWordState_cons]
        exact smul_currentState_eq_J k hk b _ _
      rw [hw]
      have hcomm := LinearMap.congr_fun (current_comm k a b n (-(r : ℤ) - 1))
        (correctedWordState k hk rest)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply] at hcomm
      rw [sub_eq_iff_eq_add] at hcomm
      rw [hcomm]
      simp only [List.length_cons]
      have hJ : ∀ (c : Fin 3) (m : ℤ) {v : WakModule k} {q : ℕ},
          v ∈ correctedAffineRPiece k hk q → J k c m v ∈ correctedAffineRPiece k hk (q + 1) := by
        intro c m v q hv
        rw [← smul_currentState_eq_J k hk c m v, add_comm]
        exact mode_piece_mem_piece_add k hk (currentState_mem_piece_one k hk c) hv m
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hJ c _ hrest)
      · split_ifs
        · rw [LinearMap.smul_apply, LinearMap.id_apply]
          exact Submodule.smul_mem _ _ (correctedAffineRPiece_mono k hk (Nat.le_succ _) hrest)
        · rw [LinearMap.zero_apply]; exact Submodule.zero_mem _
      · exact hJ b _ ih
  | (.sugawara, r) :: rest => by
      have ih := correctedWord_J_nonneg a hn rest
      have hrest := correctedWordState_mem_piece k hk rest (p := rest.length) le_rfl
      have hw : correctedWordState k hk ((.sugawara, r) :: rest) =
          mode (YA k hk (omegaA k)) ((-(r : ℤ) - 2) + 1) (correctedWordState k hk rest) := by
        rw [correctedWordState_cons, show (-(r : ℤ) - 2) + 1 = -(r : ℤ) - 1 by ring]
        rfl
      rw [hw]
      have hcomm := Vir.Lcomm_J_apply k hk (-(r : ℤ) - 2) a n (correctedWordState k hk rest)
      have hJ : J k a n (mode (YA k hk (omegaA k)) ((-(r : ℤ) - 2) + 1)
          (correctedWordState k hk rest)) =
          mode (YA k hk (omegaA k)) ((-(r : ℤ) - 2) + 1) (J k a n (correctedWordState k hk rest))
            - ((-n : ℤ) : ℂ) • J k a ((-(r : ℤ) - 2) + n) (correctedWordState k hk rest) := by
        rw [hcomm]; abel
      rw [hJ]
      simp only [List.length_cons]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · have h := mode_piece_mem_piece_add k hk (conformalVector_mem_piece_one k hk) ih
          ((-(r : ℤ) - 2) + 1)
        rw [add_comm 1] at h
        simpa only [closed_smul, closed_conformalVector] using! h
      · rw [← smul_currentState_eq_J k hk a _ _, add_comm]
        exact mode_piece_mem_piece_add k hk (currentState_mem_piece_one k hk a) hrest _

theorem correctedPiece_J_nonneg (a : Fin 3) {n : ℤ} (hn : 0 ≤ n) {p : ℕ} {x : WakModule k}
    (hx : x ∈ correctedAffineRPiece k hk p) : J k a n x ∈ correctedAffineRPiece k hk p := by
  rw [correctedAffineRPiece] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact correctedAffineRPiece_mono k hk w.2 (correctedWord_J_nonneg k hk a hn w.1)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

-- From VOA/Examples/AdamovicSymbolWords.lean
/-- The creation operator of a letter. -/
def letterOp (l : Generator × ℕ) : Module.End ℂ (WakModule k) :=
  mode ((affineSl2VOA_closed k hk).Y (generatorState k hk l.1)) (-(l.2 : ℤ) - 1)

theorem correctedWordState_cons' (l : Generator × ℕ) (w : List (Generator × ℕ)) :
    correctedWordState k hk (l :: w) = letterOp k hk l (correctedWordState k hk w) := rfl

theorem letterOp_current (b : Fin 3) (n : ℕ) (x : WakModule k) :
    letterOp k hk (.current b, n) x = J k b (-(n : ℤ) - 1) x :=
  smul_currentState_eq_J k hk b _ x

theorem letterOp_sugawara (n : ℕ) (x : WakModule k) :
    letterOp k hk (.sugawara, n) x = mode (YA k hk (omegaA k)) ((-(n : ℤ) - 2) + 1) x := by
  rw [show (-(n : ℤ) - 2) + 1 = -(n : ℤ) - 1 by ring]
  rfl

-- From VOA/Examples/AdamovicSymbolDescent.lean
/-- The conformal weight of a corrected letter. -/
def letterWt : Generator × ℕ → ℤ
  | (.current _, n) => n + 1
  | (.sugawara, n) => n + 2

/-- The conformal weight of a corrected word. -/
def wordWt (w : List (Generator × ℕ)) : ℤ := (w.map letterWt).sum

theorem correctedWordState_mem_grading (w : List (Generator × ℕ)) :
    correctedWordState k hk w ∈ (affineSl2VOA_closed k hk).grading (wordWt w) := by
  induction w with
  | nil => simpa [wordWt] using! (affineSl2VOA_closed k hk).vacuum_mem_grading_zero
  | cons l w ih =>
    obtain ⟨g, n⟩ := l
    rw [correctedWordState_cons]
    cases g with
    | current a =>
      have h := (affineSl2VOA_closed k hk).grading_mode (currentState k a)
        (currentState_mem_grading k hk a) _ ih (-(n : ℤ) - 1)
      convert h using 2 <;> first
        | (simp only [wordWt, List.map_cons, List.sum_cons, letterWt]; ring; done) | rfl
    | sugawara =>
      have h := (affineSl2VOA_closed k hk).grading_mode
        (affineSl2VOA_closed k hk).conformalVector
        (affineSl2VOA_closed k hk).conformalVector_mem_grading_two _ ih (-(n : ℤ) - 1)
      convert h using 2 <;> first
        | (simp only [wordWt, List.map_cons, List.sum_cons, letterWt]; ring; done) | rfl

/-- The span of the corrected words of length `≤ r` and weight `d`. -/
def wordSpanWt (r : ℕ) (d : ℤ) : Submodule ℂ (WakModule k) :=
  Submodule.span ℂ
    {x | ∃ w : List (Generator × ℕ), w.length ≤ r ∧ wordWt w = d ∧ correctedWordState k hk w = x}

theorem wordSpanWt_le_grading (r : ℕ) (d : ℤ) :
    wordSpanWt k hk r d ≤ (affineSl2VOA_closed k hk).grading d := by
  rw [wordSpanWt, Submodule.span_le]
  rintro _ ⟨w, -, rfl, rfl⟩
  exact correctedWordState_mem_grading k hk w

theorem piece_le_iSup_wordSpanWt (r : ℕ) :
    correctedAffineRPiece k hk r ≤ ⨆ d, wordSpanWt k hk r d := by
  rw [correctedAffineRPiece, Submodule.span_le]
  rintro _ ⟨⟨w, hw⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem (wordWt w) (Submodule.subset_span ⟨w, hw, rfl, rfl⟩)

/-- A weight-`d` element of `F_r` is a combination of weight-`d` words of length `≤ r`. -/
theorem weightPiece_le_wordSpanWt (r : ℕ) (d : ℤ) :
    correctedAffineRWeightPiece k hk r d ≤ wordSpanWt k hk r d := by
  rintro z ⟨hz1, hz2⟩
  exact mem_of_mem_iSup_indep (affineSl2VOA_closed k hk).isInternal.submodule_iSupIndep
    (wordSpanWt_le_grading k hk r) hz2 (piece_le_iSup_wordSpanWt k hk r hz1)

end Atlas28.CorrectedSource

#check @Atlas28.CorrectedSource.correctedPiece_J_nonneg
#check @Atlas28.CorrectedSource.weightPiece_le_wordSpanWt
#print axioms Atlas28.CorrectedSource.correctedPiece_J_nonneg
#print axioms Atlas28.CorrectedSource.weightPiece_le_wordSpanWt
