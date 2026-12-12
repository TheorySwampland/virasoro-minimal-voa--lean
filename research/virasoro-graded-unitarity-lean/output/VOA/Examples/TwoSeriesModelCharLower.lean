-- Adapted for Atlas 28 from jcguu95/Lean_VOA at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-- Original module paths restored from VOA/Maintained/Examples/Examples/TwoSeriesModelCharLower.lean. See VOA/NOTICE.md.
/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 retains finite dimensionality at all indices.
import VOA.Examples.TwoSeriesModelCharEval
import VOA.Examples.TwoSeriesModelCharFermionic


namespace VOA.TwoSeries.ModelChar

open MvPolynomial VOA.SymbolModel VOA.TwoSeries.StrictModel VOA.JetProduct VOA.QSeries
open VOA.AffineVOA.CorrectedR (Generator)
open VOA.AdamovicSymbol (wordWt letterWt)
open scoped BigOperators

noncomputable section

/-! ### Finite dimensionality of the model pieces -/

instance generator_finite : Finite Generator := by
  refine Finite.of_injective (fun g : Generator => match g with
    | .current a => (some a : Option (Fin 3))
    | .sugawara => none) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

theorem letterWt_pos (l : Generator × ℕ) : (l.2 : ℤ) + 1 ≤ letterWt l := by
  obtain ⟨g, k⟩ := l
  cases g <;> simp [letterWt]

theorem le_wordWt (w : List (Generator × ℕ)) (l : Generator × ℕ) (hl : l ∈ w) :
    (l.2 : ℤ) + 1 ≤ wordWt w := by
  induction w with
  | nil => simp at hl
  | cons x w ih =>
    have hx := letterWt_pos x
    have hw : 0 ≤ wordWt w := by
      clear ih hl
      induction w with
      | nil => simp [wordWt]
      | cons y w ihw =>
        have := letterWt_pos y
        simp only [wordWt, List.map_cons, List.sum_cons] at ihw ⊢
        omega
    rcases List.mem_cons.mp hl with rfl | h
    · simp only [wordWt, List.map_cons, List.sum_cons] at hw ⊢; omega
    · have := ih h
      have hx0 : 0 ≤ letterWt x := by have := letterWt_pos x; omega
      simp only [wordWt, List.map_cons, List.sum_cons] at this ⊢; omega

theorem words_finite (r : ℕ) (d : ℤ) :
    {w : List (Generator × ℕ) | w.length = r ∧ wordWt w = d}.Finite := by
  classical
  set S : Set (Generator × ℕ) := {l | l.2 < d.toNat + 1}
  have hS : S.Finite := (Set.finite_univ.prod (Set.finite_Iio (d.toNat + 1))).subset
    (fun l hl => ⟨Set.mem_univ _, hl⟩)
  haveI := hS.to_subtype
  have hfin := (List.finite_length_eq S r).image (List.map Subtype.val)
  refine hfin.subset ?_
  rintro w ⟨hw, hwt⟩
  have hmem : ∀ l ∈ w, l ∈ S := by
    intro l hl
    have := le_wordWt w l hl
    rw [hwt] at this
    show l.2 < d.toNat + 1
    omega
  refine ⟨w.pmap (fun l hl => (⟨l, hl⟩ : S)) hmem, by simp [hw], ?_⟩
  simp [List.map_pmap]

instance modelDeg_finiteDimensional' (R : Type) [CommRing R] [Algebra ℂ R] (t : ℕ → R)
    (r : ℕ) (d : ℤ) : FiniteDimensional ℂ (modelDeg R t r d) := by
  have : {Q | ∃ w : List (Generator × ℕ), w.length = r ∧ wordWt w = d ∧ mword R t w = Q} =
      (fun w => mword R t w) '' {w | w.length = r ∧ wordWt w = d} := by
    ext Q; simp [and_assoc]
  rw [modelDeg, this]
  exact FiniteDimensional.span_of_finite ℂ ((words_finite r d).image _)

end
end VOA.TwoSeries.ModelChar
