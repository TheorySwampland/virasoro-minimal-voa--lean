/-
The word operator, append lemma and adjoint argument below are adapted from
VOA/Examples/VirasoroWordPairing.lean, lines 20–38, LeanVOA
faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
The adaptation uses an arbitrary system of modes with bilinear adjointness.
-/
module

public import ResearchAtlas.Atlas0028VirasoroGradedUnitarity.Definition
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# Interpreting the Atlas 28 vacuum recursion

The prefix in `commute` stays in written order. Only commutator terms
consume an extra unit of recursion depth. We use both conventions for
placing the vacuum in the bilinear form, so that the two matrix indices
have their original order even before extension by conjugate linearity.
-/

@[expose] public section
noncomputable section

namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Ordered product of modes, with the rightmost mode acting first. -/
def virWord (L : ℤ → Module.End ℂ V) : List ℤ → Module.End ℂ V
  | [] => 1
  | n :: w => L n * virWord L w

theorem virWord_append (L : ℤ → Module.End ℂ V) (w t : List ℤ) :
    virWord L (w ++ t) = virWord L w * virWord L t := by
  induction w with
  | nil => simp [virWord]
  | cons n w ih => simp [virWord, ih, mul_assoc]

theorem virWord_replicate (L : ℤ → Module.End ℂ V) (j : ℕ) (m : ℤ) :
    virWord L (List.replicate j m) = L m ^ j := by
  induction j with
  | zero => simp [virWord]
  | succ j ih => rw [List.replicate_succ, virWord, ih, pow_succ']

/-- The state attached to an Atlas word of mode offsets. -/
def wordVector (L : ℤ → Module.End ℂ V) (Ω : V) (u : Word) : V :=
  virWord L (ket u) Ω

theorem wordVector_nil (L : ℤ → Module.End ℂ V) (Ω : V) :
    wordVector L Ω [] = Ω := rfl

theorem wordVector_cons (L : ℤ → Module.End ℂ V) (Ω : V) (n : ℕ) (u : Word) :
    wordVector L Ω (n :: u) = L (-(2 + (n : ℤ))) (wordVector L Ω u) := rfl

/-- Data used to evaluate words. The order of the central factors in
`rel` is that of LeanVOA's `VertexOperatorAlgebra.L_virasoro`. -/
structure VacuumData (c : ℚ) (L : ℤ → Module.End ℂ V) (Ω : V)
    (β : LinearMap.BilinForm ℂ V) : Prop where
  normalized : β Ω Ω = 1
  kill : ∀ m : ℤ, 0 ≤ m → L m Ω = 0
  adj : ∀ (m : ℤ) (x y : V), β (L m x) y = β x (L (-m) y)
  rel : ∀ m n : ℤ, L m * L n - L n * L m =
    ((m : ℂ) - n) • L (m + n) +
      (if m + n = 0 then (((m : ℂ) ^ 3 - m) / 12 * (c : ℂ)) • (1 : Module.End ℂ V)
       else 0)

namespace VacuumData

variable {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V} {β : LinearMap.BilinForm ℂ V}

theorem virWord_adjoint (d : VacuumData c L Ω β) (w : List ℤ) (x y : V) :
    β (virWord L w x) y = β x (virWord L (w.reverse.map Neg.neg) y) := by
  induction w generalizing y with
  | nil => rfl
  | cons n w ih =>
      simp only [virWord, Module.End.mul_apply, d.adj, ih, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, virWord_append, mul_one]

private theorem swap (d : VacuumData c L Ω β) (m n : ℤ) (x : V) :
    L m (L n x) =
      ((m : ℂ) - n) • L (m + n) x +
        (if m + n = 0 then ((c : ℂ) * ((m : ℂ) ^ 3 - m) / 12) • x else 0) +
      L n (L m x) := by
  have h := LinearMap.congr_fun (sub_eq_iff_eq_add.mp (d.rel m n)) x
  rw [show (c : ℂ) * ((m : ℂ) ^ 3 - m) / 12 = ((m : ℂ) ^ 3 - m) / 12 * c by ring]
  by_cases he : m + n = 0
  · simpa only [if_pos he, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.mul_apply] using h
  · simpa only [if_neg he, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Module.End.mul_apply] using h

/-- Moving a nonnegative mode through the remaining suffix. The hypothesis
on `eval` is needed only for the two shorter lists at each crossing. -/
theorem commute_eq (d : VacuumData c L Ω β) (depth : ℕ) (eval : List ℤ → ℚ)
    (heval : ∀ w : List ℤ, w.length ≤ depth → (eval w : ℂ) = β Ω (virWord L w Ω))
    (m : ℤ) (hm : 0 ≤ m) (before rest : List ℤ)
    (hlen : before.length + rest.length ≤ depth) :
    (commute c eval m before rest : ℂ) =
      β Ω (virWord L before (L m (virWord L rest Ω))) := by
  induction rest generalizing before with
  | nil => simp only [commute, Rat.cast_zero, virWord, Module.End.one_apply, d.kill m hm, map_zero]
  | cons n rest ih =>
      rw [List.length_cons] at hlen
      have hw := heval (before ++ (m + n) :: rest) (by
        rw [List.length_append, List.length_cons]
        exact hlen)
      have hc := heval (before ++ rest) (by rw [List.length_append]; omega)
      have hp := ih (before ++ [n]) (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
      rw [commute, Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
        Int.cast_sub, hw, hp]
      simp only [virWord_append, virWord, Module.End.mul_apply, Module.End.one_apply]
      rw [d.swap m n]
      by_cases he : m + n = 0
      · rw [if_pos he, if_pos he, Rat.cast_mul, hc]
        simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_intCast,
          Rat.cast_ofNat, virWord_append, Module.End.mul_apply, map_add, map_smul, smul_eq_mul]
      · simp only [if_neg he, Rat.cast_zero, map_add, map_smul, smul_eq_mul, map_zero]

/-- The finite-depth evaluator is exact once the budget covers the word.
This includes all insertions and words whose first mode is zero. -/
theorem vacuumMoment_go_eq (d : VacuumData c L Ω β) (depth : ℕ) (w : List ℤ)
    (hlen : w.length ≤ depth) :
    (vacuumMoment.go c depth w : ℂ) = β Ω (virWord L w Ω) := by
  induction depth generalizing w with
  | zero =>
      cases w with
      | nil => simp only [vacuumMoment.go, Rat.cast_one, virWord, Module.End.one_apply, d.normalized]
      | cons m w => simp at hlen
  | succ depth ih =>
      cases w with
      | nil => simp only [vacuumMoment.go, Rat.cast_one, virWord, Module.End.one_apply, d.normalized]
      | cons m w =>
          rw [vacuumMoment.go]
          by_cases hm : m < 0
          · have ha := d.adj (-m) Ω (virWord L w Ω)
            rw [d.kill _ (by omega), map_zero, LinearMap.zero_apply, neg_neg] at ha
            simpa only [if_pos hm, Rat.cast_zero, virWord, Module.End.mul_apply] using ha
          · rw [if_neg hm]
            have h : ([] : List ℤ).length + w.length ≤ depth := by
              rw [List.length_cons] at hlen
              rw [List.length_nil, zero_add]
              omega
            exact d.commute_eq depth (vacuumMoment.go c depth) ih m (le_of_not_gt hm) [] w h

theorem vacuumMoment_eq (d : VacuumData c L Ω β) (w : List ℤ) :
    (vacuumMoment c w : ℂ) = β Ω (virWord L w Ω) :=
  d.vacuumMoment_go_eq w.length w le_rfl

/-- Transposition gives the convention with the vacuum on the right.
The two identities do not require assuming symmetry of the ambient form. -/
theorem vacuumMoment_left_eq (d : VacuumData c L Ω β) (w : List ℤ) :
    (vacuumMoment c w : ℂ) = β (virWord L w Ω) Ω := by
  have dt : VacuumData c L Ω β.flip := {
    normalized := d.normalized
    kill := d.kill
    adj := by
      intro m x y
      change β y (L m x) = β (L (-m) y) x
      rw [d.adj (-m), neg_neg]
    rel := d.rel }
  exact dt.vacuumMoment_eq w

variable {q : ℕ}

/-- The two word indices remain in Atlas order. -/
theorem matrixElement_eq (d : VacuumData (centralCharge q) L Ω β)
    (u : Word) (I : List ℤ) (v : Word) :
    (matrixElement q u I v : ℂ) = β (wordVector L Ω u) (virWord L I (wordVector L Ω v)) := by
  simp only [matrixElement, d.vacuumMoment_eq, virWord_append, Module.End.mul_apply,
    wordVector, d.virWord_adjoint (ket u)]

theorem radial_eq (d : VacuumData (centralCharge q) L Ω β) (u v : Word) :
    (matrixElement q u [] v : ℂ) = β (wordVector L Ω u) (wordVector L Ω v) :=
  d.matrixElement_eq u [] v

theorem descendant_eq (d : VacuumData (centralCharge q) L Ω β) (u v : Word) (j : ℕ) :
    (matrixElement q u (List.replicate j (-1) ++ List.replicate j 1) v : ℂ) =
      β ((L 1 ^ j) (wordVector L Ω u)) ((L 1 ^ j) (wordVector L Ω v)) := by
  rw [d.matrixElement_eq, virWord_append, Module.End.mul_apply]
  have ha := d.virWord_adjoint (List.replicate j 1)
    (wordVector L Ω u) ((L 1 ^ j) (wordVector L Ω v))
  simpa only [List.reverse_replicate, List.map_replicate, virWord_replicate] using ha.symm

/-- The plane form at separation `i` has the exact finite factorial weights
of the locked statement, for arbitrary words and any cutoff `h`. -/
theorem planeEntry_eq (d : VacuumData (centralCharge q) L Ω β) (h : ℕ) (u v : Word) :
    (planeEntry q h u v : ℂ) = ∑ j ∈ Finset.range (h + 1),
      β ((L 1 ^ j) (wordVector L Ω u)) ((L 1 ^ j) (wordVector L Ω v)) /
        (j.factorial : ℂ) ^ 2 := by
  simp only [planeEntry, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    d.descendant_eq]

end VacuumData
end Atlas28
end
