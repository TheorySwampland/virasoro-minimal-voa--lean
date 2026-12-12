import Atlas28.Boundary
import VOA.Examples.VirasoroLengthTwoBoundary

/-!
# LeanVOA's simple quotient and the Atlas words

This transport allows any filtration bound. It does not import the optional
length-two endpoint or the two-series transfer.
-/
noncomputable section

namespace Atlas28.Virasoro

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra VOA.VirModule VOA.VirSimple VOA.VirGoodFil
open VOA.VirGradedUnitarity VOA.VirQuotForm

abbrev Space (c : ℂ) := VirUniv c ⧸ maxIdealVir c

def words (c : ℂ) : Word → Space c :=
  wordVector (virasoroSimple c).L (virasoroSimple c).vacuum

theorem energy (w : Word) : energyVir w = weight w := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    rw [energyVir_cons, ih]
    simp only [weight, List.map_cons, List.sum_cons]

theorem words_eq (c : ℂ) (w : Word) :
    words c w = (maxIdealVir c).mkQ (negWordVir c w) := by
  unfold words
  induction w with
  | nil => rfl
  | cons n w ih =>
    rw [wordVector_cons, ih, negWordVir_cons, ← virasoroVOA_L_eq_Lop, mkQ_L,
      show -(2 + (n : ℤ)) = -(n : ℤ) - 2 by omega]

/-- The target-side commutator straightens every word, without invoking
linear independence in the universal or simple representation. -/
theorem span_eq (c : ℂ) (h p : ℕ) :
    wordSpan (words c) h p = goodFil c p (h : ℤ) :=
  Boundary.span_eq_image (virasoroSimple c) (maxIdealVir c).mkQ (negWordVir c)
    energyVir energy (words_eq c) h p

theorem real_vacuum {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) :
    RealVacuum q (virasoroSimple c).L (virasoroSimple c).vacuum (Bsimp c).form R.rho :=
  Connection.real_vacuum (Bsimp c) R hc (Bsimp_normalized c)

/-- The full homogeneous radial kernel agrees with vanishing in the quotient.
This equivalence does not use any graded positivity. -/
theorem null_iff {q h p : ℕ} {a : State} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (ha : InStep h p a) :
    NullAt q h a ↔ realize (words c) a = 0 := by
  refine Boundary.null_iff (virasoroSimple c) (virGradedFlag c) (span_eq c)
    (Bsimp c) R hc (Bsimp_normalized c) ha ?_
  intro x hx ho
  have hm := (LiRadical.mem_maxGradedIdeal_iff_grading
    (Bsimp_isFullyInvariant c) (Bsimp_normalized c) hx).mpr ho
  rw [← LiRadical.leftRadical_eq_maxGradedIdeal (Bsimp_isFullyInvariant c)
    (Bsimp_normalized c), Bsimp_leftRadical] at hm
  exact hm

/-- Transfer just the signed radial diagonal. The plane argument establishes
nondegeneracy on every step independently. -/
theorem sign {c : ℂ} {p : ℕ} (R : RealStructure (virasoroSimple c))
    (hp : ∀ (h i : ℕ), i ≤ p →
      IsPosOn (signedForm (gradedSesq (Bsimp c) R (h : ℤ)) i)
        ((virGradedFlag c).layer h (LiRadical.gradedForm (Bsimp c) h) i)) :
    RadialSign (wordSpan (words c)) (Bsimp c).form R.rho p :=
  Connection.sign (Bsimp c) R (virGradedFlag c) (span_eq c) (Bsimp_isSymmetric c) hp

theorem of_graded_unitary {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (hg : VirGradedUnitary c R) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) :=
  Connection.of_graded_unitary (Bsimp c) R (virGradedFlag c) (span_eq c)
    hc (Bsimp_normalized c) (Bsimp_isSymmetric c) hg h p

theorem central_eq (n : ℕ) : (centralCharge (2*n+1) : ℂ) = boundaryCharge n :=
  Boundary.charge n

end Atlas28.Virasoro
