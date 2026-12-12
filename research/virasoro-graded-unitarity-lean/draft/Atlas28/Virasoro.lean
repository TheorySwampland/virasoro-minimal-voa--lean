import Atlas28.Realization
import VOA.Examples.VirasoroGradedUnitarity

/-!
# LeanVOA's simple quotient and the Atlas words

This transport allows any filtration bound. It does not import the optional
length-two endpoint or the two-series transfer.
-/
set_option maxSynthPendingDepth 3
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

/-- Li's levelwise radical theorem applies on the actual simple space. -/
theorem separates (c : ℂ) (h : ℕ) :
    ∀ x ∈ (virasoroSimple c).grading h,
      (∀ y ∈ (virasoroSimple c).grading h, (Bsimp c).form x y = 0) → x = 0 := by
  intro x hx ho
  have hm := (LiRadical.mem_maxGradedIdeal_iff_grading
    (Bsimp_isFullyInvariant c) (Bsimp_normalized c) hx).mpr ho
  rw [← LiRadical.leftRadical_eq_maxGradedIdeal (Bsimp_isFullyInvariant c)
    (Bsimp_normalized c), Bsimp_leftRadical] at hm
  exact hm

theorem model {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) :
    Atlas28.Model q (Bsimp c) R (virGradedFlag c) :=
  ⟨hc, Bsimp_normalized c, span_eq c, separates c⟩

/-- The comparison at each weight does not require graded positivity. -/
def quotientEquiv {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (h : ℕ) :
    Descent.Simple q h ≃ₗ[ℂ] (virasoroSimple c).grading h :=
  (model hc R).equiv h

theorem quotient_step {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (h p : ℕ) :
    (Descent.step q h p).map (quotientEquiv hc R h).toLinearMap =
      (virGradedFlag c).pieceIn p h :=
  (model hc R).equiv_step h p

theorem quotient_earlier {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (h p : ℕ) :
    (Descent.earlier q h p).map (quotientEquiv hc R h).toLinearMap =
      (virGradedFlag c).pieceLT p h :=
  (model hc R).equiv_earlier h p

theorem quotient_conj {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (h : ℕ) (x : Descent.Simple q h) :
    (quotientEquiv hc R h (Descent.rho x)).val = R.rho (quotientEquiv hc R h x).val :=
  (model hc R).equiv_conj h x

theorem quotient_plane {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (h : ℕ) (x y : Descent.Simple q h) :
    Descent.form (planeEntry q h) x y =
      (Bsimp c).form
        (planeOp ((virasoroSimple c).L (-1)) ((virasoroSimple c).L 1) h
          (quotientEquiv hc R h x).val) (R.rho (quotientEquiv hc R h y).val) :=
  (model hc R).equiv_plane h x y

theorem null_iff {q h p : ℕ} {a : State} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (ha : InStep h p a) :
    NullAt q h a ↔ realize (words c) a = 0 :=
  (model hc R).null_iff ha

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

end Atlas28.Virasoro

#check @Atlas28.Virasoro.quotientEquiv
#check @Atlas28.Virasoro.quotient_step
#check @Atlas28.Virasoro.quotient_earlier
#check @Atlas28.Virasoro.quotient_conj
#check @Atlas28.Virasoro.quotient_plane
#check @Atlas28.Virasoro.of_graded_unitary
#print axioms Atlas28.Virasoro.words_eq
#print axioms Atlas28.Virasoro.span_eq
#print axioms Atlas28.Virasoro.separates
#print axioms Atlas28.Virasoro.quotientEquiv
#print axioms Atlas28.Virasoro.quotient_step
#print axioms Atlas28.Virasoro.quotient_earlier
#print axioms Atlas28.Virasoro.quotient_conj
#print axioms Atlas28.Virasoro.quotient_plane
#print axioms Atlas28.Virasoro.null_iff
#print axioms Atlas28.Virasoro.of_graded_unitary
