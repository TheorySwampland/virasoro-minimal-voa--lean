import Atlas28.Bridge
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

/-- Use the upstream length-preserving insertion result. No order condition
on the input list is needed. -/
theorem word_mem (c : ℂ) (w : Word) :
    negWordVir c w ∈ virFil c w.length (energyVir w : ℤ) := by
  induction w with
  | nil =>
    exact Submodule.subset_span ⟨[], sortedWord_nil, rfl, le_rfl, rfl⟩
  | cons n w ih =>
    have hi := Lop_creation_virFil c (energyVir w) w.length n ih
    rw [show energyVir w + n + 2 = energyVir (n :: w) by rw [energyVir_cons]; omega] at hi
    exact hi

theorem span_eq (c : ℂ) (h p : ℕ) :
    wordSpan (words c) h p = goodFil c p (h : ℤ) := by
  apply le_antisymm
  · rw [wordSpan, Submodule.span_le]
    rintro x ⟨w, hw, hl, rfl⟩
    rw [words_eq]
    refine Submodule.mem_map.mpr ⟨negWordVir c w, ?_, rfl⟩
    have hv := word_mem c w
    rw [energy, hw] at hv
    exact virFil_mono c _ hl hv
  · rw [goodFil, virFil, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, _, he, hl, rfl⟩, rfl⟩
    rw [energy] at he
    exact Submodule.subset_span ⟨w, by exact_mod_cast he, hl, words_eq c w⟩

theorem real_vacuum {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) :
    RealVacuum q (virasoroSimple c).L (virasoroSimple c).vacuum (Bsimp c).form R.rho where
  normalized := Bsimp_normalized c
  kill m hm := ((virasoroSimple c).creation (virasoroSimple c).conformalVector).2
    (m+1) (by omega)
  adj := (Bsimp c).virasoro_adj
  rel m n := by
    rw [hc]
    exact (virasoroSimple c).L_virasoro m n
  translate := ((virasoroSimple c).creation (virasoroSimple c).conformalVector).2
    (-1+1) (by omega)
  antilinear := R.antilinear
  vacuum := R.map_vacuum
  mode := R.rho_L

/-- The full homogeneous radial kernel agrees with vanishing in the quotient.
This equivalence does not use any graded positivity. -/
theorem null_iff {q h p : ℕ} {a : State} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (ha : InStep h p a) :
    NullAt q h a ↔ realize (words c) a = 0 := by
  have d := real_vacuum hc R
  refine nullAt_iff_realize_eq_zero (words c) (Bsimp c).form R.rho R.antilinear
    d.fix_word d.toVacuumData.radial_eq ha ?_
  rw [span_eq, goodFil_eq_grading_of_le c (le_refl h)]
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
    RadialSign (wordSpan (words c)) (Bsimp c).form R.rho p := by
  intro h i hi x hx hn ho
  rw [span_eq] at hx
  let z : (virasoroSimple c).grading h := ⟨x, goodFil_le_grading c i _ hx⟩
  have hz : z ∈ (virGradedFlag c).layer h (LiRadical.gradedForm (Bsimp c) h) i := by
    refine ⟨hx, ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change (Bsimp c).form (y : Space c) x = 0
    rw [Bsimp_isSymmetric c (y : Space c) x]
    cases i with
    | zero =>
      rw [GradedFlag.pieceLT_zero, Submodule.mem_bot] at hy
      rw [hy]
      exact map_zero _
    | succ i =>
      apply ho i (Nat.lt_succ_self _)
      rw [span_eq]
      exact hy
  obtain ⟨r, hr, hrz⟩ := hp h i hi z hz (fun he => hn (congrArg Subtype.val he))
  change (-1 : ℂ)^i * (Bsimp c).form (R.rho x) x = (r : ℂ) at hrz
  rw [Bsimp_isSymmetric c (R.rho x) x] at hrz
  have he := congrArg Complex.re hrz
  rw [show (-1 : ℂ)^i = (((-1 : ℝ)^i : ℝ) : ℂ) by simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one],
      Complex.re_ofReal_mul, Complex.ofReal_re] at he
  exact he.symm ▸ hr

theorem of_graded_unitary {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) (hg : VirGradedUnitary c R) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) :=
  (real_vacuum hc R).of_radial h p (sign R fun n i _ => (hg n).2 i)

theorem central_eq (n : ℕ) : (centralCharge (2*n+1) : ℂ) = boundaryCharge n := by
  unfold boundaryCharge
  congr 1
  unfold centralCharge boundaryMinimalCentralCharge
  push_cast
  have hn : (2*(n : ℚ)+1) ≠ 0 := by positivity
  field_simp [hn]
  ring

end Atlas28.Virasoro
