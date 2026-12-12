import Atlas28.Quasi
import Atlas28.Virasoro

/-!
# Exact equivalence with the untruncated upstream predicate

Recover positive real diagonals from the original sign of the real part
using the Hermitian radial pairing on the same quotient. The upstream
form is conjugate linear in the first slot. Its value on the diagonal
agrees by symmetry of the underlying bilinear form.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section

namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

namespace Model

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {q : ℕ}
    {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}
    (A : Model q B R F)

include A

theorem diagonal_real (h : ℕ) (x : W.grading h) :
    B.form x.val (R.rho x.val) = ((B.form x.val (R.rho x.val)).re : ℂ) := by
  obtain ⟨a, rfl⟩ := (A.equiv h).surjective x
  rw [← A.equiv_radial]
  exact (Complex.conj_eq_iff_re.mp ((Descent.radial_descends q h).hermitian a a)).symm

theorem of_sign_nat (hsym : B.IsSymmetric)
    (hs : ∀ p, RadialSign (wordSpan (Boundary.X W)) B.form R.rho p) (h : ℕ) :
    GradedUnitaryAt F h (LiRadical.gradedForm B h) (gradedSesq B R h) := by
  have tested (p : ℕ) (x : W.grading h) (hx : x ∈ F.pieceIn p h) (hne : x ≠ 0)
      (ho : ∀ j, j < p → ∀ y ∈ F.piece j h, B.form y x.val = 0) :
      0 < (-1 : ℝ)^p * (B.form x.val (R.rho x.val)).re := by
    apply hs p h p le_rfl x.val _ (fun he => hne (Subtype.ext he))
    · intro j hj y hy
      rw [A.span] at hy
      rw [hsym]
      exact ho j hj y hy
    · rw [A.span]
      exact hx
  constructor
  · intro p
    let b := (LiRadical.gradedForm B h).restrict (F.pieceIn p h)
    have href : b.IsRefl := fun x y he => (hsym y.val.val x.val.val).trans he
    apply href.nondegenerate_iff_separatingRight.mpr
    intro x ho
    apply Subtype.ext
    change x.val = 0
    by_contra hne
    have hv : ∀ y ∈ F.piece p h, B.form y x.val.val = 0 :=
      fun y hy => ho ⟨⟨y, F.le_grading p h hy⟩, hy⟩
    have hp := tested p x.val x.property hne fun j hj y hy =>
      hv y (F.mono h hj.le hy)
    have hm : x.val.val ∈ wordSpan (Boundary.X W) h p := by rw [A.span]; exact x.property
    have hr := A.data.plane_data.stable h p _ hm
    change R.rho x.val.val ∈ wordSpan (Boundary.X W) h p at hr
    rw [A.span] at hr
    rw [hsym, hv _ hr, Complex.zero_re, mul_zero] at hp
    exact lt_irrefl _ hp
  · intro p x hx hne
    have ho : ∀ j, j < p → ∀ y ∈ F.piece j h, B.form y x.val = 0 := by
      intro j hj y hy
      let z : W.grading h := ⟨y, F.le_grading j h hy⟩
      have hz : z ∈ F.pieceLT p h := by
        cases p with
        | zero => omega
        | succ p => exact F.mono h (Nat.le_of_lt_succ hj) hy
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) z hz
    refine ⟨_, tested p x hx.1 hne ho, ?_⟩
    change (-1 : ℂ)^p * B.form (R.rho x.val) x.val =
      (((-1 : ℝ)^p * (B.form x.val (R.rho x.val)).re : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      ← A.diagonal_real, hsym (R.rho x.val)]

theorem graded_iff (hsym : B.IsSymmetric) :
    GradedUnitary B R F ↔
    ∀ h p : ℕ, let G := pairing (planeEntry q h)
      (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → G a b = 0) → NullAt q h a) ∧
      (∀ a : State, InStep h p a → ¬ NullAt q h a →
        (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → G a b = 0) →
        0 < (-1 : ℝ)^p * (G a a).re) := by
  constructor
  · exact Connection.of_graded_unitary B R F A.span A.charge A.normalized hsym
  · intro hg n
    cases n with
    | ofNat h =>
      exact A.of_sign_nat hsym
        (fun p => A.sign_of_primary ((A.primary_iff p).mpr (fun i j _ => hg i j))) h
    | negSucc k =>
      have hz : ∀ x : W.grading (Int.negSucc k), x = 0 := by
        rintro ⟨x, h⟩
        rw [W.positivity _ (by omega), Submodule.mem_bot] at h
        exact Subtype.ext h
      constructor
      · intro p
        let b := (LiRadical.gradedForm B (Int.negSucc k)).restrict (F.pieceIn p _)
        have href : b.IsRefl := fun x y he => (hsym y.val.val x.val.val).trans he
        apply href.nondegenerate_iff_separatingRight.mpr
        exact fun x _ => Subtype.ext (hz x.val)
      · exact fun _ x _ hx => (hx (hz x)).elim

end Model

namespace Virasoro

open VOA.VirGradedUnitarity VOA.VirSimple VOA.VirQuotForm

/-- No upper bound on the weights or steps in either direction. -/
theorem unitarity_iff {q : ℕ} {c : ℂ} (hc : (centralCharge q : ℂ) = c)
    (R : RealStructure (virasoroSimple c)) :
    VirGradedUnitary c R ↔
    ∀ h p : ℕ, let G := pairing (planeEntry q h)
      (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → G a b = 0) → NullAt q h a) ∧
      (∀ a : State, InStep h p a → ¬ NullAt q h a →
        (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → G a b = 0) →
        0 < (-1 : ℝ)^p * (G a a).re) :=
  (model hc R).graded_iff (Bsimp_isSymmetric c)

end Virasoro
end Atlas28

#check @Atlas28.Virasoro.unitarity_iff
#print axioms Atlas28.Model.diagonal_real
#print axioms Atlas28.Model.of_sign_nat
#print axioms Atlas28.Model.graded_iff
#print axioms Atlas28.Virasoro.unitarity_iff
