import Atlas28.Affine
import Atlas28.Bridge
import VOA.Core.GradedUnitarity

/-!
# The two connections to LeanVOA's graded unitarity

On the affine side the ambient sesquilinear layer theorem implies
the statement on weight-space subtypes, using invariance of the flag
under conjugation. On the Virasoro side the word span identifies those
subtypes with the Atlas filtration. The real structure in this file is
the upstream automorphism itself.
-/

noncomputable section

namespace Atlas28.Connection

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  (B : InvariantForm W) (R : RealStructure W) (F : GradedFlag W)

theorem hermitian (hconj : ∀ x y, B.form (R.rho x) (R.rho y) = (starRingEnd ℂ) (B.form x y))
    (hs : B.IsSymmetric) (hsq : ∀ x, R.rho (R.rho x) = x) :
    HermitianData (sesqForm B R) where
  symm x y := by
    change (starRingEnd ℂ) (B.form (R.rho x) y) = B.form (R.rho y) x
    rw [← hconj, hsq, hs x]
  add_right := sesqForm_add_right B R
  smul_right := sesqForm_smul_right B R

theorem finite (p : ℕ) (n : ℤ) : FiniteDimensional ℂ (F.piece p n) := by
  have := W.finrank n
  exact Submodule.finiteDimensional_of_le (F.le_grading p n)

theorem negative (p : ℕ) (n : ℤ) (hn : n < 0) : F.piece p n = ⊥ := by
  have h := F.le_grading p n
  rw [W.positivity n hn] at h
  exact le_bot_iff.mp h

theorem vacuum_eq (p : ℕ) : F.piece p 0 = F.piece 0 0 := by
  refine le_antisymm ?_ (F.mono 0 (Nat.zero_le p))
  rw [F.vacuum_zero, ← W.vacuum_grade]
  exact F.le_grading p 0

theorem vacuum_pos (hn : B.Normalized) (x : V) (hx : x ∈ F.piece 0 0) (hne : x ≠ 0) :
    0 < (sesqForm B R x x).re := by
  let v : W.grading 0 := ⟨x, F.le_grading 0 0 hx⟩
  let b := LiRadical.gradedForm B 0
  have hv : v ∈ F.layer 0 b 0 := by
    rw [GradedFlag.layer_zero]
    exact hx
  obtain ⟨r, hr, he⟩ := isPosOn_layer_zero_vacuum B R F b hn v hv
    (fun h => hne (congrArg Subtype.val h))
  change (-1 : ℂ)^0 * sesqForm B R x x = (r : ℂ) at he
  rw [pow_zero, one_mul] at he
  rwa [he, Complex.ofReal_re]

variable (hflag : ∀ p n, ∀ x ∈ F.piece p n, R.rho x ∈ F.piece p n)

section Affine

include hflag

theorem orth (i j : ℕ) (n l : ℤ) (hn : n ≠ l)
    (x : V) (hx : x ∈ F.piece i n) (y : V) (hy : y ∈ F.piece j l) :
    sesqForm B R x y = 0 :=
  B.orthogonal_of_ne hn (F.le_grading i n (hflag i n x hx)) (F.le_grading j l hy)

theorem nondegenerate (hsym : B.IsSymmetric) (n : ℤ)
    (hs : SeparatedAt (sesqForm B R) F.piece n) :
    LayerNondegenerate F n (LiRadical.gradedForm B n) := by
  intro p
  let b := (LiRadical.gradedForm B n).restrict (F.pieceIn p n)
  have href : b.IsRefl := fun x y he => (hsym y.val.val x.val.val).trans he
  apply href.nondegenerate_iff_separatingRight.mpr
  intro x ho
  apply Subtype.ext
  apply Subtype.ext
  refine hs p _ x.property ?_
  intro y hy
  have hy' := hflag p n y hy
  exact ho ⟨⟨R.rho y, F.le_grading p n hy'⟩, hy'⟩

theorem positive (H : HermitianData (sesqForm B R)) (n : ℤ)
    (hs : SignedAt H F.piece n) :
    LayerPositive F n (LiRadical.gradedForm B n) (gradedSesq B R n) := by
  intro p x hx hn
  have hmem : x.val ∈ layer H F.piece p n := by
    refine ⟨hx.1, ?_⟩
    intro i hi y hy
    have hy' := hflag i n y hy
    let w : W.grading n := ⟨R.rho y, F.le_grading i n hy'⟩
    have hw : w ∈ F.pieceLT p n := by
      cases p with
      | zero => omega
      | succ p => exact F.mono n (Nat.le_of_lt_succ hi) hy'
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) w hw
  exact hs.real_value hmem (fun he => hn (Subtype.ext he))

/-- The target is LeanVOA's own GradedUnitary at all integer weights. -/
theorem of_current (hsym : B.IsSymmetric)
    {m : ℕ} {M : Fin 3 → ℤ → Module.End ℂ V} {z : Fin 3 → Fin 3 → ℤ → ℂ}
    (C : CurrentData m F.piece (sesqForm B R) M z) : GradedUnitary B R F := by
  intro n
  have h := C.all_weights n
  exact ⟨nondegenerate B R F hflag hsym n h.1, positive B R F hflag C.herm n h.2⟩

end Affine

variable {q : ℕ}

/-- A normalized invariant form with its given real structure supplies
the exact Virasoro commutator and annihilation conventions. -/
theorem real_vacuum (hc : (centralCharge q : ℂ) = W.centralCharge) (hn : B.Normalized) :
    RealVacuum q W.L W.vacuum B.form R.rho where
  normalized := hn
  kill m hm := (W.creation W.conformalVector).2 (m+1) (by omega)
  adj := B.virasoro_adj
  rel m n := by
    rw [hc]
    exact W.L_virasoro m n
  translate := (W.creation W.conformalVector).2 (-1+1) (by omega)
  antilinear := R.antilinear
  vacuum := R.map_vacuum
  mode := R.rho_L

variable (hspan : ∀ h p : ℕ, wordSpan (wordVector W.L W.vacuum) h p = F.piece p h)

include hspan

theorem sign (hsym : B.IsSymmetric) {p : ℕ}
    (hp : ∀ (h i : ℕ), i ≤ p → IsPosOn (signedForm (gradedSesq B R h) i)
      (F.layer h (LiRadical.gradedForm B h) i)) :
    RadialSign (wordSpan (wordVector W.L W.vacuum)) B.form R.rho p := by
  intro h i hi x hx hn ho
  rw [hspan] at hx
  let z : W.grading h := ⟨x, F.le_grading i h hx⟩
  have hz : z ∈ F.layer h (LiRadical.gradedForm B h) i := by
    refine ⟨hx, ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change B.form (y : V) x = 0
    rw [hsym (y : V) x]
    cases i with
    | zero =>
      rw [GradedFlag.pieceLT_zero, Submodule.mem_bot] at hy
      rw [hy]
      exact map_zero _
    | succ i =>
      apply ho i (Nat.lt_succ_self _)
      rw [hspan]
      exact hy
  obtain ⟨r, hr, hrz⟩ := hp h i hi z hz (fun he => hn (congrArg Subtype.val he))
  change (-1 : ℂ)^i * B.form (R.rho x) x = (r : ℂ) at hrz
  rw [hsym (R.rho x) x] at hrz
  have he := congrArg Complex.re hrz
  rw [show (-1 : ℂ)^i = (((-1 : ℝ)^i : ℝ) : ℂ) by simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one],
      Complex.re_ofReal_mul, Complex.ofReal_re] at he
  exact he.symm ▸ hr

/-- The conclusion is exactly the pair of tests on Atlas representatives. -/
theorem of_graded_unitary (hc : (centralCharge q : ℂ) = W.centralCharge)
    (hn : B.Normalized) (hsym : B.IsSymmetric) (hg : GradedUnitary B R F) (h p : ℕ) :
    let B' := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B' a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B' a b = 0) →
      0 < (-1 : ℝ) ^ p * (B' a a).re) :=
  (real_vacuum B R hc hn).of_radial h p (sign B R F hspan hsym fun n i _ => (hg n).2 i)

end Atlas28.Connection
end

#check @Atlas28.Connection.of_current
#check @Atlas28.Connection.of_graded_unitary
#print axioms Atlas28.Connection.hermitian
#print axioms Atlas28.Connection.vacuum_pos
#print axioms Atlas28.Connection.of_current
#print axioms Atlas28.Connection.real_vacuum
#print axioms Atlas28.Connection.sign
#print axioms Atlas28.Connection.of_graded_unitary
