/-
The span induction in joint_kernel adapts LeanVOA faedf8eb,
VOA/Examples/AffineSl2BelowCriticalNoWall.lean, lines 151–162.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
-/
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

/-- The nonnegative modes on a quotient have trivial joint positive
kernel in positive degree, by the homogeneous radical criterion. -/
theorem joint_kernel {U : Type*} [AddCommGroup U] [Module ℂ U]
    (S : ℤ → Submodule ℂ U) (π : U →ₗ[ℂ] V)
    (J : Fin 3 → ℤ → Module.End ℂ U) (M : Fin 3 → ℤ → Module.End ℂ V)
    (creation : ∀ {h : ℤ}, 0 < h → S h ≤ Submodule.span ℂ
      {x | ∃ (a : Fin 3) (m : ℕ) (y : U), 0 < m ∧
        y ∈ S (h-m) ∧ x = J a (-(m : ℤ)) y})
    (radical : ∀ {h : ℤ}, ∀ v ∈ S h, (∀ w ∈ S h, B.form (π v) (π w) = 0) → π v = 0)
    (intertwine : ∀ a n x, M a n (π x) = π (J a n x))
    (adj : ∀ a (n : ℤ) x y, B.form (M a n x) y = -B.form x (M a (-n) y))
    {h : ℤ} (hh : 0 < h) {x : V} (hx : x ∈ (S h).map π)
    (hkill : ∀ a (n : ℕ), 0 < n → M a n x = 0) : x = 0 := by
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  apply radical v hv
  intro y hy
  have hspan := creation hh hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, n, w, hn, _, rfl⟩ := hz
    rw [← intertwine]
    have he := adj a n (π v) (π w)
    rw [hkill a n hn, map_zero, LinearMap.zero_apply, eq_neg_iff_add_eq_zero, zero_add] at he
    exact he
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]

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

/-- The affine field identities in the upstream conventions suffice for
the induction. The bracket has an operator-valued central term, while
the two minus signs in compact conjugation and adjunction cancel. -/
theorem current_of_compact (hB : B.Normalized)
    (hconj : ∀ x y, B.form (R.rho x) (R.rho y) = (starRingEnd ℂ) (B.form x y))
    (hsym : B.IsSymmetric) (hsq : ∀ x, R.rho (R.rho x) = x)
    (m : ℕ) (M : Fin 3 → ℤ → Module.End ℂ V) (k : ℂ) (κ : Fin 3 → Fin 3 → ℂ)
    (law : ∀ a b (i j : ℤ), M a i * M b j - M b j * M a i =
      (∑ d, Lowest.fabc a b d • M d (i+j)) +
        if i+j = 0 then ((i : ℂ)*k*κ a b) • LinearMap.id else 0)
    (realMode : ∀ a (n : ℤ) x, R.rho (M a n x) = -M (Lowest.adjointColour a) n (R.rho x))
    (adj : ∀ a (n : ℤ) x y, B.form (M a n x) y = -B.form x (M a (-n) y))
    (shift : ∀ a (n : ℤ) p w, ∀ x ∈ F.piece p w,
      M a n x ∈ F.piece (p + if 0 ≤ n then 0 else 1) (w-n))
    (joint : ∀ p (h : ℕ), 0 < h → ∀ x ∈ F.piece p h,
      (∀ a (n : ℕ), 0 < n → M a n x = 0) → x = 0)
    (sugawara : ∀ p (t h : ℕ), t ≤ h → ∀ x ∈ F.piece p t, Lowest.contraction M h x =
      (2 / ((2 * m + 1 : ℕ) : ℂ) * t) • x + (-1 / 2 : ℂ) • Lowest.casimir M x)
    (socle : ∀ p (h : ℕ), 0 < h → ∀ x ∈ F.piece (p+1) h, x ∉ F.piece p h →
      ∀ c : ℂ, M 1 0 x = 0 → M 2 0 x = c • x →
      (∀ a (n : ℕ), 0 < n → M a n x ∈ F.piece p ((h : ℤ)-n)) →
      ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
        2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1)))
    (horizontal : ∀ p (h : ℕ), ∀ x ∈ F.piece (p+1) h,
      M 2 0 x ∈ F.piece p h ⊔ currentImages M F.piece p h) :
    CurrentData m F.piece (sesqForm B R) M (fun a b i => (i : ℂ)*k*κ a b) where
  herm := hermitian B R hconj hsym hsq
  finite := finite F
  mono _ _ n := F.mono n
  orth := orth B R F hflag
  neg := negative F
  zero_step := F.bot
  vacuum_eq := vacuum_eq F
  vacuum_pos := vacuum_pos B R F hB
  law := by
    intro a b i j x
    have he := LinearMap.congr_fun (law a b i j) x
    by_cases hz : i+j = 0 <;>
      simpa only [hz, ite_true, ite_false, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.zero_apply] using he
  central := by intro a b; simp
  adj a n x y := by
    rw [sesqForm_apply, sesqForm_apply, realMode, map_neg, LinearMap.neg_apply, adj, neg_neg]
  preserve a n hn p w x hx := by
    simpa only [ite_eq_left hn, add_zero] using shift a n p w x hx
  raise a n hn p w x hx := by
    have he : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
    simpa only [ite_eq_right he, sub_neg_eq_add] using shift a (-(n : ℤ)) p w x hx
  joint := joint
  sugawara := sugawara
  socle := socle
  horizontal_image := horizontal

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
    change ∀ y ∈ F.pieceLT i h, B.form (y : V) x = 0
    intro y hy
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

#check @Atlas28.Connection.joint_kernel
#check @Atlas28.Connection.current_of_compact
#check @Atlas28.Connection.of_current
#check @Atlas28.Connection.of_graded_unitary
#print VOA.GradedUnitary
#print VOA.GradedUnitaryAt
#print VOA.LayerNondegenerate
#print VOA.LayerPositive
#print VOA.GradedFlag.layer
#print VOA.IsPosOn
#print axioms VOA.isPosOn_layer_zero_vacuum
#print axioms Atlas28.Connection.hermitian
#print axioms Atlas28.Connection.joint_kernel
#print axioms Atlas28.Connection.vacuum_pos
#print axioms Atlas28.Connection.current_of_compact
#print axioms Atlas28.Connection.of_current
#print axioms Atlas28.Connection.real_vacuum
#print axioms Atlas28.Connection.sign
#print axioms Atlas28.Connection.of_graded_unitary
