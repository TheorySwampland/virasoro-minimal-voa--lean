import Atlas28.Boundary
import Atlas28.Descent
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Comparing the homogeneous Atlas quotient with a VOA weight space

The linear equivalence carries every word class to its mode vector, each
step and its strict predecessor to the corresponding upstream submodule,
and coefficient conjugation to the given real structure. Both the radial
and the plane pairings are checked on arbitrary complex classes. Only
separation in the entire homogeneous grade is required.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra
open Descent

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

structure Model (q : ℕ) (B : InvariantForm W) (R : RealStructure W) (F : GradedFlag W) : Prop where
  charge : (centralCharge q : ℂ) = W.centralCharge
  normalized : B.Normalized
  span : ∀ h p : ℕ, wordSpan (Boundary.X W) h p = F.piece p h
  separates : ∀ h : ℕ, ∀ x ∈ W.grading h, (∀ y ∈ W.grading h, B.form x y = 0) → x = 0

namespace Model
variable {q : ℕ} {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}
  (A : Model q B R F)

theorem step_of_weight {h : ℕ} (a : Weight h) : InStep h h a.val := by
  intro u hu
  have hw := homogeneous a u hu
  exact ⟨hw, (length_le_weight u).trans_eq hw⟩

include A

theorem data : RealVacuum q W.L W.vacuum B.form R.rho :=
  Connection.real_vacuum B R A.charge A.normalized

theorem null_iff {h p : ℕ} {a : State} (ha : InStep h p a) :
    NullAt q h a ↔ realize (Boundary.X W) a = 0 :=
  Boundary.null_iff W F A.span B R A.charge A.normalized ha (A.separates h)

theorem full_mem {h : ℕ} (a : Weight h) :
    realize (Boundary.X W) a.val ∈ W.grading h := by
  rw [← Boundary.whole_grade W F A.span]
  exact realize_mem _ (step_of_weight a)

def eval (A : Model q B R F) (h : ℕ) : Weight h →ₗ[ℂ] W.grading h :=
  ((realize (Boundary.X W)).comp (Weight h).subtype).codRestrict _ A.full_mem

theorem eval_surjective (h : ℕ) : Function.Surjective (A.eval h) := by
  intro x
  have hx : x.val ∈ wordSpan (Boundary.X W) h h :=
    (Boundary.whole_grade W F A.span h).ge x.property
  obtain ⟨a, ha, he⟩ := (realize_range _ _ _ _).mp hx
  exact ⟨⟨a,weighted ha⟩, Subtype.ext he⟩

theorem eval_kernel (h : ℕ) : LinearMap.ker (A.eval h) = kernel q h := by
  ext a
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact (A.null_iff (step_of_weight a)).symm

def equiv (A : Model q B R F) (h : ℕ) : Simple q h ≃ₗ[ℂ] W.grading h :=
  (Submodule.quotEquivOfEq _ _ (A.eval_kernel h).symm).trans
    ((A.eval h).quotKerEquivOfSurjective (A.eval_surjective h))

theorem equiv_project {h : ℕ} (a : Weight h) :
    (A.equiv h (project q a)).val = realize (Boundary.X W) a.val := rfl

theorem equiv_word (w : Word) :
    (A.equiv (weight w) (word q w)).val = Boundary.X W w := by
  rw [word, A.equiv_project]
  exact realize_single _ w

theorem equiv_step (h p : ℕ) :
    (step q h p).map (A.equiv h).toLinearMap = F.pieceIn p h := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hval⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_step.mp hv
    rw [← hval]
    change (A.equiv h (project q a)).val ∈ F.piece p h
    rw [A.equiv_project, ← A.span]
    exact realize_mem _ ha
  · intro hx
    change x.val ∈ F.piece p h at hx
    rw [← A.span] at hx
    obtain ⟨a, ha, he⟩ := (realize_range _ _ _ _).mp hx
    let y : Weight h := ⟨a, weighted ha⟩
    exact Submodule.mem_map.mpr ⟨project q y, mem_step.mpr ⟨y,ha,rfl⟩, Subtype.ext he⟩

theorem equiv_earlier (h p : ℕ) :
    (earlier q h p).map (A.equiv h).toLinearMap = F.pieceLT p h := by
  cases p with
  | zero =>
    have hz : earlier q h 0 = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
      have he : a.val = 0 := by
        by_contra hne
        obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hl : weight w = h ∧ w.length < 0 := (Finsupp.mem_supported ℂ a.val).mp ha hw
        exact Nat.not_lt_zero _ hl.2
      rw [show a = 0 from Subtype.ext he, map_zero]
      exact Submodule.zero_mem _
    rw [hz, Submodule.map_bot, GradedFlag.pieceLT_zero]
  | succ p =>
    rw [GradedFlag.pieceLT_succ, ← A.equiv_step]
    simp only [earlier, step, Nat.lt_succ_iff]

theorem realize_bar (a : State) :
    realize (Boundary.X W) (bar a) = R.rho (realize (Boundary.X W) a) := by
  simp only [realize_apply, Finsupp.sum, bar_support, bar_apply, map_sum, R.antilinear,
    starRingEnd_apply, Boundary.X, A.data.fix_word]

theorem equiv_conj (h : ℕ) (x : Simple q h) :
    (A.equiv h (rho x)).val = R.rho (A.equiv h x).val := by
  have hx := mk_rep x
  rw [← hx, rho_mk, A.equiv_project, A.equiv_project]
  exact A.realize_bar _

/-- The upstream data permit a parity factor. On the entire grade of
this word-generated model, the actual square is the identity. -/
theorem rho_square (h : ℕ) (x : W.grading h) : R.rho (R.rho x.val) = x.val := by
  obtain ⟨y, rfl⟩ := (A.equiv h).surjective x
  rw [← A.equiv_conj, ← A.equiv_conj, rho_involutive]

/-- Two choices of upstream real structure give identical actions on
this homogeneous component. This compares the finite and full transfers. -/
theorem rho_unique (R' : RealStructure W) (h : ℕ) (x : W.grading h) :
    R.rho x.val = R'.rho x.val := by
  have A' : Model q B R' F := ⟨A.charge, A.normalized, A.span, A.separates⟩
  obtain ⟨a, rfl⟩ := A.eval_surjective h x
  change R.rho (realize (Boundary.X W) a.val) = R'.rho (realize (Boundary.X W) a.val)
  rw [← A.realize_bar, ← A'.realize_bar]

theorem equiv_radial (h : ℕ) (x y : Simple q h) :
    form (radial q) x y = B.form (A.equiv h x).val (R.rho (A.equiv h y).val) := by
  have hx : (A.equiv h x).val = realize (Boundary.X W) (rep x).val := by
    simpa only [mk_rep] using A.equiv_project (rep x)
  have hy : (A.equiv h y).val = realize (Boundary.X W) (rep y).val := by
    simpa only [mk_rep] using A.equiv_project (rep y)
  rw [hx, hy]
  exact A.data.radial_pairing _ _

theorem equiv_plane (h : ℕ) (x y : Simple q h) :
    form (planeEntry q h) x y =
      B.form (planeOp (W.L (-1)) (W.L 1) h (A.equiv h x).val) (R.rho (A.equiv h y).val) := by
  have hx : (A.equiv h x).val = realize (Boundary.X W) (rep x).val := by
    simpa only [mk_rep] using A.equiv_project (rep x)
  have hy : (A.equiv h y).val = realize (Boundary.X W) (rep y).val := by
    simpa only [mk_rep] using A.equiv_project (rep y)
  rw [hx, hy]
  exact A.data.plane_pairing h (rep x).val (rep y).val

/-- Compose the two arrows without a graded-unitarity hypothesis on
either algebra. The input is the current system and the transfer theorem
from that system's own form, conjugation and flag to the chosen model. -/
theorem from_current {U : Type*} [AddCommGroup U] [Module ℂ U]
    {W₀ : VertexOperatorAlgebra U} {B₀ : InvariantForm W₀} {R₀ : RealStructure W₀}
    {F₀ : GradedFlag W₀} {M : Fin 3 → ℤ → Module.End ℂ U} {m : ℕ}
    {z : Fin 3 → Fin 3 → ℤ → ℂ}
    (stable : ∀ p n, ∀ x ∈ F₀.piece p n, R₀.rho x ∈ F₀.piece p n)
    (symm₀ : B₀.IsSymmetric) (C : CurrentData m F₀.piece (sesqForm B₀ R₀) M z)
    (transfer : GradedUnitary B₀ R₀ F₀ → GradedUnitary B R F)
    (symm : B.IsSymmetric) (h p : ℕ) :
    let P := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → P a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → P a b = 0) →
      0 < (-1 : ℝ) ^ p * (P a a).re) :=
  Connection.of_graded_unitary B R F A.span A.charge A.normalized symm
    (transfer (Connection.of_current B₀ R₀ F₀ stable symm₀ C)) h p

end Model
end Atlas28
end

#check @Atlas28.Model.equiv
#check @Atlas28.Model.equiv_step
#check @Atlas28.Model.equiv_earlier
#check @Atlas28.Model.equiv_conj
#check @Atlas28.Model.equiv_plane
#check @Atlas28.Model.rho_unique
#check @Atlas28.Model.from_current
#print Atlas28.Model
#print axioms Atlas28.Model.from_current
#print axioms Atlas28.Model.equiv
#print axioms Atlas28.Model.equiv_word
#print axioms Atlas28.Model.equiv_step
#print axioms Atlas28.Model.equiv_earlier
#print axioms Atlas28.Model.equiv_radial
#print axioms Atlas28.Model.equiv_plane
#print axioms Atlas28.Model.equiv_conj
#print axioms Atlas28.Model.rho_square
#print axioms Atlas28.Model.rho_unique
