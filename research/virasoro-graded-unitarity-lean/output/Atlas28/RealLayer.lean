import Atlas28.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Passing from fixed quasi-primary vectors to the complex layer

Use x + ρx and i (x - ρx). Their signed norms add to four times
the signed norm of x. Both vectors satisfy all the earlier-step
tests, including when the current step has lost dimension.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28.Model
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {q : ℕ}
    {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}
    (A : Model q B R F)
local notation "X" => Boundary.X W

include A

theorem swapped_star (h : ℕ) (x y : W.grading h) :
    star (B.form x.val (R.rho y.val)) = B.form y.val (R.rho x.val) := by
  obtain ⟨a, rfl⟩ := (A.equiv h).surjective x
  obtain ⟨b, rfl⟩ := (A.equiv h).surjective y
  rw [← A.equiv_radial, ← A.equiv_radial]
  exact (Descent.radial_descends q h).hermitian a b

theorem real_sign (sym : B.IsSymmetric) (h p : ℕ)
    (real : ∀ v ∈ wordSpan X h p, v ≠ 0 →
      (∀ j, j < p → ∀ y ∈ wordSpan X h j, B.form v y = 0) →
      W.L 1 v = 0 → R.rho v = v → 0 < (-1 : ℝ)^p * (B.form v v).re)
    (x : V) (hx : x ∈ wordSpan X h p) (hn : x ≠ 0)
    (ho : ∀ j, j < p → ∀ y ∈ wordSpan X h j, B.form x y = 0)
    (he : W.L 1 x = 0) :
    0 < (-1 : ℝ)^p * (B.form x (R.rho x)).re := by
  have grade : ∀ j, wordSpan X h j ≤ W.grading h := by
    intro j
    rw [A.span]
    exact F.le_grading j h
  have hsq : R.rho (R.rho x) = x := A.rho_square h ⟨x, grade p hx⟩
  have hm := A.data.plane_data.stable h p x hx
  have hc : ∀ j, j < p → ∀ y ∈ wordSpan X h j, B.form (R.rho x) y = 0 := by
    intro j hj y hy
    have hs : star (B.form x (R.rho y)) = B.form y (R.rho x) :=
      A.swapped_star h ⟨x, grade p hx⟩ ⟨y, grade j hy⟩
    rw [sym, ← hs, ho j hj _ (A.data.plane_data.stable h j _ hy), star_zero]
  have hce : W.L 1 (R.rho x) = 0 := by rw [← R.rho_L, he, map_zero]
  let u := x + R.rho x
  let v := Complex.I • (x - R.rho x)
  have hu : u ≠ 0 → 0 < (-1 : ℝ)^p * (B.form u u).re := by
    intro hne
    refine real u (Submodule.add_mem _ hx hm) hne ?_ ?_ ?_
    · intro j hj y hy
      simp only [u, map_add, LinearMap.add_apply, ho j hj y hy, hc j hj y hy, add_zero]
    · simp only [u, map_add, he, hce, zero_add]
    · simp only [u, map_add, hsq, add_comm]
  have hv : v ≠ 0 → 0 < (-1 : ℝ)^p * (B.form v v).re := by
    intro hne
    refine real v (Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hm)) hne ?_ ?_ ?_
    · intro j hj y hy
      simp only [v, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
        ho j hj y hy, hc j hj y hy, sub_self, smul_zero]
    · simp only [v, map_smul, map_sub, he, hce, sub_self, smul_zero]
    · dsimp only [v]
      rw [R.antilinear, map_sub, hsq, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hsum : B.form u u + B.form v v = 4 * B.form x (R.rho x) := by
    simp only [u, v, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
      map_add, LinearMap.add_apply, smul_eq_mul, sym (R.rho x) x]
    linear_combination
      (B.form x x - B.form x (R.rho x) - (B.form x (R.rho x) - B.form (R.rho x) (R.rho x))) *
        Complex.I_sq
  have hplus : 0 < (-1 : ℝ)^p * (B.form u u).re + (-1 : ℝ)^p * (B.form v v).re := by
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv0
        have hd := (smul_eq_zero.mp hv0).resolve_left Complex.I_ne_zero
        have eq := sub_eq_zero.mp hd
        apply hn
        have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact (congrArg (x + ·) eq).trans hu0
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      simpa [hu0] using hv hv0
    · by_cases hv0 : v = 0
      · simpa [hv0] using hu hu0
      exact add_pos (hu hu0) (hv hv0)
  rw [← mul_add, ← Complex.add_re, hsum,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_left_comm] at hplus
  exact pos_of_mul_pos_right hplus (by norm_num)

end Atlas28.Model

#check @Atlas28.Model.real_sign
#print axioms Atlas28.Model.swapped_star
#print axioms Atlas28.Model.real_sign
