import Atlas28.Residual

/-!
# A local radial sign test for the plane form and the last odd step

For a fixed length only the weights up to the target weight matter.
At that length the first possibly nonzero layer and its translation
are controlled by a single radial test in weight twice the length.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {q : ℕ}
    {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}

def RadialAt (B : InvariantForm W) (R : RealStructure W) (h p : ℕ) : Prop :=
  ∀ x ∈ wordSpan (Boundary.X W) h p, x ≠ 0 →
    (∀ j, j < p → ∀ y ∈ wordSpan (Boundary.X W) h j, B.form x y = 0) →
      0 < (-1 : ℝ)^p * (B.form x (R.rho x)).re

namespace Model
variable (A : Model q B R F)
local notation "X" => Boundary.X W
local notation "D" => W.L (-1)
local notation "E" => W.L 1

include A

/-- The strict earlier-step tests are retained by one application of L₁. -/
private theorem lower_layer {h p : ℕ} {x : V}
    (ho : ∀ j, j < p → ∀ y ∈ wordSpan X (h+1) j, B.form x y = 0) :
    ∀ j, j < p → ∀ y ∈ wordSpan X h j, B.form (E x) y = 0 := by
  intro j hj y hy
  rw [A.data.plane_data.adj']
  exact ho j hj _ (A.data.plane_data.up _ _ _ hy)

/-- The even top layer is entirely quasi-primary. -/
theorem even_top (p : ℕ) {x : V} (hx : x ∈ wordSpan X (2*(p+1)) (p+1))
    (ho : ∀ j, j < p+1 → ∀ y ∈ wordSpan X (2*(p+1)) j, B.form x y = 0) :
    E x = 0 := by
  rw [show 2*(p+1) = (2*p+1)+1 by omega] at hx ho
  exact A.repeated_step (by omega) (A.data.plane_data.down _ _ _ hx) (A.lower_layer ho)

/-- On the last layer of weight 2p+1 with p positive, L₋₁L₁ acts by 4p. -/
theorem odd_eigenvalue (p : ℕ) {x : V}
    (hx : x ∈ wordSpan X (2*(p+1)+1) (p+1))
    (ho : ∀ j, j < p+1 → ∀ y ∈ wordSpan X (2*(p+1)+1) j, B.form x y = 0) :
    D (E x) = ((4*((p+1 : ℕ) : ℝ) : ℝ) : ℂ) • x := by
  have hd := A.data.plane_data
  have hm := hd.down _ _ _ hx
  have he := A.even_top p hm (A.lower_layer ho)
  have hg : E x ∈ W.grading ((2*(p+1) : ℕ) : ℤ) := by
    rw [A.span] at hm
    exact F.le_grading (p+1) _ hm
  apply sub_eq_zero.mp
  refine A.odd_top p (Submodule.sub_mem _ (hd.up _ _ _ hm) (Submodule.smul_mem _ _ hx)) ?_ ?_
  · intro u hu
    rw [map_sub, LinearMap.sub_apply, hd.adj, A.lower_layer ho p (Nat.lt_succ_self _)
      _ (hd.down _ _ _ hu), map_smul, LinearMap.smul_apply,
      ho p (Nat.lt_succ_self _) u hu, smul_zero, sub_self]
  · rw [map_sub, L1_Lneg1_grading W hg, he, map_zero, zero_add, map_smul]
    push_cast
    rw [show (2 : ℂ) * (2 * (p + 1 : ℂ)) = 4 * (p + 1) by ring, sub_self]

theorem odd_of_even (p : ℕ) (hs : RadialAt B R (2*(p+1)) (p+1)) :
    RadialAt B R (2*(p+1)+1) (p+1) := by
  intro x hx hn ho
  have hne : E x ≠ 0 := fun he => hn (A.odd_top p hx (ho p (Nat.lt_succ_self p)) he)
  have hp := hs (E x) (A.data.plane_data.down _ _ _ hx) hne (A.lower_layer ho)
  rw [A.data.plane_data.realE, ← A.data.plane_data.adj, A.odd_eigenvalue p hx ho,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_left_comm] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- The plane step proof at h only requires radial signs of this same
length at weights up to h. Earlier-step nondegeneracy is unnecessary. -/
theorem at_of_radial (h p : ℕ) (hs : ∀ t ≤ h, RadialAt B R t p) :
    let G := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → G a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → G a b = 0) →
        0 < (-1 : ℝ)^p * (G a a).re) := by
  have sign : ∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) →
        pairing (planeEntry q h) a b = 0) →
      0 < (-1 : ℝ)^p * (pairing (planeEntry q h) a a).re := by
    intro a ha hn ho
    let x := realize X a
    have hx := realize_mem X ha
    have ne : x ≠ 0 := fun he => hn ((A.null_iff ha).mpr he)
    have hz : ∀ j, j < p → ∀ y ∈ wordSpan X h j, B.form x y = 0 := by
      intro j hj
      apply (A.data.toVacuumData.plane_test_iff A.data.translate h j a).mp
      intro b hb
      exact ho b fun w hw => ⟨(hb w hw).1, lt_of_le_of_lt (hb w hw).2 hj⟩
    have hd := A.data.plane_data
    rw [A.data.plane_pairing, hd.op_form, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_pos' ?_ ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    · intro j hj
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← hd.real_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        Complex.div_ofReal_re, ← mul_div_assoc]
      apply div_nonneg _ (sq_nonneg _)
      by_cases he : (E ^ j) x = 0
      · change 0 ≤ (-1 : ℝ)^p * (B.form ((E ^ j) x) (R.rho ((E ^ j) x))).re
        simp [he]
      exact (hs (h-j) (Nat.sub_le _ _) _ (hd.down_pow hle hx) he (hd.down_orth hle hz)).le
    · simpa only [Nat.factorial_zero, Nat.cast_one, one_pow, div_one, pow_zero,
        one_apply_eq_self] using hs h le_rfl x hx ne hz
  refine ⟨?_, sign⟩
  intro a ha ho
  by_contra hn
  have hp := sign a ha hn (fun b hb => ho b fun u hu => ⟨(hb u hu).1, (hb u hu).2.le⟩)
  rw [ho a ha, Complex.zero_re, mul_zero] at hp
  exact lt_irrefl _ hp

theorem through_odd_of_even (p h : ℕ) (hh : h ≤ 2*(p+1)+1)
    (hs : RadialAt B R (2*(p+1)) (p+1)) :
    let G := pairing (planeEntry q h)
    (∀ a : State, InStep h (p+1) a →
      (∀ b : State, InStep h (p+1) b → G a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h (p+1) a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p+1) → G a b = 0) →
        0 < (-1 : ℝ)^(p+1) * (G a a).re) := by
  apply A.at_of_radial
  intro t ht
  rcases lt_trichotomy t (2*(p+1)) with hlt|he|hgt
  · exact fun _ hx hn ho => (hn (A.repeated_step hlt hx ho)).elim
  · exact he.symm ▸ hs
  · rw [show t = 2*(p+1)+1 by omega]
    exact A.odd_of_even p hs

end Model
end Atlas28

#check @Atlas28.Model.odd_eigenvalue
#check @Atlas28.Model.at_of_radial
#check @Atlas28.Model.through_odd_of_even
#print axioms Atlas28.Model.odd_eigenvalue
#print axioms Atlas28.Model.at_of_radial
#print axioms Atlas28.Model.through_odd_of_even
