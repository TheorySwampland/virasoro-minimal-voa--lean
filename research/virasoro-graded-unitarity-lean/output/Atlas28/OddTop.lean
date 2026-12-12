import Atlas28.Quasi

/-!
# The top odd layer has no quasi-primary vector

Modulo earlier words there is only one sorted word of weight 2p+1 and
length p. It is 1/p times the derivative of the word of p stress tensors.
The argument uses only spanning, including when the top symbol is zero.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

namespace Boundary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (W : VertexOperatorAlgebra V)

theorem weight_zeros (r : ℕ) : weight (List.replicate r 0) = 2*r := by
  induction r with
  | zero => simp [weight]
  | succ r ih => rw [List.replicate_succ, energy_cons, ih]; omega

theorem zeros_of_minimal (w : Word) (h : weight w = 2 * w.length) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    rw [energy_cons, List.length_cons] at h
    have := twice_length_le_weight w
    have hn : n = 0 := by omega
    rw [List.length_cons, List.replicate_succ, hn]
    exact congrArg (List.cons 0) (ih (by omega))

theorem sorted_odd_top {p : ℕ} {w : Word}
    (hs : w.Pairwise (· ≥ ·)) (he : weight w = 2*(p+1)+1) (hl : w.length = p+1) :
    w = 1 :: List.replicate p 0 := by
  cases w with
  | nil => simp at hl
  | cons n w =>
    rw [energy_cons] at he
    rw [List.length_cons] at hl
    have hw : w.length = p := by omega
    have := twice_length_le_weight w
    by_cases hn : n = 0
    · have hz : w = List.replicate p 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨hw, ?_⟩
        intro b hb
        have := (List.pairwise_cons.mp hs).1 b hb
        omega
      rw [hz, weight_zeros] at he
      omega
    have hn1 : n = 1 := by omega
    have hz := zeros_of_minimal w (by omega)
    rw [hw] at hz
    rw [hz, hn1]

theorem stress_derivative (w : Word) :
    W.L (-1) (X W (0 :: w)) = X W (1 :: w) + W.L (-2) (W.L (-1) (X W w)) := by
  have he := W.L_virasoro (-1) (-2)
  rw [LieRing.of_associative_ring_bracket, ite_eq_right (by omega), add_zero] at he
  have hv := LinearMap.congr_fun (sub_eq_iff_eq_add.mp he) (X W w)
  norm_num [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp] at hv
  exact hv

/-- An identity against any linear test annihilating the preceding step. -/
theorem top_derivative (hD : W.L (-1) W.vacuum = 0) (p : ℕ) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ w : Word, weight w = 2*(p+1)+1 → w.length ≤ p → f (X W w) = 0) :
    f (W.L (-1) (X W (List.replicate (p+1) 0))) =
      ((p+1 : ℕ) : ℂ) * f (X W (1 :: List.replicate p 0)) := by
  induction p generalizing f with
  | zero =>
    rw [List.replicate_succ, stress_derivative]
    have he : W.L (-1) (X W (List.replicate 0 0)) = 0 := hD
    rw [he, map_zero, add_zero, Nat.cast_one, one_mul]
  | succ p ih =>
    let g := f.comp (W.L (-2))
    have gc (v : Word) : g (X W v) = f (X W (0 :: v)) := rfl
    have hh := ih g (by
      intro w he hl
      rw [gc]
      exact hf (0::w) (by rw [energy_cons]; omega) (by rw [List.length_cons]; omega))
    let z := List.replicate p 0
    have hv : g (X W (1::z)) = f (X W (1::0::z)) := by
      rw [gc, swap, map_add, map_smul, hf ((0+1+2)::z) ?_ ?_, smul_zero, add_zero]
      · rw [energy_cons, weight_zeros]; omega
      · simp [z]
    rw [List.replicate_succ (n := p+1), stress_derivative, map_add]
    change _ + g (W.L (-1) (X W (List.replicate (p+1) 0))) = _
    rw [hh, hv]
    simp only [List.replicate_succ, z, Nat.cast_add, Nat.cast_one]
    ring

end Boundary

namespace Model
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {q : ℕ}
    {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}
    (A : Model q B R F)

include A

theorem odd_top (p : ℕ) {x : V} (hx : x ∈ wordSpan (Boundary.X W) (2*(p+1)+1) (p+1))
    (ho : ∀ y ∈ wordSpan (Boundary.X W) (2*(p+1)+1) p, B.form x y = 0)
    (he : W.L 1 x = 0) : x = 0 := by
  have hf : ∀ w : Word, weight w = 2*(p+1)+1 → w.length ≤ p → B.form x (Boundary.X W w) = 0 :=
    fun w hw hl => ho _ (Submodule.subset_span ⟨w, hw, hl, rfl⟩)
  have hd := Boundary.top_derivative W A.data.translate p (B.form x) hf
  rw [← A.data.plane_data.adj', he, map_zero, LinearMap.zero_apply] at hd
  have hz := (mul_eq_zero.mp hd.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero p)
  rw [A.span] at hx
  refine A.separates (2*(p+1)+1) x (F.le_grading _ _ hx) ?_
  rw [← Boundary.whole_grade W F A.span]
  apply zero_on_wordSpan
  intro w hw _
  have hl : w.length ≤ p+1 := by have := twice_length_le_weight w; omega
  have hm := Boundary.sorted_mono W hl (Boundary.arbitrary_word W w)
  rw [hw] at hm
  have hs : Boundary.sortedSpan W (2*(p+1)+1) (p+1) ≤ LinearMap.ker (B.form x) := by
    rw [Boundary.sortedSpan, Submodule.span_le]
    rintro _ ⟨v, hv, hvw, hvl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hvl.eq_or_lt with hlen|hlen
    · rw [Boundary.sorted_odd_top hv hvw hlen]
      exact hz
    exact hf v hvw (by omega)
  exact hs hm

end Model
end Atlas28

#check @Atlas28.Model.odd_top
#print axioms Atlas28.Boundary.sorted_odd_top
#print axioms Atlas28.Boundary.top_derivative
#print axioms Atlas28.Model.odd_top
