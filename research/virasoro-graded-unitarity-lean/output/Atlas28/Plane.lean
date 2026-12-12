module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Positivity

/-!
# The plane insertion on a finite length step

For a fixed weight h, write T for the sum of D^j E^j / (j!)² up to h.
The proof below uses the bijectivity of T on each finite step of the filtration.
To pass from step p to its successor, surjectivity on step p converts the plane
orthogonality tests to radial tests. On this radial layer every summand has the
same weak sign and j = 0 has strict sign. This also gives injectivity on the
new step. We do not require a quasi-primary basis or diagonalize T.
-/

@[expose] public section
noncomputable section
namespace Atlas28

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The finite plane insertion. Each homogeneous cutoff includes its constant term. -/
def planeOp (D E : Module.End ℂ V) (h : ℕ) : Module.End ℂ V :=
  ∑ j ∈ Finset.range (h + 1), ((j.factorial : ℂ) ^ 2)⁻¹ • (D ^ j * E ^ j)

/-- Filtration data on the actual vector space. The bilinear radial form is
evaluated against the real structure in its second slot. -/
structure PlaneData (F : ℕ → ℕ → Submodule ℂ V) (β : LinearMap.BilinForm ℂ V)
    (ρ : V →+ V) (D E : Module.End ℂ V) : Prop where
  finite : ∀ h p, FiniteDimensional ℂ (F h p)
  mono : ∀ h i p, i ≤ p → F h i ≤ F h p
  stable : ∀ h p x, x ∈ F h p → ρ x ∈ F h p
  down : ∀ h p x, x ∈ F (h+1) p → E x ∈ F h p
  up : ∀ h p x, x ∈ F h p → D x ∈ F (h+1) p
  adj : ∀ x y, β (D x) y = β x (E y)
  adj' : ∀ x y, β (E x) y = β x (D y)
  realE : ∀ x, ρ (E x) = E (ρ x)

/-- Signed positivity of the radial layers through the indicated length.
All weights are included, including zero. -/
def RadialSign (F : ℕ → ℕ → Submodule ℂ V) (β : LinearMap.BilinForm ℂ V)
    (ρ : V →+ V) (p : ℕ) : Prop :=
  ∀ h i, i ≤ p → ∀ x ∈ F h i, x ≠ 0 →
    (∀ l, l < i → ∀ y ∈ F h l, β x y = 0) →
      0 < (-1 : ℝ) ^ i * (β x (ρ x)).re

namespace PlaneData

variable {F : ℕ → ℕ → Submodule ℂ V} {β : LinearMap.BilinForm ℂ V}
  {ρ : V →+ V} {D E : Module.End ℂ V}
  (d : PlaneData F β ρ D E)

include d

theorem up_pow (h p j : ℕ) {x : V} (hx : x ∈ F h p) :
    (D ^ j) x ∈ F (h + j) p := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact d.up _ _ _ ih

theorem down_pow {h p j : ℕ} {x : V} (hj : j ≤ h) (hx : x ∈ F h p) :
    (E ^ j) x ∈ F (h - j) p := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    apply d.down
    rw [show h - (j+1) + 1 = h - j by omega]
    exact ih (by omega)

theorem op_mem (h p : ℕ) (x : V) (hx : x ∈ F h p) :
    planeOp D E h x ∈ F h p := by
  rw [planeOp, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j hj
  have hle : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  apply Submodule.smul_mem
  have ht := d.up_pow (h-j) p j (d.down_pow hle hx)
  rwa [Nat.sub_add_cancel hle] at ht

theorem adj_pow (j : ℕ) (x y : V) : β ((D ^ j) x) y = β x ((E ^ j) y) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' D, mul_apply_eq_comp, d.adj, ih, pow_succ E, mul_apply_eq_comp]

theorem adj_pow' (j : ℕ) (x y : V) : β ((E ^ j) x) y = β x ((D ^ j) y) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' E, mul_apply_eq_comp, d.adj', ih, pow_succ D, mul_apply_eq_comp]

theorem real_pow (j : ℕ) (x : V) : ρ ((E ^ j) x) = (E ^ j) (ρ x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, d.realE, ih, mul_apply_eq_comp]

theorem op_form (h : ℕ) (x y : V) :
    β (planeOp D E h x) y =
      ∑ j ∈ Finset.range (h+1), β ((E ^ j) x) ((E ^ j) y) / (j.factorial : ℂ) ^ 2 := by
  rw [planeOp, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, mul_apply_eq_comp, map_smul, LinearMap.smul_apply,
    smul_eq_mul, d.adj_pow, div_eq_mul_inv, mul_comm]

theorem op_adj (h : ℕ) (x y : V) :
    β (planeOp D E h x) y = β x (planeOp D E h y) := by
  rw [d.op_form, planeOp, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, mul_apply_eq_comp, map_smul, smul_eq_mul, d.adj_pow',
    div_eq_mul_inv, mul_comm]

/-- A radial layer maps into the same radial layer in each lower weight.
The adjoint calculation uses every strictly shorter step. -/
theorem down_orth {h p j : ℕ} {x : V} (hj : j ≤ h)
    (ho : ∀ i, i < p → ∀ y ∈ F h i, β x y = 0) :
    ∀ i, i < p → ∀ y ∈ F (h-j) i, β ((E ^ j) x) y = 0 := by
  intro i hi y hy
  rw [d.adj_pow']
  apply ho i hi
  have hu := d.up_pow (h-j) i j hy
  rwa [Nat.sub_add_cancel hj] at hu

theorem signed_op_pos {h p : ℕ} (hs : RadialSign F β ρ p) {x : V}
    (hx : x ∈ F h p) (hne : x ≠ 0) (ho : ∀ i, i < p → ∀ y ∈ F h i, β x y = 0) :
    0 < (-1 : ℝ) ^ p * (β (planeOp D E h x) (ρ x)).re := by
  rw [d.op_form, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_pos'
  · intro j hj
    have hle : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← d.real_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, ← mul_div_assoc]
    apply div_nonneg _ (sq_nonneg _)
    by_cases he : (E ^ j) x = 0
    · simp [he]
    · exact (hs (h-j) p le_rfl _ (d.down_pow hle hx) he (d.down_orth hle ho)).le
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    simpa using hs h p le_rfl x hx hne ho

/-- Induction on the length cutoff only. The induction hypothesis asserts
that T maps the preceding step onto itself. -/
theorem op_surjective (h p : ℕ) (hs : RadialSign F β ρ p) :
    ∀ x ∈ F h p, ∃ y ∈ F h p, planeOp D E h y = x := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    haveI := d.finite h p
    let U : Module.End ℂ (F h p) := (planeOp D E h).restrict (d.op_mem h p)
    have hinj : Function.Injective U := by
      apply (injective_iff_map_eq_zero U).mpr
      intro x he
      have hzero : planeOp D E h x = 0 := congrArg Subtype.val he
      apply Subtype.ext
      change x.val = 0
      by_contra hne
      have ho : ∀ i, i < p → ∀ y ∈ F h i, β (x : V) y = 0 := by
        intro i hi y hy
        have hs' : RadialSign F β ρ i :=
          fun n k hk => hs n k (hk.trans hi.le)
        obtain ⟨z, _, rfl⟩ := ih i hi hs' y hy
        rw [← d.op_adj, hzero, LinearMap.map_zero₂]
      have hpos := d.signed_op_pos hs x.property hne ho
      simp [hzero] at hpos
    intro x hx
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- Plane tests against shorter words suffice for the radial layer sign. -/
theorem layer_pos {h p : ℕ} (hs : RadialSign F β ρ p) {x : V}
    (hx : x ∈ F h p) (hne : x ≠ 0)
    (ho : ∀ i, i < p → ∀ y ∈ F h i, β (planeOp D E h x) y = 0) :
    0 < (-1 : ℝ) ^ p * (β (planeOp D E h x) (ρ x)).re := by
  apply d.signed_op_pos hs hx hne
  intro i hi y hy
  have hs' : RadialSign F β ρ i := fun n k hk => hs n k (hk.trans hi.le)
  obtain ⟨z, hz, rfl⟩ := d.op_surjective h i hs' y hy
  rw [← d.op_adj]
  exact ho i hi z hz

/-- Nondegeneracy on a whole step, including p = 0 and repeated steps. -/
theorem step_nondegenerate {h p : ℕ} (hs : RadialSign F β ρ p) {x : V}
    (hx : x ∈ F h p) (ho : ∀ y ∈ F h p, β (planeOp D E h x) y = 0) : x = 0 := by
  by_contra hne
  have hpos := d.layer_pos hs hx hne fun i hi y hy => ho y (d.mono h i p hi.le hy)
  rw [ho _ (d.stable h p x hx)] at hpos
  simpa using hpos

end PlaneData
end Atlas28
end
