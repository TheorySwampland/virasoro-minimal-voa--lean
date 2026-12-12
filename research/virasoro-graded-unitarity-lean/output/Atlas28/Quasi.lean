import Atlas28.Realization
import VOA.Core.GlobalConformalTowers
import Mathlib.Tactic.Linarith

/-!
# Reduction to quasi-primary vectors in each radial layer

At depth r, remove the global descendant with the same r-th lowering.
The remainder is orthogonal in both slots and has smaller depth. All
steps and their strict predecessors are preserved by this operation.
The positive scalar in the removed term is the inverse of the tower
factor from LeanVOA's GlobalConformalTowers, by Leonardo Rastelli.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28

open VOA VOA.VertexOperatorAlgebra
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {q : ℕ}
  {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}

def PrimarySign (B : InvariantForm W) (R : RealStructure W) (p : ℕ) : Prop :=
  ∀ h i, i ≤ p → ∀ x ∈ wordSpan (Boundary.X W) h i, x ≠ 0 →
    (∀ j, j < i → ∀ y ∈ wordSpan (Boundary.X W) h j, B.form x y = 0) →
    W.L 1 x = 0 → 0 < (-1 : ℝ) ^ i * (B.form x (R.rho x)).re

namespace Model

variable (A : Model q B R F)
local notation "D" => W.L (-1)
local notation "E" => W.L 1
local notation "X" => Boundary.X W

private theorem rho_up (R : RealStructure W) (r : ℕ) (x : V) :
    R.rho ((D ^ r) x) = (D ^ r) (R.rho x) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, R.rho_L, ih, mul_apply_eq_comp]

private theorem wt_one (p : ℕ) : wordSpan X 1 p = ⊥ := by
  apply eq_bot_iff.mpr
  rw [wordSpan, Submodule.span_le]
  rintro _ ⟨w, hw, _, rfl⟩
  cases w with
  | nil => simp [weight] at hw
  | cons n t => rw [Boundary.energy_cons] at hw; omega

include A

private theorem depth_step {p h i : ℕ} (hp : PrimarySign B R p) (hi : i ≤ p)
    (r : ℕ) (hr : r < h) (x : V) (hx : x ∈ wordSpan X h i) (hn : x ≠ 0)
    (ho : ∀ j, j < i → ∀ y ∈ wordSpan X h j, B.form x y = 0)
    (hz : (E ^ (r + 1)) x = 0) :
    0 < (-1 : ℝ) ^ i * (B.form x (R.rho x)).re := by
  induction r generalizing x with
  | zero =>
    exact hp h i hi x hx hn ho (by simpa using hz)
  | succ k ih =>
    let r := k + 1
    have rh : r < h := hr
    let y := (E ^ r) x
    by_cases hy : y = 0
    · exact ih (by omega) x hx hn ho hy
    have hd := A.data.plane_data
    have ym : y ∈ wordSpan X (h-r) i := hd.down_pow rh.le hx
    have yo : ∀ j, j < i → ∀ u ∈ wordSpan X (h-r) j, B.form y u = 0 :=
      hd.down_orth rh.le ho
    have ye : E y = 0 := by
      change (E ^ (r+1)) x = 0 at hz
      rwa [pow_succ', mul_apply_eq_comp] at hz
    have yg : y ∈ W.grading ((h-r : ℕ) : ℤ) := by
      rw [A.span] at ym
      exact F.le_grading i _ ym
    have yp := hp (h-r) i hi y ym hy yo ye
    obtain ⟨a, ha, ha'⟩ := globalDescendantFactor_real_pos
      (show (0 : ℤ) < ((h-r : ℕ) : ℤ) by omega) r
    let v := (a : ℂ)⁻¹ • y
    let z := (D ^ r) v
    have ez : (E ^ r) z = y := by
      dsimp only [z, v]
      rw [map_smul, map_smul, L1_pow_Lneg1_pow W yg ye, ha',
        inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
    have zm : z ∈ wordSpan X h i := by
      have := hd.up_pow (h-r) i r (Submodule.smul_mem _ (a : ℂ)⁻¹ ym)
      rwa [Nat.sub_add_cancel rh.le] at this
    have zo : ∀ j, j < i → ∀ u ∈ wordSpan X h j, B.form z u = 0 := by
      intro j hj u hu
      dsimp only [z, v]
      rw [hd.adj_pow, map_smul, LinearMap.smul_apply,
        yo j hj _ (hd.down_pow rh.le hu), smul_zero]
    have zp : 0 < (-1 : ℝ) ^ i * (B.form z (R.rho z)).re := by
      have eq : B.form z (R.rho z) = (a : ℂ)⁻¹ * B.form y (R.rho y) := by
        calc
          _ = B.form v (R.rho ((E ^ r) z)) := by
            rw [hd.real_pow]
            exact hd.adj_pow r v (R.rho z)
          _ = _ := by rw [ez, show v = (a : ℂ)⁻¹ • y from rfl, map_smul,
            LinearMap.smul_apply, smul_eq_mul]
      rw [eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul, mul_left_comm]
      exact mul_pos (inv_pos.mpr ha) yp
    let w := x - z
    have ew : (E ^ r) w = 0 := by
      rw [show w = x - z from rfl, map_sub, ez]
      exact sub_self y
    have wm : w ∈ wordSpan X h i := Submodule.sub_mem _ hx zm
    have wo : ∀ j, j < i → ∀ u ∈ wordSpan X h j, B.form w u = 0 := by
      intro j hj u hu
      rw [show w = x - z from rfl, map_sub, LinearMap.sub_apply, ho j hj u hu, zo j hj u hu,
        sub_self]
    have wp : 0 ≤ (-1 : ℝ) ^ i * (B.form w (R.rho w)).re := by
      by_cases hw : w = 0
      · simp [hw]
      exact (ih (by omega) w wm hw wo ew).le
    have wz : B.form w (R.rho z) = 0 := by
      rw [show z = (D ^ r) v from rfl, rho_up, ← hd.adj_pow', ew, map_zero,
        LinearMap.zero_apply]
    have zw : B.form z (R.rho w) = 0 := by
      rw [show z = (D ^ r) v from rfl, hd.adj_pow, ← hd.real_pow, ew, map_zero, map_zero]
    have xx : x = w + z := (sub_add_cancel x z).symm
    rw [xx, map_add, LinearMap.add_apply, map_add, map_add, map_add, wz, zw, add_zero,
      zero_add, Complex.add_re, mul_add]
    exact add_pos_of_nonneg_of_pos wp zp

/-- Positivity only needs to be checked at the bases of the global towers. -/
theorem sign_of_primary {p : ℕ} (hp : PrimarySign B R p) :
    RadialSign (wordSpan X) B.form R.rho p := by
  intro h i hi x hx hn ho
  cases h with
  | zero =>
    refine hp 0 i hi x hx hn ho ?_
    rw [A.span] at hx
    have he := W.L_one_lower (F.le_grading i 0 hx)
    rw [W.positivity _ (by omega), Submodule.mem_bot] at he
    exact he
  | succ r =>
    refine A.depth_step hp hi r (Nat.lt_succ_self _) x hx hn ho ?_
    have he := A.data.plane_data.down_pow (show r ≤ r + 1 by omega) hx
    rw [show r+1-r = 1 by omega, wt_one, Submodule.mem_bot] at he
    rw [pow_succ', mul_apply_eq_comp, he, map_zero]

omit A in
private theorem plane_fixed {x : V} (hx : E x = 0) (h : ℕ) : planeOp D E h x = x := by
  rw [planeOp, LinearMap.sum_apply, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro j _ hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j =>
      rw [LinearMap.smul_apply, mul_apply_eq_comp, pow_succ E, mul_apply_eq_comp, hx,
        map_zero, map_zero, smul_zero]

/-- The original pair of plane tests, collectively through p, is equivalent
to checking only quasi-primary vectors in the corresponding radial layers. -/
theorem primary_iff (p : ℕ) :
    PrimarySign B R p ↔
    ∀ h i : ℕ, i ≤ p →
      let G := pairing (planeEntry q h)
      (∀ a : State, InStep h i a → (∀ b : State, InStep h i b → G a b = 0) → NullAt q h a) ∧
      (∀ a : State, InStep h i a → ¬ NullAt q h a →
        (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < i) → G a b = 0) →
        0 < (-1 : ℝ)^i * (G a a).re) := by
  constructor
  · intro hp h i hi
    exact A.data.of_radial h i
      (fun n j hj => A.sign_of_primary hp n j (hj.trans hi))
  · intro hs h i hi x hx hn ho he
    obtain ⟨a, ha, rfl⟩ := (realize_range X h i x).mp hx
    have na : ¬NullAt q h a := fun hz => hn ((A.null_iff ha).mp hz)
    have hor : ∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < i) →
        pairing (planeEntry q h) a b = 0 := by
      intro b hb
      rw [A.data.plane_pairing, plane_fixed he]
      cases i with
      | zero =>
        have hb0 : b = 0 := by
          ext u
          by_contra hne
          have hu : u ∈ b.support := Finsupp.mem_support_iff.mpr hne
          exact Nat.not_lt_zero _ (hb u hu).2
        rw [hb0, map_zero, map_zero, map_zero]
      | succ i =>
        have hb' : InStep h i b := fun u hu => ⟨(hb u hu).1, Nat.le_of_lt_succ (hb u hu).2⟩
        exact ho i (Nat.lt_succ_self _) _ (A.data.plane_data.stable h i _ (realize_mem X hb'))
    have hp := (hs h i hi).2 a ha na hor
    change 0 < (-1 : ℝ)^i * (pairing (planeEntry q h) a a).re at hp
    rwa [A.data.plane_pairing, plane_fixed he] at hp

end Model
end Atlas28

#check @Atlas28.Model.sign_of_primary
#check @Atlas28.Model.primary_iff
#print axioms VOA.globalDescendantFactor_real_pos
#print axioms VOA.L1_pow_Lneg1_pow
#print axioms Atlas28.Model.sign_of_primary
#print axioms Atlas28.Model.primary_iff
