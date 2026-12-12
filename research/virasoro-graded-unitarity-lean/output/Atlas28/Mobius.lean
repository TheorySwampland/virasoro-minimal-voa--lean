/-
The one-translation tower identity follows LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965,
VOA/Core/InvariantFormCanonicalVir.lean, lines 105–124.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
Here the proof uses only the Virasoro relations. The application to
the plane operator works without a sign or a nondegeneracy hypothesis.
-/
module

public import Atlas28.Bridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The plane operator is invertible on every word step

Descending through the kernels of the powers of L₁ gives an elementary
triangularity proof. On a vector x killed by E^(k+1), application of E^k
to the j-th plane summand gives a nonnegative multiple of E^k x. The
coefficient for j = 0 is one. The resulting injectivity argument uses
neither an orthogonal basis nor the signs of the radial form.
-/

@[expose] public section
noncomputable section
namespace Atlas28.VacuumData

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V} {β : LinearMap.BilinForm ℂ V}
  (d : VacuumData c L Ω β)

private theorem pow_step (T : Module.End ℂ V) (n : ℕ) (x : V) :
    (T ^ (n+1)) x = T ((T ^ n) x) := by rw [pow_succ', mul_apply_eq_comp]

private theorem higher_zero (T : Module.End ℂ V) (x : V) {i j : ℕ}
    (hij : i ≤ j) (hz : (T ^ i) x = 0) : (T ^ j) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, pow_add, mul_apply_eq_comp, hz, map_zero]

include d

theorem zero_mode_shift (m : ℤ) (x : V) :
    L 0 (L m x) = -(m : ℂ) • L m x + L m (L 0 x) := by
  have hh := LinearMap.congr_fun (sub_eq_iff_eq_add.mp (d.rel 0 m)) x
  simpa [mul_apply_eq_comp] using hh

theorem zero_mode_word (w : Word) :
    L 0 (wordVector L Ω w) = (weight w : ℂ) • wordVector L Ω w := by
  induction w with
  | nil => simp [weight, wordVector_nil, d.kill 0 le_rfl]
  | cons i w ih =>
    rw [wordVector_cons, d.zero_mode_shift, ih, map_smul, ← add_smul]
    have hw : weight (i :: w) = i + 2 + weight w := by simp [weight]
    rw [hw]
    congr 1
    push_cast
    ring

theorem zero_mode_on_step {h p : ℕ} {x : V} (hx : x ∈ wordSpan (wordVector L Ω) h p) :
    L 0 x = (h : ℂ) • x := by
  rw [wordSpan] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, _, rfl⟩ := hx
    exact d.zero_mode_word w
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

private theorem weight_down {a : ℂ} {x : V} (hx : L 0 x = a • x) (n : ℕ) :
    L 0 ((L 1 ^ n) x) = (a - n) • (L 1 ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_step, d.zero_mode_shift, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private theorem weight_up {a : ℂ} {x : V} (hx : L 0 x = a • x) (n : ℕ) :
    L 0 ((L (-1) ^ n) x) = (a + n) • (L (-1) ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_step, d.zero_mode_shift, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private theorem down_up (x : V) : L 1 (L (-1) x) = L (-1) (L 1 x) + (2 : ℂ) • L 0 x := by
  have hh := LinearMap.congr_fun (sub_eq_iff_eq_add'.mp (d.rel 1 (-1))) x
  norm_num [mul_apply_eq_comp] at hh
  exact hh

/-- Moving a single translation through a positive power. -/
theorem down_pow_up {x : V} {a : ℂ} (hx : L 0 x = a • x) (n : ℕ) :
    (L 1 ^ (n+1)) (L (-1) x) =
      L (-1) ((L 1 ^ (n+1)) x) + (((n : ℂ)+1) * (2*a-n)) • (L 1 ^ n) x := by
  induction n with
  | zero => simpa [hx, smul_smul] using d.down_up x
  | succ n ih =>
    rw [pow_step (L 1) (n+1), ih, map_add, d.down_up, d.weight_down hx,
      smul_smul, map_smul, ← pow_step, ← pow_step, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- If x has weight w and E^(r+1)x = 0, the last possibly nonzero
descendant of D^j x at depth r+j is a nonnegative scalar times E^r x. -/
theorem translated_top {x : V} {w r : ℕ} (hx : L 0 x = (w : ℂ) • x) (hr : r ≤ w)
    (hz : (L 1 ^ (r+1)) x = 0) (j : ℕ) :
    (L 1 ^ (r+j+1)) ((L (-1) ^ j) x) = 0 ∧
    ∃ t : ℝ, 0 ≤ t ∧
      (L 1 ^ (r+j)) ((L (-1) ^ j) x) = (t : ℂ) • (L 1 ^ r) x := by
  induction j with
  | zero => exact ⟨by simpa using hz, 1, zero_le_one, by simp⟩
  | succ j ih =>
    obtain ⟨hz', t, ht, he⟩ := ih
    have hu := d.weight_up hx j
    rw [pow_step (L (-1)) j, ← Nat.add_assoc r j 1]
    constructor
    · rw [d.down_pow_up hu (r+j+1), pow_step (L 1) (r+j+1), hz', map_zero, map_zero,
        smul_zero, add_zero]
    · let a : ℝ := ((r : ℝ)+j+1) * (2*((w : ℝ)+j)-(r+j))
      have ha : 0 ≤ a := by
        have h' : (r : ℝ) + j ≤ 2 * ((w : ℝ)+j) := by
          exact_mod_cast (show r + j ≤ 2 * (w+j) by omega)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr h')
      refine ⟨a*t, mul_nonneg ha ht, ?_⟩
      rw [d.down_pow_up hu (r+j), hz', map_zero, zero_add, he, smul_smul]
      dsimp [a]
      push_cast
      rfl

/-- The j-th term on the kth quotient of the kernel filtration of L₁. -/
private theorem term_top {x : V} {h k : ℕ} (hx : L 0 x = (h : ℂ) • x)
    (hk : k ≤ h) (hz : (L 1 ^ (k+1)) x = 0) (j : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ (j = 0 → 0 < t) ∧
      (L 1 ^ k) (((j.factorial : ℂ)^2)⁻¹ • (L (-1)^j * L 1^j) x) =
        (t : ℂ) • (L 1 ^ k) x := by
  by_cases hj : j = 0
  · subst j
    exact ⟨1, zero_le_one, fun _ => zero_lt_one, by simp⟩
  rw [map_smul, mul_apply_eq_comp]
  rcases le_or_gt j k with hle|hlt
  · have hw : L 0 ((L 1 ^ j) x) = ((h-j : ℕ) : ℂ) • (L 1 ^ j) x := by
      rw [Nat.cast_sub (hle.trans hk), d.weight_down hx]
    have hnj : (L 1 ^ (k-j+1)) ((L 1 ^ j) x) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_add, show k-j+1+j = k+1 by omega, hz]
    obtain ⟨t, ht, he⟩ := (d.translated_top hw (Nat.sub_le_sub_right hk j) hnj j).2
    rw [Nat.sub_add_cancel hle, ← mul_apply_eq_comp (L 1 ^ (k-j)), ← pow_add,
        Nat.sub_add_cancel hle] at he
    refine ⟨((j.factorial : ℝ)^2)⁻¹ * t, by positivity, fun h0 => (hj h0).elim, ?_⟩
    rw [he, smul_smul]
    push_cast
    rfl
  · refine ⟨0, le_rfl, fun h0 => (hj h0).elim, ?_⟩
    rw [higher_zero _ _ (Nat.succ_le_of_lt hlt) hz, map_zero, map_zero,
      smul_zero, Complex.ofReal_zero, zero_smul]

private theorem drop_top {x : V} {h k : ℕ} (hx : L 0 x = (h : ℂ) • x)
    (hk : k ≤ h) (hz : (L 1 ^ (k+1)) x = 0)
    (ht : planeOp (L (-1)) (L 1) h x = 0) : (L 1 ^ k) x = 0 := by
  choose t ht₀ ht₁ he using d.term_top hx hk hz
  have hp : 0 < ∑ j ∈ range (h+1), t j :=
    sum_pos' (fun j _ => ht₀ j) ⟨0, mem_range.mpr (Nat.succ_pos _), ht₁ 0 rfl⟩
  have hh := congrArg (L 1 ^ k) ht
  rw [planeOp, LinearMap.sum_apply, map_sum, map_zero] at hh
  simp only [LinearMap.smul_apply, he] at hh
  rw [← Finset.sum_smul, ← Complex.ofReal_sum] at hh
  exact (smul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')

private theorem cutoff {h p : ℕ} (hkill : L (-1) Ω = 0) {x : V}
    (hx : x ∈ wordSpan (wordVector L Ω) h p) : (L 1 ^ (h+1)) x = 0 := by
  have hzero : wordSpan (wordVector L Ω) 0 p ≤ (⊥ : Submodule ℂ V).comap (L 1) := by
    rw [wordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, _, rfl⟩
    apply Submodule.mem_comap.mpr
    refine d.shift_word_mem hkill w 1 (by omega) le_rfl _ ?_
    intro v hv _
    omega
  have hy := d.L_one_pow_mem_wordSpan hkill (le_refl h) hx
  rw [Nat.sub_self] at hy
  rw [pow_step]
  exact hzero hy

theorem plane_kernel {h p : ℕ} (hkill : L (-1) Ω = 0) {x : V}
    (hx : x ∈ wordSpan (wordVector L Ω) h p)
    (ht : planeOp (L (-1)) (L 1) h x = 0) : x = 0 := by
  have descend (t k : ℕ) (hkt : k + t = h+1) : (L 1 ^ k) x = 0 := by
    induction t generalizing k with
    | zero =>
      rw [show k = h+1 by omega]
      exact d.cutoff hkill hx
    | succ t ih =>
      exact d.drop_top (d.zero_mode_on_step hx) (by omega) (ih (k+1) (by omega)) ht
  simpa using descend (h+1) 0 (by omega)

theorem plane_preserves (hkill : L (-1) Ω = 0) (h p : ℕ) :
    ∀ x ∈ wordSpan (wordVector L Ω) h p,
      planeOp (L (-1)) (L 1) h x ∈ wordSpan (wordVector L Ω) h p := by
  intro x hx
  rw [planeOp, LinearMap.sum_apply]
  refine Submodule.sum_mem _ ?_
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  apply Submodule.smul_mem
  have hr := d.L_neg_one_pow_mem_wordSpan hkill j (d.L_one_pow_mem_wordSpan hkill hle hx)
  rwa [Nat.sub_add_cancel hle] at hr

/-- On the whole step, without radial nondegeneracy or sign assumptions. -/
theorem plane_surjective (hkill : L (-1) Ω = 0) (h p : ℕ) :
    ∀ x ∈ wordSpan (wordVector L Ω) h p,
      ∃ y ∈ wordSpan (wordVector L Ω) h p, planeOp (L (-1)) (L 1) h y = x := by
  let F := wordSpan (wordVector L Ω) h p
  have : FiniteDimensional ℂ F := wordSpan_finite _ h p
  let T : Module.End ℂ F := (planeOp (L (-1)) (L 1) h).restrict (d.plane_preserves hkill h p)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x he
    exact Subtype.ext (d.plane_kernel hkill x.property (congrArg Subtype.val he))
  intro x hx
  obtain ⟨y, he⟩ := LinearMap.surjective_of_injective hi ⟨x, hx⟩
  exact ⟨y, y.property, congrArg Subtype.val he⟩

end Atlas28.VacuumData
end

#check @Atlas28.VacuumData.plane_surjective
#print axioms Atlas28.VacuumData.down_pow_up
#print axioms Atlas28.VacuumData.translated_top
#print axioms Atlas28.VacuumData.plane_kernel
#print axioms Atlas28.VacuumData.plane_surjective
