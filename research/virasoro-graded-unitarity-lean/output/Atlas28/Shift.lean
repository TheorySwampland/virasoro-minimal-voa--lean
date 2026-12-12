module

public import Atlas28.Moment
public import Atlas28.State
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Global modes preserve the Atlas length filtration

The translation calculation follows the commutator argument of LeanVOA,
`VOA/Examples/VirasoroFiltrationTranslation.lean` (Leonardo Rastelli,
Apache-2.0). Working with every order of a word gives
a simultaneous induction for both shifts, without any sorting step.
-/

@[expose] public section
noncomputable section

namespace Atlas28.VacuumData

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V} {β : LinearMap.BilinForm ℂ V}

private theorem weight_head (n : ℕ) (w : Word) : weight (n :: w) = n + 2 + weight w := by
  simp only [weight, List.map_cons, List.sum_cons]

/-- A global mode sends any word into any subspace containing the words
of the shifted weight and bounded length. Integer weights also handle
the action of `L 1` on the vacuum. When it meets `L (-2)`, the bracket
gives `L (-1)` on the shorter tail, covered by the same induction. -/
theorem shift_word_mem (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0) (w : Word)
    (m : ℤ) (hlo : -1 ≤ m) (hhi : m ≤ 1) (S : Submodule ℂ V)
    (hS : ∀ v : Word, (weight v : ℤ) = (weight w : ℤ) - m → v.length ≤ w.length →
      wordVector L Ω v ∈ S) :
    L m (wordVector L Ω w) ∈ S := by
  induction w generalizing m S with
  | nil =>
      rw [wordVector_nil]
      have hk : L m Ω = 0 := by
        by_cases hm : 0 ≤ m
        · exact d.kill m hm
        · rw [show m = -1 by omega, hkill]
      rw [hk]
      exact S.zero_mem
  | cons n w ih =>
      simp only [weight_head, List.length_cons] at hS
      have hmn : m + -(2 + (n : ℤ)) ≠ 0 := by omega
      have comm := d.rel m (-(2 + (n : ℤ)))
      rw [ite_eq_right hmn, add_zero, sub_eq_iff_eq_add] at comm
      have act := LinearMap.congr_fun comm (wordVector L Ω w)
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at act
      rw [wordVector_cons, act]
      apply S.add_mem
      · apply S.smul_mem
        by_cases hm : m ≤ (n : ℤ)
        · let k := ((n : ℤ) - m).toNat
          have hk : m + -(2 + (n : ℤ)) = -(2 + (k : ℤ)) := by dsimp [k]; omega
          rw [hk, ← wordVector_cons]
          exact hS (k :: w) (by rw [weight_head]; dsimp [k]; omega) le_rfl
        · rw [show m + -(2 + (n : ℤ)) = -1 by omega]
          refine ih (-1) le_rfl (by omega) S ?_
          intro v hv hl
          exact hS v (by omega) (by omega)
      · refine ih m hlo hhi (S.comap (L (-(2 + (n : ℤ))))) ?_
        intro v hv hl
        rw [Submodule.mem_comap, ← wordVector_cons]
        exact hS (n :: v) (by rw [weight_head]; omega) (by rw [List.length_cons]; omega)

/-- Either global shift on an arbitrary vector of the given step. -/
theorem shift_mem_wordSpan (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0)
    {m : ℤ} (hlo : -1 ≤ m) (hhi : m ≤ 1) {h t p : ℕ} (ht : (t : ℤ) = (h : ℤ) - m)
    {x : V} (hx : x ∈ wordSpan (wordVector L Ω) h p) :
    L m x ∈ wordSpan (wordVector L Ω) t p := by
  have hle : wordSpan (wordVector L Ω) h p ≤
      (wordSpan (wordVector L Ω) t p).comap (L m) := by
    rw [wordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, hl, rfl⟩
    apply Submodule.mem_comap.mpr
    refine d.shift_word_mem hkill w m hlo hhi _ ?_
    intro v hv hvlen
    exact Submodule.subset_span ⟨v, by omega, hvlen.trans hl, rfl⟩
  exact hle hx

theorem L_one_mem_wordSpan (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0)
    {h p : ℕ} {x : V} (hx : x ∈ wordSpan (wordVector L Ω) (h + 1) p) :
    L 1 x ∈ wordSpan (wordVector L Ω) h p :=
  d.shift_mem_wordSpan hkill (m := 1) (h := h + 1) (t := h) (by omega) le_rfl (by omega) hx

theorem L_neg_one_mem_wordSpan (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0)
    {h p : ℕ} {x : V} (hx : x ∈ wordSpan (wordVector L Ω) h p) :
    L (-1) x ∈ wordSpan (wordVector L Ω) (h + 1) p :=
  d.shift_mem_wordSpan hkill (m := -1) (h := h) (t := h + 1) le_rfl (by omega) (by omega) hx

theorem L_one_pow_mem_wordSpan (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0)
    {h p j : ℕ} (hj : j ≤ h) {x : V} (hx : x ∈ wordSpan (wordVector L Ω) h p) :
    (L 1 ^ j) x ∈ wordSpan (wordVector L Ω) (h - j) p := by
  induction j with
  | zero => simpa only [pow_zero, one_apply_eq_self, Nat.sub_zero] using hx
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have hv := ih (by omega)
      rw [show h - j = h - (j + 1) + 1 by omega] at hv
      exact d.L_one_mem_wordSpan hkill hv

theorem L_neg_one_pow_mem_wordSpan (d : VacuumData c L Ω β) (hkill : L (-1) Ω = 0)
    (j : ℕ) {h p : ℕ} {x : V} (hx : x ∈ wordSpan (wordVector L Ω) h p) :
    (L (-1) ^ j) x ∈ wordSpan (wordVector L Ω) (h + j) p := by
  induction j with
  | zero => simpa only [pow_zero, one_apply_eq_self, Nat.add_zero] using hx
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact d.L_neg_one_mem_wordSpan hkill ih

end Atlas28.VacuumData
end
