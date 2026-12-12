/-
The three Chevalley data fabc, adjointColour and sugawaraWeight are copied
into a separate namespace from LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965,
VOA/Examples/AffineSl2.lean, AffineSl2VermaDual.lean and
AffineSl2BelowCriticalCompact.lean, respectively.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license described in input/leanvoa/LICENSE.
-/
module

public import Atlas28.LowestSign
public import Atlas28.SquareHorizontal
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected current argument on the actual weight subspace

The signs act on a single positive-weight layer `U` in a possibly infinite
ambient module. Projection and current algebra give both energy identities,
the square bound and the horizontal adjoints. The two remaining kernel tests
refer to ordinary positive currents and the projection to the preceding step.
-/

@[expose] public section
noncomputable section

namespace Atlas28

open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem HermitianData.neg {G : V → V → ℂ} (hG : HermitianData G) :
    HermitianData (-G) where
  symm x y := by simp only [Pi.neg_apply, star_neg, hG.symm]
  add_right x y z := by simp only [Pi.neg_apply, hG.add_right, neg_add]
  smul_right c x y := by simp only [Pi.neg_apply, hG.smul_right, mul_neg]

theorem HermitianData.restrict {G : V → V → ℂ} (hG : HermitianData G) (U : Submodule ℂ V) :
    HermitianData (fun x y : U => G x y) where
  symm x y := hG.symm x y
  add_right x y z := hG.add_right x y z
  smul_right c x y := hG.smul_right c x y

namespace Lowest

open Square

/-- The colours are `e, f, H` in that order. -/
def fabc : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 2, 0, 0 => 2
  | 0, 2, 0 => -2
  | 2, 1, 1 => -2
  | 1, 2, 1 => 2
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

def adjointColour (a : Fin 3) : Fin 3 := if a = 0 then 1 else if a = 1 then 0 else 2

def sugawaraWeight : Fin 3 → ℝ := ![1, 1, 1 / 2]

theorem colour_weight_pos (a : Fin 3) : 0 < sugawaraWeight a := by
  fin_cases a <;> norm_num [sugawaraWeight]

/-- Compatibility of the ordinary and dual bases. -/
theorem dual_colours : DualColours adjointColour sugawaraWeight fabc where
  invol := by intro a; fin_cases a <;> rfl
  compat := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [sugawaraWeight, adjointColour, fabc]

variable (M : Fin 3 → ℤ → Module.End ℂ V)

/-- Twice the horizontal contribution to the Sugawara zero mode. -/
def casimir (x : V) : V :=
  ∑ a : Fin 3, (sugawaraWeight a : ℂ) • M (adjointColour a) 0 (M a 0 x)

/-- Positive-mode energy before projection. -/
abbrev contraction (h : ℕ) : Module.End ℂ V :=
  X (posMode M) (negMode M adjointColour sugawaraWeight) h

/-- Energy operator after lowering and raising between the two steps. -/
abbrev projectedX (P : Module.End ℂ V) (h : ℕ) : Module.End ℂ V :=
  X (lower P (posMode M)) (upper P (negMode M adjointColour sugawaraWeight)) h

theorem casimir_expand (x : V) :
    casimir M x = M 1 0 (M 0 0 x) + M 0 0 (M 1 0 x) + (1 / 2 : ℂ) • M 2 0 (M 2 0 x) := by
  rw [casimir, Fin.sum_univ_three]
  norm_num [sugawaraWeight, adjointColour]

variable {M} {z : Fin 3 → Fin 3 → ℤ → ℂ}

theorem current_hf (C : CurrentLaw M fabc z) (hz : z 2 1 0 = 0) (x : V) :
    M 2 0 (M 1 0 x) = M 1 0 (M 2 0 x) - (2 : ℂ) • M 1 0 x := by
  rw [sub_eq_add_neg, ← sub_eq_iff_eq_add']
  simpa [Fin.sum_univ_three, fabc, hz, neg_smul] using C 2 1 0 0 x

theorem current_ef (C : CurrentLaw M fabc z) (hz : z 0 1 0 = 0) (x : V) :
    M 0 0 (M 1 0 x) - M 1 0 (M 0 0 x) = M 2 0 x := by
  simpa [Fin.sum_univ_three, fabc, hz] using C 0 1 0 0 x

/-- On a lowest vector we retain the actual real charge. Integrality will
enter solely through the singular-vector bound. -/
theorem casimir_lowest (C : CurrentLaw M fabc z) (hz : z 0 1 0 = 0) {x : V} {r : ℝ}
    (hf : M 1 0 x = 0) (hh : M 2 0 x = (r : ℂ) • x) :
    casimir M x = ((r : ℂ) ^ 2 / 2 - r) • x := by
  have hfe := current_ef C hz x
  rw [hf, map_zero, zero_sub, hh] at hfe
  have hfe' : M 1 0 (M 0 0 x) = -(r : ℂ) • x := by
    rw [neg_smul, ← hfe, neg_neg]
  rw [casimir_expand, hfe', hf, map_zero, add_zero, hh, map_smul, hh, smul_smul,
    smul_smul, ← add_smul]
  congr 1
  ring

/-- The eigenvalue of the positive-mode contraction, in the normalization
`k + 2 = 2 / (2m+1)`. -/
theorem contraction_lowest {h m : ℕ} (C : CurrentLaw M fabc z) (hz : z 0 1 0 = 0)
    {x : V} {r : ℝ} (hf : M 1 0 x = 0) (hh : M 2 0 x = (r : ℂ) • x)
    (hs : contraction M h x = (2 / ((2 * m + 1 : ℕ) : ℂ) * h) • x +
      (-1 / 2 : ℂ) • casimir M x) :
    contraction M h x = (chargeGap m h r : ℂ) • x := by
  rw [hs, casimir_lowest C hz hf hh, smul_smul, ← add_smul, chargeGap_cast]
  congr 1
  ring

/-- Local input to the sign induction. The form `G` already includes the
upper-layer sign. `P` projects to the preceding step in the known weights. -/
structure ProjectedCurrent (m h : ℕ) (U : Submodule ℂ V)
    (M : Fin 3 → ℤ → Module.End ℂ V) (P : Module.End ℂ V)
    (G : V → V → ℂ) (z : Fin 3 → Fin 3 → ℤ → ℂ) : Prop where
  hermitian : HermitianData G
  law : CurrentLaw M fabc z
  central_zero : ∀ a b, z a b 0 = 0
  adj : ∀ a (n : ℤ) x y, G (M a n x) y = G x (M (adjointColour a) (-n) y)
  stablePrefix : StablePrefix M P
  self : ∀ x y, G (P x) y = G x (P y)
  prefix_separates : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0
  separates : ∀ x ∈ U, (∀ y ∈ U, G x y = 0) → x = 0
  orth : ∀ x ∈ U, P x = 0
  horizontal : ∀ a, ∀ x ∈ U, M a 0 x ∈ U
  stableX : ∀ x ∈ U, projectedX M P h x ∈ U
  cutoff : ∀ x ∈ U, ∀ a (l : ℕ), h < l → M a l x = 0
  joint : ∀ x ∈ U, (∀ a (l : ℕ), 0 < l → M a l x = 0) → x = 0
  sugawara : ∀ x ∈ U, contraction M h x =
    (2 / ((2 * m + 1 : ℕ) : ℂ) * h) • x + (-1 / 2 : ℂ) • casimir M x
  lower_sugawara : ∀ x ∈ U, ∀ i ∈ modes (Fin 3) h,
    let y := P (M i.1 i.2 x)
    ∃ α : ℂ, contraction M h y = α • y + (-1 / 2 : ℂ) • casimir M y
  upper_pos : ∀ x ∈ U, ∀ i ∈ modes (Fin 3) h,
    let y := upper P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < (G y y).re
  lower_pos : ∀ x ∈ U, ∀ i ∈ modes (Fin 3) h,
    let y := lower P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < -(G y y).re
  pair_nonneg : ∀ x ∈ U, ∀ i ∈ modes (Fin 3) h, ∀ u ∈ modes (Fin 3) h,
    let y := Square.F (upper P (posMode M)) (lower P (posMode M)) x i u
    0 ≤ -(G y y).re
  socle : ∀ x ∈ U, ∀ c : ℂ, x ≠ 0 → M 1 0 x = 0 → M 2 0 x = c • x →
    (∀ a (n : ℕ), 0 < n → P (M a n x) = M a n x) →
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))
  cokernel : ∀ x ∈ U, (∀ a (n : ℕ), 0 < n → P (M a n x) = 0) → M 2 0 x = 0

namespace ProjectedCurrent

variable {m h : ℕ} {U : Submodule ℂ V} {P : Module.End ℂ V} {G : V → V → ℂ}

/-- The preserving component is paired with the upper-layer sign. -/
abbrev a (U : Submodule ℂ V) (M : Fin 3 → ℤ → Module.End ℂ V)
    (P : Module.End ℂ V) (G : V → V → ℂ) (h : ℕ) (x y : U) : ℂ :=
  energy (upper P (posMode M)) h sugawaraWeight G x y

/-- Lowering changes the sign. -/
abbrev b (U : Submodule ℂ V) (M : Fin 3 → ℤ → Module.End ℂ V)
    (P : Module.End ℂ V) (G : V → V → ℂ) (h : ℕ) (x y : U) : ℂ :=
  energy (lower P (posMode M)) h sugawaraWeight (-G) x y

variable (C : ProjectedCurrent m h U M P G z)

include C

theorem pairing :
    Pairing P (posMode M) (negMode M adjointColour sugawaraWeight) h sugawaraWeight G := by
  refine pairing_of_current M adjointColour sugawaraWeight P h G
    C.hermitian.add_left C.hermitian.add_right ?_ C.self ?_
  · intro r x y
    rw [C.hermitian.smul_left, Complex.conj_ofReal]
  · intro i n x y
    rw [C.adj, dual_colours.invol i, neg_neg]

theorem current_at (v : U) :
    CurrentAt P (posMode M) (negMode M adjointColour sugawaraWeight) fabc h v := by
  refine C.law.at_vector dual_colours C.stablePrefix h v ?_ (C.cutoff v v.property)
  intro i hi
  obtain ⟨α, he⟩ := C.lower_sugawara v v.property i hi
  exact C.stablePrefix.sugawara adjointColour sugawaraWeight (C.stablePrefix.idem _) he

theorem zero_adj (i : Fin 3) (x y : V) :
    G (M i 0 x) y = G x (M (adjointColour i) 0 y) := by
  simpa only [neg_zero] using C.adj i 0 x y

theorem energy_adj (i : Fin 3) (x y : U) :
    energy (upper P (posMode M)) h sugawaraWeight G (M i 0 x) y +
      energy (lower P (posMode M)) h sugawaraWeight (-G) (M i 0 x) y =
    energy (upper P (posMode M)) h sugawaraWeight G x (M (adjointColour i) 0 y) +
      energy (lower P (posMode M)) h sugawaraWeight (-G) x (M (adjointColour i) 0 y) :=
  C.law.energy_adj dual_colours C.stablePrefix C.pairing C.zero_adj C.prefix_separates i x
    (C.orth y y.property)

theorem testA (v : U) :
    0 ≤ (a U M P G h v v).re ∧
      ((a U M P G h v v).re = 0 ↔
        ∀ i ∈ modes (Fin 3) h, upper P (posMode M) i.1 i.2 v = 0) :=
  weightedEnergy_test (h := h) (inc := U.subtype) (L := upper P (posMode M))
    v colour_weight_pos C.hermitian (C.upper_pos v v.property)

theorem testB (v : U) :
    0 ≤ (b U M P G h v v).re ∧
      ((b U M P G h v v).re = 0 ↔
        ∀ i ∈ modes (Fin 3) h, lower P (posMode M) i.1 i.2 v = 0) :=
  weightedEnergy_test (h := h) (inc := U.subtype) (L := lower P (posMode M))
    v colour_weight_pos C.hermitian.neg (C.lower_pos v v.property)

theorem upper_zero (v : U) (hz : (a U M P G h v v).re = 0) (i : Fin 3) (l : ℕ)
    (hl : 0 < l) : P (M i l v) = M i l v := by
  by_cases hh : l ≤ h
  · have he := (C.testA v).2.mp hz (i, l) (mem_modes.mpr ⟨hl, hh⟩)
    exact (sub_eq_zero.mp (show M i l v - P (M i l v) = 0 from he)).symm
  · rw [C.cutoff v v.property i l (lt_of_not_ge hh), map_zero]

theorem lower_zero (v : U) (hz : (b U M P G h v v).re = 0) (i : Fin 3) (l : ℕ)
    (hl : 0 < l) : P (M i l v) = 0 := by
  by_cases hh : l ≤ h
  · exact (C.testB v).2.mp hz (i, l) (mem_modes.mpr ⟨hl, hh⟩)
  · rw [C.cutoff v v.property i l (lt_of_not_ge hh), map_zero]

theorem energy_positive (v : U) (hv : v ≠ 0) :
    0 < (a U M P G h v v).re + (b U M P G h v v).re := by
  have ha := (C.testA v).1
  have hb := (C.testB v).1
  refine lt_of_le_of_ne (add_nonneg ha hb) fun hz => ?_
  obtain ⟨hva, hvb⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp hz.symm
  apply hv
  apply Subtype.ext
  refine C.joint v v.property ?_
  intro i l hl
  exact (C.upper_zero v hva i l hl).symm.trans (C.lower_zero v hvb i l hl)

/-- All hypotheses of the finite-dimensional sign criterion are consequences
of the projected current data on the ambient space. -/
theorem toLayerSign :
    LayerSign m h (fun x y : U => G x y) (a U M P G h) (b U M P G h)
      ((projectedX M P h).restrict C.stableX)
      ((M 0 0).restrict (C.horizontal 0)) ((M 1 0).restrict (C.horizontal 1))
      ((M 2 0).restrict (C.horizontal 2)) where
  hermitian := C.hermitian.restrict U
  hermitianA := weightedEnergy_hermitian (h := h) (inc := U.subtype)
    (L := upper P (posMode M)) (d := sugawaraWeight) C.hermitian
  hermitianB := weightedEnergy_hermitian (h := h) (inc := U.subtype)
    (L := lower P (posMode M)) (d := sugawaraWeight) C.hermitian.neg
  separates v hv := Subtype.ext (C.separates v v.property fun y hy => hv ⟨y, hy⟩)
  nonnegA v := (C.testA v).1
  nonnegB v := (C.testB v).1
  joint := C.energy_positive
  adjF x y := C.zero_adj 1 x y
  energyAdjF := C.energy_adj 1
  adjH x y := C.zero_adj 2 x y
  energyAdjH := C.energy_adj 2
  lower x := Subtype.ext (current_hf C.law (C.central_zero 2 1) x)
  adjX v w := C.pairing.lower_energy (C.stablePrefix.toPrefix h) v (C.orth w w.property)
  square v := projected_nonneg (C.current_at v) (C.stablePrefix.toPrefix h) C.pairing
    (fun i => (colour_weight_pos i).le) (C.pair_nonneg v v.property)
  sugawara v r _ hf hh w := by
    have hf' : M 1 0 v = 0 := congrArg Subtype.val hf
    have hh' : M 2 0 v = (r : ℂ) • (v : V) := congrArg Subtype.val hh
    change energy (upper P (posMode M)) h sugawaraWeight G v w -
      energy (lower P (posMode M)) h sugawaraWeight (-G) v w =
        (chargeGap m h r : ℂ) * G v w
    rw [C.pairing.split_energy (C.stablePrefix.toPrefix h)]
    change G (contraction M h v) w = _
    rw [contraction_lowest C.law (C.central_zero 0 1) hf' hh' (C.sugawara v v.property),
      C.hermitian.smul_left, Complex.conj_ofReal]
  socle v c hv hf hh hz := C.socle v v.property c (fun e => hv (Subtype.ext e))
    (congrArg Subtype.val hf) (congrArg Subtype.val hh) (C.upper_zero v hz)
  cokernel v hz := Subtype.ext (C.cokernel v v.property (C.lower_zero v hz))

/-- The inductive sign theorem for an arbitrary finite-dimensional layer
of a current module. No positivity hypothesis on the current weight occurs. -/
theorem positive [FiniteDimensional ℂ U] (hh : 0 < h) (x : V) (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ G x x = (r : ℂ) :=
  C.toLayerSign.positive_real hh ⟨x, hx⟩ fun h0 => hne (congrArg Subtype.val h0)

end ProjectedCurrent
end Lowest
end Atlas28
end
