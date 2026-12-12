module

public import Atlas28.Lowest
public import Atlas28.Square
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of a layer from the current calculation

The two forms `a,b` are the lower-weight energies of the components preserving
and lowering the filtration. The sign argument uses only the two kernel
implications on lowest vectors. It never divides by the Casimir gap, so the
resonant case is included.
-/

@[expose] public section
noncomputable section

namespace Atlas28

open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Hermitian forms are closed under pointwise addition. -/
theorem HermitianData.add {a b : V → V → ℂ} (ha : HermitianData a) (hb : HermitianData b) :
    HermitianData (fun x y => a x y + b x y) where
  symm x y := by rw [star_add, ha.symm, hb.symm]
  add_right x y z := by rw [ha.add_right, hb.add_right]; ring
  smul_right c x y := by rw [ha.smul_right, hb.smul_right, mul_add]

namespace Lowest

/-- The affine denominator is `2m+1`. At charge `-2j` the zero-current term is `j(j+1)`. -/
def gap (m h j : ℕ) : ℝ := 2 * (h : ℝ) / (2 * m + 1) - j * ((j : ℝ) + 1)

theorem gap_cast (m h j : ℕ) :
    (gap m h j : ℂ) =
      2 / ((2 * m + 1 : ℕ) : ℂ) * h - j * ((j : ℂ) + 1) := by
  unfold gap
  push_cast
  ring

theorem gap_neg {m h j : ℕ}
    (ht : 2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))) :
    gap m h j < 0 := by
  refine sub_neg.mpr ((div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 1)).mpr ?_)
  rw [mul_comm (j * ((j : ℝ) + 1))]
  exact ht

theorem gap_pos_of_zero {m h j : ℕ} (hh : 0 < h) (hj : j = 0) : 0 < gap m h j := by
  subst j
  simp only [gap, Nat.cast_zero, zero_mul, sub_zero]
  positivity

/-- Half the Casimir of a lowest vector of real charge `r` is `r²/4 - r/2`.
Keeping the charge real until a current kernel is reached avoids a separate
hypothesis describing the horizontal spectrum of the simple quotient. -/
def chargeGap (m h : ℕ) (r : ℝ) : ℝ :=
  2 * (h : ℝ) / (2 * m + 1) - (r ^ 2 / 4 - r / 2)

theorem chargeGap_cast (m h : ℕ) (r : ℝ) :
    (chargeGap m h r : ℂ) =
      2 / ((2 * m + 1 : ℕ) : ℂ) * h - ((r : ℂ) ^ 2 / 4 - (r : ℂ) / 2) := by
  unfold chargeGap
  push_cast
  ring

theorem chargeGap_at_spin (m h j : ℕ) :
    chargeGap m h (-(2 * (j : ℝ))) = gap m h j := by
  unfold chargeGap gap
  ring

theorem chargeGap_neg {m h : ℕ} {r : ℝ}
    (hs : ∃ j : ℕ, (r : ℂ) = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))) :
    chargeGap m h r < 0 := by
  obtain ⟨j, hj, ht⟩ := hs
  have hr : r = -(2 * (j : ℝ)) := by
    apply Complex.ofReal_injective
    push_cast
    exact hj
  rw [hr, chargeGap_at_spin]
  exact gap_neg ht

theorem chargeGap_pos {m h : ℕ} {r : ℝ} (hh : 0 < h)
    {v : V} (hv : v ≠ 0) (hz : (r : ℂ) • v = 0) : 0 < chargeGap m h r := by
  have hr : r = 0 := Complex.ofReal_eq_zero.mp ((smul_eq_zero_iff_left hv).mp hz)
  rw [hr]
  simpa only [Nat.cast_zero, mul_zero, neg_zero] using
    (show 0 < chargeGap m h (-(2 * ((0 : ℕ) : ℝ))) by
      rw [chargeGap_at_spin]
      exact gap_pos_of_zero hh rfl)

/-- The algebraic step in (6). Multiplication by `-2θ` avoids division altogether. -/
theorem scaled_X {G a b : V → V → ℂ} {X : Module.End ℂ V} {v : V} {θ t : ℝ}
    (hG : HermitianData G) (hnd : ∀ u, (∀ w, G u w = 0) → u = 0)
    (hX : ∀ w, G (X v) w = -b v w)
    (he : ∀ w, G v w = (θ : ℂ) * (a v w + b v w))
    (hs : ∀ w, a v w - b v w = (t : ℂ) * G v w) :
    ((2 * -θ : ℝ) : ℂ) • X v = ((1 - t * θ : ℝ) : ℂ) • v := by
  apply sub_eq_zero.mp
  apply hnd
  intro w
  rw [sub_eq_add_neg, hG.add_left, hG.neg_left, hG.smul_left, hG.smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, hX]
  calc
    _ = -(θ : ℂ) * (a v w - b v w - (t : ℂ) * G v w) := by
      rw [he]
      push_cast
      ring
    _ = 0 := by rw [hs, sub_self, mul_zero]

/-- Equation (5) rules out a negative common direction. The two endpoint
implications exclude the cases in which one of the energies is zero. -/
theorem negative_impossible {G a b : V → V → ℂ} {X : Module.End ℂ V} {v : V} {θ t : ℝ}
    (hG : HermitianData G) (ha : HermitianData a)
    (hnd : ∀ u, (∀ w, G u w = 0) → u = 0)
    (ha0 : 0 ≤ (a v v).re) (hb0 : 0 ≤ (b v v).re)
    (hp : 0 < (a v v).re + (b v v).re)
    (hX : ∀ w, G (X v) w = -b v w) (hSq : 0 ≤ -(a (X v) v).re)
    (hθ : θ < 0) (he : ∀ w, G v w = (θ : ℂ) * (a v w + b v w))
    (hs : ∀ w, a v w - b v w = (t : ℂ) * G v w)
    (hA : (a v v).re = 0 → t < 0) (hB : (b v v).re = 0 → 0 < t) : False := by
  have he' := congrArg Complex.re (he v)
  rw [Complex.re_ofReal_mul, Complex.add_re] at he'
  have hs' := congrArg Complex.re (hs v)
  rw [Complex.sub_re, Complex.re_ofReal_mul] at hs'
  have hneg : (G v v).re < 0 := by
    rw [he']
    exact mul_neg_of_neg_of_pos hθ hp
  have hap : 0 < (a v v).re := by
    refine lt_of_le_of_ne ha0 fun hz => ?_
    have ht := mul_pos_of_neg_of_neg (hA hz.symm) hneg
    rw [← hs', ← hz, zero_sub] at ht
    exact (neg_nonpos.mpr hb0).not_gt ht
  have hbp : 0 < (b v v).re := by
    refine lt_of_le_of_ne hb0 fun hz => ?_
    have ht := mul_neg_of_pos_of_neg (hB hz.symm) hneg
    rw [← hs', ← hz, sub_zero] at ht
    exact ha0.not_gt ht
  have hcoeff : 0 < 1 - t * θ := by
    refine sub_pos.mpr (lt_of_mul_lt_mul_right ?_ hp.le)
    rw [mul_assoc, ← he', ← hs', one_mul]
    linarith only [hbp]
  have hv := scaled_X hG hnd hX he hs
  have hpair := congrArg (fun z => a z v) hv
  change a (((2 * -θ : ℝ) : ℂ) • X v) v = a (((1 - t * θ : ℝ) : ℂ) • v) v at hpair
  rw [ha.smul_left, ha.smul_left, Complex.conj_ofReal, Complex.conj_ofReal] at hpair
  have hr := congrArg Complex.re hpair
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hr
  have hnp : 2 * -θ * (a (X v) v).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (neg_nonneg.mpr hθ.le))
      (neg_nonneg.mp hSq)
  rw [hr] at hnp
  exact hnp.not_gt (mul_pos hcoeff hap)

/-- The data to be verified at a single positive weight and a single layer.
The ingredients involving spin are required only on lowest vectors. -/
structure LayerSign (m h : ℕ) (G a b : V → V → ℂ) (X E F H : Module.End ℂ V) : Prop where
  hermitian : HermitianData G
  hermitianA : HermitianData a
  hermitianB : HermitianData b
  separates : ∀ v, (∀ w, G v w = 0) → v = 0
  nonnegA : ∀ v, 0 ≤ (a v v).re
  nonnegB : ∀ v, 0 ≤ (b v v).re
  joint : ∀ v, v ≠ 0 → 0 < (a v v).re + (b v v).re
  adjF : ∀ x y, G (F x) y = G x (E y)
  energyAdjF : ∀ x y, a (F x) y + b (F x) y = a x (E y) + b x (E y)
  adjH : ∀ x y, G (H x) y = G x (H y)
  energyAdjH : ∀ x y, a (H x) y + b (H x) y = a x (H y) + b x (H y)
  lower : ∀ x, H (F x) = F (H x) - (2 : ℂ) • F x
  adjX : ∀ v w, G (X v) w = -b v w
  square : ∀ v, 0 ≤ -(a (X v) v).re
  sugawara : ∀ (v : V) (r : ℝ), v ≠ 0 → F v = 0 → H v = (r : ℂ) • v →
    ∀ w, a v w - b v w = (chargeGap m h r : ℂ) * G v w
  socle : ∀ (v : V) (c : ℂ), v ≠ 0 → F v = 0 → H v = c • v →
    (a v v).re = 0 → ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))
  cokernel : ∀ v, (b v v).re = 0 → H v = 0

/-- The signed form is positive on the full layer, including the zero Casimir gap. -/
theorem LayerSign.positive [FiniteDimensional ℂ V] {m h : ℕ} {G a b : V → V → ℂ}
    {X E F H : Module.End ℂ V} (s : LayerSign m h G a b X E F H) (hh : 0 < h) :
    ∀ v, v ≠ 0 → 0 < (G v v).re := by
  by_contra hbad
  have hpos : ∀ v, v ≠ 0 → 0 < (a v v + b v v).re := by
    intro v hv
    rw [Complex.add_re]
    exact s.joint v hv
  obtain ⟨v, hv, θ, hθ, he, r, hF, hH⟩ := exists_negative_lowest_real
    s.hermitian (s.hermitianA.add s.hermitianB) s.separates hpos E F H
    s.adjF s.energyAdjF s.adjH s.energyAdjH s.lower hbad
  exact negative_impossible s.hermitian s.hermitianA s.separates
    (s.nonnegA v) (s.nonnegB v) (s.joint v hv) (s.adjX v) (s.square v) hθ he
    (s.sugawara v r hv hF hH) (fun hz => chargeGap_neg (s.socle v r hv hF hH hz))
    (fun hz => chargeGap_pos hh hv (hH.symm.trans (s.cokernel v hz)))

/-- The positive real value in the form expected by LeanVOA's `IsPosOn`. -/
theorem LayerSign.positive_real [FiniteDimensional ℂ V] {m h : ℕ} {G a b : V → V → ℂ}
    {X E F H : Module.End ℂ V} (s : LayerSign m h G a b X E F H) (hh : 0 < h)
    (v : V) (hv : v ≠ 0) : ∃ r : ℝ, 0 < r ∧ G v v = (r : ℂ) := by
  refine ⟨(G v v).re, s.positive hh v hv, ?_⟩
  exact (Complex.conj_eq_iff_re.mp (s.hermitian.symm v v)).symm

section Mode

variable {ι Z W : Type*} [Fintype ι]
variable [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Energy of a family of current components. The layer is included in
the ambient space by `inc`. The weights allow a dual, nonorthonormal basis. -/
def weightedEnergy (h : ℕ) (d : ι → ℝ) (S : W → W → ℂ) (inc : V →ₗ[ℂ] Z)
    (L : ι → ℕ → Z →ₗ[ℂ] W) (v w : V) : ℂ :=
  ∑ i ∈ Square.modes ι h, (d i.1 : ℂ) * S (L i.1 i.2 (inc v)) (L i.1 i.2 (inc w))

variable {h : ℕ} {d : ι → ℝ} {S : W → W → ℂ}
variable {inc : V →ₗ[ℂ] Z} {L : ι → ℕ → Z →ₗ[ℂ] W}

theorem weightedEnergy_re (v w : V) :
    (weightedEnergy h d S inc L v w).re =
      ∑ i ∈ Square.modes ι h, d i.1 * (S (L i.1 i.2 (inc v)) (L i.1 i.2 (inc w))).re := by
  simp only [weightedEnergy, Complex.re_sum, Complex.re_ofReal_mul]

theorem weightedEnergy_hermitian (hS : HermitianData S) :
    HermitianData (weightedEnergy h d S inc L) where
  symm x y := by
    rw [weightedEnergy, weightedEnergy, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, hS.symm, Complex.star_def, Complex.conj_ofReal, mul_comm]
  add_right x y z := by
    simp only [weightedEnergy, map_add, hS.add_right, mul_add, Finset.sum_add_distrib]
  smul_right c x y := by
    rw [weightedEnergy, weightedEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hS.smul_right, mul_left_comm]

/-- The only positivity test needed in an energy is on the actual lower-weight images. -/
theorem weightedEnergy_test (v : V) (hd : ∀ i, 0 < d i) (hS : HermitianData S)
    (hlower : ∀ i ∈ Square.modes ι h, L i.1 i.2 (inc v) ≠ 0 →
      0 < (S (L i.1 i.2 (inc v)) (L i.1 i.2 (inc v))).re) :
    0 ≤ (weightedEnergy h d S inc L v v).re ∧
      ((weightedEnergy h d S inc L v v).re = 0 ↔
        ∀ i ∈ Square.modes ι h, L i.1 i.2 (inc v) = 0) := by
  have hn : ∀ i ∈ Square.modes ι h, 0 ≤ d i.1 *
      (S (L i.1 i.2 (inc v)) (L i.1 i.2 (inc v))).re := by
    intro i hi
    by_cases hz : L i.1 i.2 (inc v) = 0
    · rw [hz, hS.zero_left, Complex.zero_re, mul_zero]
    · exact (mul_pos (hd i.1) (hlower i hi hz)).le
  rw [weightedEnergy_re]
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro hz i hi
    by_contra hne
    exact (mul_pos (hd i.1) (hlower i hi hne)).ne' (hz i hi)
  · intro hz i hi
    rw [hz i hi, hS.zero_left, Complex.zero_re, mul_zero]

/-- Convert the lowering adjoint to the second identity in (6). Only the
images of the current components enter the adjoint hypothesis. -/
theorem weightedEnergy_adjX {G : Z → Z → ℂ} {X : Module.End ℂ V}
    {E : ι → ℕ → W →ₗ[ℂ] Z} (v w : V) (hG : HermitianData G)
    (hX : inc (X v) = Square.X L E h (inc v))
    (hadj : ∀ i ∈ Square.modes ι h,
      G (E i.1 i.2 (L i.1 i.2 (inc v))) (inc w) =
        -((d i.1 : ℂ) * S (L i.1 i.2 (inc v)) (L i.1 i.2 (inc w)))) :
    G (inc (X v)) (inc w) = -weightedEnergy h d S inc L v w := by
  rw [hX, Square.X_apply, weightedEnergy, ← Finset.sum_neg_distrib]
  let f := AddMonoidHom.mk' (fun z => G z (inc w)) (fun z y => hG.add_left z y _)
  exact (map_sum f (fun i : ι × ℕ => E i.1 i.2 (L i.1 i.2 (inc v)))
      (Square.modes ι h)).trans (Finset.sum_congr rfl hadj)

/-- Apply the local square identity with the energy's actual complex normalization. -/
theorem weightedEnergy_square {G : Z → Z → ℂ} {K : W → W → ℝ}
    {A : ι → ℕ → Module.End ℂ Z} {D : ι → ℕ → Module.End ℂ W}
    {B : ι → ℕ → Z →ₗ[ℂ] W} {E : ι → ℕ → W →ₗ[ℂ] Z}
    {X : Module.End ℂ V} {f : ι → ι → ι → ℂ} (v : V)
    (hX : inc (X v) = Square.X B E h (inc v))
    (R : Square.LocalRelations A D B E f h (inc v))
    (J : Square.AdjointAt A B E h (inc v) d (fun x y => (G x y).re) K)
    (hd : ∀ i, 0 ≤ d i)
    (hlower : ∀ i ∈ Square.modes ι h, ∀ u ∈ Square.modes ι h,
      0 ≤ K (Square.F A B (inc v) i u) (Square.F A B (inc v) i u)) :
    0 ≤ -(weightedEnergy h d G inc A (X v) v).re := by
  rw [weightedEnergy_re, hX]
  exact Square.neg_energy_nonneg A D B E f h (inc v) d (fun x y => (G x y).re) K R J hd hlower

end Mode
end Lowest
end Atlas28
end
