module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Abel

/-!
# Two adjacent affine layers and the square identity

This is the local calculation in (4)–(5) of the filtered-sign proof. The maps
`A` and `D` preserve the upper and lower layers, respectively. The lowering
component is `B`, and `E` uses the dual current basis in the raising component.
Thus a Cartan mode with squared length two contributes half a negative mode
to `E`. In a compact orthonormal basis, all the weights `d` are one.

The input equations are localized at one vector. In particular the mixed
commutator is needed only after the lowering action. Its two summands need
the whole rectangular range of positive indices, even if their sum of mode
numbers exceeds the initial weight.
-/

@[expose] public section

noncomputable section
namespace Atlas28.Square

open Finset

/-- Positive modes up to the initial weight, including every current colour. -/
def modes (ι : Type*) [Fintype ι] (h : ℕ) : Finset (ι × ℕ) :=
  (univ : Finset ι) ×ˢ Icc 1 h

variable {ι V W : Type*} [Fintype ι]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

@[simp] theorem mem_modes {h : ℕ} {i : ι × ℕ} :
    i ∈ modes ι h ↔ 1 ≤ i.2 ∧ i.2 ≤ h := by
  simp [modes]

/-- Shift the mode number. Only the translated term has a vanishing tail. -/
theorem shift_sum {M : Type*} [AddCommMonoid M] (h n : ℕ) (g : ℕ → ℕ → M)
    (hz : ∀ r, h < n + r → g r (n + r) = 0) :
    (∑ l ∈ Icc 1 h, if n < l then g (l - n) l else 0) =
      ∑ r ∈ Icc 1 h, g r (n + r) := by
  rw [← sum_filter]
  calc
    _ = ∑ r ∈ Icc 1 h with n + r ≤ h, g r (n + r) := by
      refine sum_bij (fun l _ => l - n) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_filter, mem_Icc] at hl ⊢
        omega
      · intro l hl k hk he
        simp only [mem_filter, mem_Icc] at hl hk
        omega
      · intro r hr
        simp only [mem_filter, mem_Icc] at hr
        refine ⟨n + r, ?_, ?_⟩
        · simp only [mem_filter, mem_Icc]
          omega
        · omega
      · intro l hl
        simp only [mem_filter, mem_Icc] at hl
        rw [Nat.add_sub_of_le hl.2.le]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro r hr hout
      exact hz r (lt_of_not_ge fun he => hout (mem_filter.mpr ⟨hr, he⟩))

variable (A : ι → ℕ → Module.End ℂ V) (D : ι → ℕ → Module.End ℂ W)
variable (B : ι → ℕ → V →ₗ[ℂ] W) (E : ι → ℕ → W →ₗ[ℂ] V)
variable (f : ι → ι → ι → ℂ) (h : ℕ) (v : V)

/-- Upper-layer endomorphism obtained by lowering and then raising. -/
def X (h : ℕ) : Module.End ℂ V :=
  ∑ u ∈ modes ι h, (E u.1 u.2).comp (B u.1 u.2)

theorem X_apply :
    X B E h v = ∑ u ∈ modes ι h, E u.1 u.2 (B u.1 u.2 v) := by
  simp only [X, LinearMap.sum_apply, LinearMap.comp_apply]

/-- Antisymmetric component of two successive positive currents. -/
def F (i u : ι × ℕ) : W :=
  B u.1 u.2 (A i.1 i.2 v) - B i.1 i.2 (A u.1 u.2 v)

theorem F_swap (i u : ι × ℕ) : F A B v u i = -F A B v i u := by
  rw [F, F, neg_sub]

/-- Lie bracket contribution to the component lowering by one. -/
def bracket (i u : ι × ℕ) : W :=
  ∑ c : ι, f i.1 u.1 c • B c (i.2 + u.2) v

/-- The negative of the mixed commutator on the lowered vector.
The two colour indices are transposed for the dual basis. -/
def correction (i u : ι × ℕ) : V :=
  if i.2 < u.2 then
    ∑ c : ι, f i.1 c u.1 • E c (u.2 - i.2) (B u.1 u.2 v)
  else 0

/-- Local components of the two current commutators and of the Sugawara
identity, together with vanishing of positive modes above the weight. -/
structure LocalRelations : Prop where
  positive : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h,
    D i.1 i.2 (B u.1 u.2 v) + B i.1 i.2 (A u.1 u.2 v) -
      D u.1 u.2 (B i.1 i.2 v) - B u.1 u.2 (A i.1 i.2 v) = bracket B f v i u
  mixed : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h,
    A i.1 i.2 (E u.1 u.2 (B u.1 u.2 v)) - E u.1 u.2 (D i.1 i.2 (B u.1 u.2 v)) =
      -correction B E f v i u
  cross : ∀ i ∈ modes ι h, (∑ u ∈ modes ι h, E u.1 u.2 (D u.1 u.2 (B i.1 i.2 v))) = 0
  cutoff : ∀ (a : ι) (l : ℕ), h < l → B a l v = 0

/-- Equation (4) in its commutator form. -/
theorem F_eq (R : LocalRelations A D B E f h v)
    {i u : ι × ℕ} (hi : i ∈ modes ι h) (hu : u ∈ modes ι h) :
    F A B v i u =
      D i.1 i.2 (B u.1 u.2 v) - D u.1 u.2 (B i.1 i.2 v) - bracket B f v i u := by
  rw [F, ← R.positive i hi u hu]
  abel

/-- Reindex the mixed term by `l = n + r` and switch the two colour indices.
The proof uses only the cutoff on `B` at the initial vector. -/
theorem sum_correction (cutoff : ∀ (a : ι) (l : ℕ), h < l → B a l v = 0)
    (i : ι × ℕ) :
    (∑ u ∈ modes ι h, correction B E f v i u) =
      ∑ u ∈ modes ι h, E u.1 u.2 (bracket B f v i u) := by
  let g : ℕ → ℕ → V := fun r l =>
    ∑ b : ι, ∑ c : ι, f i.1 c b • E c r (B b l v)
  calc
    _ = ∑ l ∈ Icc 1 h, if i.2 < l then g (l - i.2) l else 0 := by
      rw [modes, sum_product_right]
      refine sum_congr rfl ?_
      intro l _
      by_cases hl : i.2 < l <;> simp [correction, g, hl]
    _ = ∑ r ∈ Icc 1 h, g r (i.2 + r) := by
      apply shift_sum
      intro r hr
      have hz (b : ι) : B b (i.2 + r) v = 0 := cutoff b _ hr
      simp only [g, hz, map_zero, smul_zero, sum_const_zero]
    _ = _ := by
      rw [modes, sum_product_right]
      refine sum_congr rfl ?_
      intro r _
      simp only [g, bracket, map_sum, map_smul]
      exact sum_comm

/-- Contract (4) against the raising modes. The mixed correction is retained
at every index before summation, including `i.2 + u.2 > h`. -/
theorem contraction (R : LocalRelations A D B E f h v)
    {i : ι × ℕ} (hi : i ∈ modes ι h) :
    (∑ u ∈ modes ι h, E u.1 u.2 (F A B v i u)) = A i.1 i.2 (X B E h v) := by
  calc
    _ = ∑ u ∈ modes ι h, (A i.1 i.2 (E u.1 u.2 (B u.1 u.2 v)) +
          correction B E f v i u - E u.1 u.2 (D u.1 u.2 (B i.1 i.2 v)) -
          E u.1 u.2 (bracket B f v i u)) := by
      refine sum_congr rfl ?_
      intro u hu
      have he : E u.1 u.2 (D i.1 i.2 (B u.1 u.2 v)) =
          A i.1 i.2 (E u.1 u.2 (B u.1 u.2 v)) + correction B E f v i u := by
        rw [← sub_neg_eq_add, ← R.mixed i hi u hu]
        abel
      rw [F_eq A D B E f h v R hi hu, map_sub, map_sub, he]
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, R.cross i hi, sub_zero,
        sum_correction B E f h v R.cutoff i, add_sub_cancel_right, X_apply, map_sum]

/-- Weighted polarization of an antisymmetrization. Only additivity in the
two variables is used, so the real part of a Hermitian form suffices. -/
theorem half_square {κ : Type*} (s : Finset κ) (w : κ → ℝ) (T : κ → κ → W)
    (K : W → W → ℝ)
    (hL : ∀ x y z, K (x + y) z = K x z + K y z)
    (hR : ∀ x y z, K x (y + z) = K x y + K x z) :
    (∑ i ∈ s, ∑ u ∈ s, w i * w u *
        K (T i u - T u i) (T i u - T u i)) / 2 =
      ∑ i ∈ s, ∑ u ∈ s, w i * w u * K (T i u - T u i) (T i u) := by
  let P : κ → κ → ℝ := fun i u => w i * w u * K (T i u - T u i) (T i u)
  have negL (x y : W) : K (-x) y = -K x y :=
    map_neg (AddMonoidHom.mk' (fun a => K a y) (fun a b => hL a b y)) x
  have subR (x y z : W) : K x (y - z) = K x y - K x z :=
    map_sub (AddMonoidHom.mk' (K x) (hR x)) y z
  have flip : (∑ i ∈ s, ∑ u ∈ s, P u i) = ∑ i ∈ s, ∑ u ∈ s, P i u := sum_comm
  calc
    _ = (∑ i ∈ s, ∑ u ∈ s, (P i u + P u i)) / 2 := by
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
      dsimp only [P]
      rw [subR, show T u i - T i u = -(T i u - T u i) from (neg_sub _ _).symm, negL]
      ring
    _ = _ := by
      simp only [sum_add_distrib]
      rw [flip]
      change ((∑ i ∈ s, ∑ u ∈ s, P i u) + (∑ i ∈ s, ∑ u ∈ s, P i u)) / 2 =
        ∑ i ∈ s, ∑ u ∈ s, P i u
      ring

variable (d : ι → ℝ) (G : V → V → ℝ) (K : W → W → ℝ)

/-- The signed forms restricted to the two layers and the only instance
of the adjoint identity that enters the square calculation. -/
structure AdjointAt : Prop where
  addG : ∀ x y z, G (x + y) z = G x z + G y z
  addKL : ∀ x y z, K (x + y) z = K x z + K y z
  addKR : ∀ x y z, K x (y + z) = K x y + K x z
  adj : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h,
    d u.1 * K (F A B v i u) (B u.1 u.2 (A i.1 i.2 v)) =
      -G (E u.1 u.2 (F A B v i u)) (A i.1 i.2 v)

/-- Equation (5), in the convention that the dual-basis normalization is
already included in `E`. Neither form is assumed definite here. -/
theorem square_identity (R : LocalRelations A D B E f h v)
    (J : AdjointAt A B E h v d G K) :
    (∑ i ∈ modes ι h, ∑ u ∈ modes ι h,
      d i.1 * d u.1 * K (F A B v i u) (F A B v i u)) / 2 =
      -(∑ i ∈ modes ι h, d i.1 * G (A i.1 i.2 (X B E h v)) (A i.1 i.2 v)) := by
  calc
    _ = ∑ i ∈ modes ι h, ∑ u ∈ modes ι h,
        d i.1 * d u.1 * K (F A B v i u) (B u.1 u.2 (A i.1 i.2 v)) :=
      half_square (modes ι h) (fun i => d i.1)
        (fun i u => B u.1 u.2 (A i.1 i.2 v)) K J.addKL J.addKR
    _ = _ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have hh : (∑ u ∈ modes ι h, G (E u.1 u.2 (F A B v i u)) (A i.1 i.2 v)) =
          G (A i.1 i.2 (X B E h v)) (A i.1 i.2 v) := by
        rw [← contraction A D B E f h v R hi]
        exact (map_sum (AddMonoidHom.mk' (fun x => G x (A i.1 i.2 v))
          (fun x y => J.addG x y _)) (fun u => E u.1 u.2 (F A B v i u)) (modes ι h)).symm
      rw [← hh, Finset.mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro u hu
      rw [mul_assoc, J.adj i hi u hu, mul_neg]

/-- Signed inequality for (6). Positivity is needed only on the vectors
`F i u` in strictly lower weights. -/
theorem neg_energy_nonneg (R : LocalRelations A D B E f h v)
    (J : AdjointAt A B E h v d G K) (hd : ∀ a, 0 ≤ d a)
    (hlower : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h, 0 ≤ K (F A B v i u) (F A B v i u)) :
    0 ≤ -(∑ i ∈ modes ι h, d i.1 * G (A i.1 i.2 (X B E h v)) (A i.1 i.2 v)) := by
  rw [← square_identity A D B E f h v d G K R J]
  exact div_nonneg (sum_nonneg fun i hi => sum_nonneg fun u hu =>
    mul_nonneg (mul_nonneg (hd i.1) (hd u.1)) (hlower i hi u hu)) (by norm_num)

end Atlas28.Square
end
