module

public import Atlas28.Lowest

/-!
# Homogeneous layers in the ambient current module

Weights are integers and negative weight spaces will be zero. Using tests
at all strictly smaller filtration indices makes the zero step immediate.
The form uses LeanVOA's convention, conjugate-linear in the first slot.
-/

@[expose] public section
noncomputable section

namespace Atlas28

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {G : V → V → ℂ} (H : HermitianData G)
variable (R : ℕ → ℤ → Submodule ℂ V)

theorem HermitianData.zero_right (x : V) (hg : HermitianData G) : G x 0 = 0 := by
  rw [← hg.symm, hg.zero_left, star_zero]

/-- The orthogonal layer at step p inside one weight space. -/
def layer (H : HermitianData G) (R : ℕ → ℤ → Submodule ℂ V) (p : ℕ) (n : ℤ) :
    Submodule ℂ V where
  carrier := {x | x ∈ R p n ∧ ∀ i, i < p → ∀ y ∈ R i n, G y x = 0}
  zero_mem' := ⟨(R p n).zero_mem, fun _ _ y _ => H.zero_right y⟩
  add_mem' := by
    rintro x y ⟨hx, ox⟩ ⟨hy, oy⟩
    exact ⟨add_mem hx hy, fun i hi z hz => by
      rw [H.add_right, ox i hi z hz, oy i hi z hz, add_zero]⟩
  smul_mem' := by
    rintro a x ⟨hx, ox⟩
    exact ⟨Submodule.smul_mem _ _ hx, fun i hi y hy => by
      rw [H.smul_right, ox i hi y hy, mul_zero]⟩

theorem layer_le (p : ℕ) (n : ℤ) : layer H R p n ≤ R p n := fun _ hx => hx.1

theorem mem_layer_succ (hmono : ∀ i j n, i ≤ j → R i n ≤ R j n)
    {p : ℕ} {n : ℤ} {x : V} :
    x ∈ layer H R (p+1) n ↔ x ∈ R (p+1) n ∧ ∀ y ∈ R p n, G y x = 0 := by
  exact ⟨fun hx => ⟨hx.1, hx.2 p (Nat.lt_succ_self p)⟩,
    fun hx => ⟨hx.1, fun i hi y hy => hx.2 y (hmono i p n (Nat.le_of_lt_succ hi) hy)⟩⟩

/-- The sign-weighted form on the ambient module for one given layer. -/
def twist (G : V → V → ℂ) (p : ℕ) (x y : V) : ℂ := (-1 : ℂ) ^ p * G x y

theorem twist_re (G : V → V → ℂ) (p : ℕ) (x y : V) :
    (twist G p x y).re = (-1 : ℝ) ^ p * (G x y).re := by
  have hc : (-1 : ℂ)^p = (((-1 : ℝ)^p : ℝ) : ℂ) := by simp
  rw [twist, hc, Complex.re_ofReal_mul]

theorem twist_succ (G : V → V → ℂ) (p : ℕ) : twist G (p+1) = -twist G p := by
  funext x y
  simp [twist, pow_succ]

theorem twist_eq_zero (G : V → V → ℂ) (p : ℕ) (x y : V) :
    twist G p x y = 0 ↔ G x y = 0 := by
  simp [twist]

include H in
theorem hermitian_twist (p : ℕ) : HermitianData (twist G p) where
  symm x y := by
    rw [twist, twist, star_mul, H.symm, star_pow, star_neg, star_one, mul_comm]
  add_right x y z := by rw [twist, twist, twist, H.add_right, mul_add]
  smul_right a x y := by rw [twist, twist, H.smul_right, mul_left_comm]

theorem layer_twist (k p : ℕ) (n : ℤ) :
    layer (hermitian_twist H k) R p n = layer H R p n := by
  ext x
  change (x ∈ R p n ∧ ∀ i, i < p → ∀ y ∈ R i n, twist G k y x = 0) ↔
    (x ∈ R p n ∧ ∀ i, i < p → ∀ y ∈ R i n, G y x = 0)
  simp only [twist_eq_zero]

/-- Separation in the second slot, at each step of a fixed weight. -/
def SeparatedAt (G : V → V → ℂ) (R : ℕ → ℤ → Submodule ℂ V) (n : ℤ) : Prop :=
  ∀ p, ∀ x ∈ R p n, (∀ y ∈ R p n, G y x = 0) → x = 0

/-- The induction hypothesis on all layers at a fixed weight. -/
def SignedAt (H : HermitianData G) (R : ℕ → ℤ → Submodule ℂ V) (n : ℤ) : Prop :=
  ∀ p, ∀ x ∈ layer H R p n, x ≠ 0 → 0 < (twist G p x x).re

/-- Once the layer signs have been proved, the restricted radical vanishes.
This implication needs only monotonicity of the flag. -/
theorem SignedAt.separated {H : HermitianData G} {R : ℕ → ℤ → Submodule ℂ V}
    {n : ℤ} (hs : SignedAt H R n) (hm : ∀ i j, i ≤ j → R i n ≤ R j n) :
    SeparatedAt G R n := by
  intro p x hx ho
  by_contra hne
  have hl : x ∈ layer H R p n :=
    ⟨hx, fun i hi y hy => ho y (hm i p hi.le hy)⟩
  have hp := hs p x hl hne
  simp [twist, ho x hx] at hp

theorem SignedAt.real_value {H : HermitianData G} {R : ℕ → ℤ → Submodule ℂ V}
    {n : ℤ} (hs : SignedAt H R n) {p : ℕ} {x : V} (hx : x ∈ layer H R p n)
    (hne : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ twist G p x x = (r : ℂ) := by
  exact ⟨_, hs p x hx hne,
    (Complex.conj_eq_iff_re.mp ((hermitian_twist H p).symm x x)).symm⟩

end Atlas28
end
