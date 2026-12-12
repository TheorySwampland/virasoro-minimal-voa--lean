module

public import Atlas28.SquareProjection
public import Mathlib.Algebra.Module.BigOperators

/-!
# Current algebra input for the square identity

The operator convention agrees with `VOA.AffineVOA.current_comm` in LeanVOA
(faedf8eb). The central term is kept for every pair of modes, with arbitrary
coefficient `z a b m`. Dual colours absorb the normalization of the negative
currents. In the Chevalley basis the colour involution exchanges E and F,
and the weights of E, F, H are 1, 1, 1/2.
-/

@[expose] public section
noncomputable section
namespace Atlas28.Square

open Finset

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
variable (M : ι → ℤ → Module.End ℂ V) (s : ι → ι) (d : ι → ℝ)
variable (f : ι → ι → ι → ℂ) (z : ι → ι → ℤ → ℂ) (P : Module.End ℂ V)

/-- Positive-index family, including zero for statements of stability. -/
def posMode (a : ι) (n : ℕ) : Module.End ℂ V := M a (n : ℤ)

/-- The negative mode for the basis vector dual to colour `a`. -/
def negMode (a : ι) (n : ℕ) : Module.End ℂ V := (d a : ℂ) • M (s a) (-(n : ℤ))

theorem negMode_apply (a : ι) (n : ℕ) (x : V) :
    negMode M s d a n x = (d a : ℂ) • M (s a) (-(n : ℤ)) x := rfl

/-- Ordinary basis and dual basis have opposite transposed adjoint actions. -/
structure DualColours : Prop where
  invol : Function.Involutive s
  compat : ∀ a b c, (d b : ℂ) * f a (s b) (s c) = -(f a c b * (d c : ℂ))

/-- Pointwise form of the affine current commutator on the actual space. -/
def CurrentLaw : Prop :=
  ∀ (a b : ι) (m n : ℤ) (x : V), M a m (M b n x) - M b n (M a m x) =
    (∑ c : ι, f a b c • M c (m + n) x) + if m + n = 0 then z a b m • x else 0

/-- A projection whose image is preserved by every nonnegative mode. -/
structure StablePrefix : Prop where
  idem : ∀ x, P (P x) = P x
  stable : ∀ a (m : ℤ), 0 ≤ m → ∀ x, P x = x → P (M a m x) = M a m x

variable {M s d f z P}

theorem StablePrefix.toPrefix (R : StablePrefix M P) (h : ℕ) : Prefix P (posMode M) h where
  idem := R.idem
  stable i _ := R.stable i.1 i.2 (by omega)

/-- The Casimir part of the energy identity preserves the prefix, independently
of the scalar multiplying it. -/
theorem StablePrefix.casimir (R : StablePrefix M P) (s : ι → ι) (d : ι → ℝ)
    {x : V} (hx : P x = x) :
    P (∑ a : ι, (d a : ℂ) • M (s a) 0 (M a 0 x)) =
       ∑ a : ι, (d a : ℂ) • M (s a) 0 (M a 0 x) := by
  rw [map_sum]
  refine sum_congr rfl ?_
  intro a _
  rw [map_smul, R.stable (s a) 0 le_rfl _ (R.stable a 0 le_rfl _ hx)]

/-- It suffices to know Sugawara on a single lower-weight vector. -/
theorem StablePrefix.sugawara (R : StablePrefix M P) (s : ι → ι) (d : ι → ℝ)
    {x y : V} (hx : P x = x) {α β : ℂ}
    (hs : y = α • x + β • (∑ a : ι, (d a : ℂ) • M (s a) 0 (M a 0 x))) :
    P y = y := by
  rw [hs, map_add, map_smul, map_smul, hx, R.casimir s d hx]

/-- No central term survives when the sum of the two indices is positive. -/
theorem CurrentLaw.pos (C : CurrentLaw M f z) (a b : ι) (n l : ℕ) (hnl : 0 < n + l)
    (x : V) :
    posMode M a n (posMode M b l x) - posMode M b l (posMode M a n x) =
      ∑ c : ι, f a b c • posMode M c (n + l) x := by
  have hn : (n : ℤ) + (l : ℤ) ≠ 0 := by omega
  simpa only [posMode, if_neg hn, add_zero, Nat.cast_add] using C a b n l x

/-- The mixed commutator for strictly negative total index, expressed in
the dual basis. This includes the case of a horizontal mode on the left. -/
theorem CurrentLaw.mixed_lt (C : CurrentLaw M f z) (D : DualColours s d f)
    (a b : ι) {n l : ℕ} (hlt : n < l) (x : V) :
    posMode M a n (negMode M s d b l x) - negMode M s d b l (posMode M a n x) =
      -(∑ c : ι, f a c b • negMode M s d c (l - n) x) := by
  have hn : (n : ℤ) + -(l : ℤ) ≠ 0 := by omega
  have ht : (n : ℤ) + -(l : ℤ) = -((l - n : ℕ) : ℤ) := by omega
  simp only [posMode, negMode_apply, map_smul]
  rw [← smul_sub, C a (s b), if_neg hn, add_zero, ht, Finset.smul_sum, ← sum_neg_distrib]
  symm
  refine sum_bij (fun c _ => s c) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro c _ e _ he
    exact D.invol.injective he
  · intro c _
    exact ⟨s c, mem_univ _, D.invol c⟩
  · intro c _
    rw [smul_smul, smul_smul, D.compat, neg_smul]

/-- For nonnegative total index the mixed commutator preserves the prefix.
At equality this follows for the scalar central term too. -/
theorem CurrentLaw.mixed_ge (C : CurrentLaw M f z) (R : StablePrefix M P)
    (s : ι → ι) (d : ι → ℝ) (a b : ι) {n l : ℕ} (hle : l ≤ n)
    {x : V} (hx : P x = x) :
    let y := posMode M a n (negMode M s d b l x) - negMode M s d b l (posMode M a n x)
    P y = y := by
  have hn : 0 ≤ (n : ℤ) + -(l : ℤ) := by omega
  have he :
      P (∑ c : ι, f a (s b) c • M c ((n : ℤ) + -(l : ℤ)) x) =
        ∑ c : ι, f a (s b) c • M c ((n : ℤ) + -(l : ℤ)) x := by
    rw [map_sum]
    refine sum_congr rfl ?_
    intro c _
    rw [map_smul, R.stable c _ hn x hx]
  simp only [posMode, negMode_apply]
  rw [map_smul, ← smul_sub, C a (s b), map_smul, map_add, he]
  split <;> simp only [map_smul, hx, map_zero]

/-- Supply both commutators for the projected square identity. The remaining
vector input is the cutoff and the preservation given by Sugawara. -/
theorem CurrentLaw.at_vector (C : CurrentLaw M f z) (D : DualColours s d f)
    (R : StablePrefix M P) (h : ℕ) (v : V)
    (hs : ∀ i ∈ modes ι h,
      let y := X (posMode M) (negMode M s d) h (P (M i.1 i.2 v))
      P y = y)
    (hc : ∀ a (l : ℕ), h < l → M a l v = 0) :
    CurrentAt P (posMode M) (negMode M s d) f h v where
  positive i hi u _ := by
    have hh := (mem_modes.mp hi).1
    exact C.pos i.1 u.1 i.2 u.2 (by omega) v
  mixed_lt i _ u _ hlt := C.mixed_lt D i.1 u.1 hlt _
  mixed_ge i _ u _ hle := C.mixed_ge R s d i.1 u.1 hle (R.idem _)
  sugawara := hs
  cutoff := hc

/-- Pass from the ordinary current adjoint to the dual-basis convention. -/
theorem pairing_of_current (M : ι → ℤ → Module.End ℂ V) (s : ι → ι)
    (d : ι → ℝ) (P : Module.End ℂ V) (h : ℕ) (G : V → V → ℂ)
    (hl : ∀ x y z, G (x + y) z = G x z + G y z)
    (hr : ∀ x y z, G x (y + z) = G x y + G x z)
    (hreal : ∀ (r : ℝ) x y, G ((r : ℂ) • x) y = (r : ℂ) * G x y)
    (hp : ∀ x y, G (P x) y = G x (P y))
    (ha : ∀ a (n : ℤ) x y, G x (M a n y) = G (M (s a) (-n) x) y) :
    Pairing P (posMode M) (negMode M s d) h d G where
  addL := hl
  addR := hr
  self := hp
  adj i _ x y := by rw [posMode, negMode_apply, hreal, ha]

end Atlas28.Square
end
