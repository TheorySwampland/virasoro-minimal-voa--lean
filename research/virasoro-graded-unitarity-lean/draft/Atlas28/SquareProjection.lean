module

public import Atlas28.Square
public import Mathlib.Basic.Complex.BigOperators

/-!
# Obtaining the square identity from a single projection

Take the projection `P` onto the sum of the preceding filtration steps in
weights up to the induction bound. One can work inside the whole ambient
module. The complementary operator `Q P` need not project onto a single
layer on arbitrary inputs. On vectors of the current filtration step it
selects precisely the top component.

The hypothesis on the mixed current commutator is split according to
whether the mode difference is negative. At difference zero the zero mode
and the central term need only preserve the preceding step. The Sugawara
sum is used on a lowered vector, so neither its evaluation nor that of the
mixed commutator requires a weight above the induction bound.
-/

@[expose] public section

noncomputable section
namespace Atlas28.Square

open Finset

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
variable (P : Module.End ℂ V) (J N : ι → ℕ → Module.End ℂ V)
variable (f : ι → ι → ι → ℂ) (h : ℕ) (v : V) (d : ι → ℝ) (G : V → V → ℂ)

/-- Complementary projection. -/
def Q : Module.End ℂ V := 1 - P

theorem Q_apply (x : V) : Q P x = x - P x := rfl

/-- Component in the previous step. -/
def lower (a : ι) (n : ℕ) : Module.End ℂ V := P.comp (J a n)

/-- Component orthogonal to the previous step when `P` is self-adjoint. -/
def upper (a : ι) (n : ℕ) : Module.End ℂ V := (Q P).comp (J a n)

theorem lower_apply (a : ι) (n : ℕ) (x : V) : lower P J a n x = P (J a n x) := rfl

theorem upper_apply (a : ι) (n : ℕ) (x : V) : upper P J a n x = Q P (J a n x) := rfl

/-- Only stability under the positive modes is imposed on the image. -/
structure Prefix : Prop where
  idem : ∀ x, P (P x) = P x
  stable : ∀ i ∈ modes ι h, ∀ x, P x = x → P (J i.1 i.2 x) = J i.1 i.2 x

/-- The unprojected current identities needed at a single initial vector.
Here `J` is the positive current, `N` the negative current in the dual basis. -/
structure CurrentAt : Prop where
  positive : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h,
    J i.1 i.2 (J u.1 u.2 v) - J u.1 u.2 (J i.1 i.2 v) = bracket J f v i u
  mixed_lt : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h, i.2 < u.2 →
    let x := P (J u.1 u.2 v)
    J i.1 i.2 (N u.1 u.2 x) - N u.1 u.2 (J i.1 i.2 x) =
      -(∑ c : ι, f i.1 c u.1 • N c (u.2 - i.2) x)
  mixed_ge : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h, u.2 ≤ i.2 →
    let x := P (J u.1 u.2 v)
    let z := J i.1 i.2 (N u.1 u.2 x) - N u.1 u.2 (J i.1 i.2 x)
    P z = z
  sugawara : ∀ i ∈ modes ι h,
    let z := X J N h (P (J i.1 i.2 v))
    P z = z
  cutoff : ∀ (a : ι) (l : ℕ), h < l → J a l v = 0

/-- The form is signed for the upper layer. The lower layer takes the
opposite sign. A factor of `d` is already included in the negative mode. -/
structure Pairing : Prop where
  addL : ∀ x y z, G (x + y) z = G x z + G y z
  addR : ∀ x y z, G x (y + z) = G x y + G x z
  self : ∀ x y, G (P x) y = G x (P y)
  adj : ∀ i ∈ modes ι h, ∀ x y, (d i.1 : ℂ) * G x (J i.1 i.2 y) = G (N i.1 i.2 x) y

/-- The energy of the family of modes in the named pairing. -/
def energy (x y : V) : ℂ :=
  ∑ i ∈ modes ι h, (d i.1 : ℂ) * G (J i.1 i.2 x) (J i.1 i.2 y)

variable {P J N f h v d G}

theorem Prefix.orth (R : Prefix P J h) (x : V) : P (Q P x) = 0 := by
  rw [Q_apply, map_sub, R.idem, sub_self]

theorem Prefix.keep (R : Prefix P J h) {i : ι × ℕ} (hi : i ∈ modes ι h) (x : V) :
    Q P (J i.1 i.2 (Q P x)) = Q P (J i.1 i.2 x) := by
  have hzero : Q P (J i.1 i.2 (P x)) = 0 := by
    rw [Q_apply, R.stable i hi _ (R.idem x), sub_self]
  rw [Q_apply P x, map_sub, map_sub, hzero, sub_zero]

theorem Prefix.combine (R : Prefix P J h) {i : ι × ℕ} (hi : i ∈ modes ι h) (x : V) :
    J i.1 i.2 (P x) + P (J i.1 i.2 (Q P x)) = P (J i.1 i.2 x) := by
  rw [Q_apply, map_sub, map_sub, R.stable i hi _ (R.idem x)]
  abel

/-- Extract the two projected commutators of (4) and the vanishing cross
term. The operator on the previous step can be taken to be the original
positive current throughout. -/
theorem CurrentAt.project (C : CurrentAt P J N f h v) (R : Prefix P J h) :
    LocalRelations (upper P J) J (lower P J) (upper P N) f h v where
  positive i hi u hu := by
    simp only [upper_apply, lower_apply]
    rw [← sub_add_eq_sub_sub, R.combine hi, R.combine hu, ← map_sub, C.positive i hi u hu]
    simp only [bracket, lower_apply, map_sum, map_smul]
  mixed i hi u hu := by
    simp only [upper_apply, lower_apply]
    rw [R.keep hi, ← map_sub]
    by_cases hlt : i.2 < u.2
    · rw [C.mixed_lt i hi u hu hlt]
      simp only [correction, hlt, if_true, upper_apply, lower_apply, map_neg, map_sum, map_smul]
    · rw [Q_apply, C.mixed_ge i hi u hu (le_of_not_gt hlt), sub_self]
      simp only [correction, hlt, if_false, neg_zero]
  cross i hi := by
    simp only [upper_apply, lower_apply]
    rw [← map_sum, ← X_apply, Q_apply, C.sugawara i hi, sub_self]
  cutoff a l hl := by rw [lower_apply, C.cutoff a l hl, map_zero]

theorem Pairing.subL (H : Pairing P J N h d G) (x y z : V) :
    G (x - y) z = G x z - G y z :=
  map_sub (AddMonoidHom.mk' (fun t => G t z) (fun a b => H.addL a b z)) x y

theorem Pairing.subR (H : Pairing P J N h d G) (x y z : V) :
    G x (y - z) = G x y - G x z :=
  map_sub (AddMonoidHom.mk' (G x) (H.addR x)) y z

theorem Pairing.sumL (H : Pairing P J N h d G) {κ : Type*} (s : Finset κ)
    (z : κ → V) (w : V) : G (∑ i ∈ s, z i) w = ∑ i ∈ s, G (z i) w :=
  map_sum (AddMonoidHom.mk' (fun x => G x w) (fun x y => H.addL x y w)) z s

theorem Pairing.selfQ (H : Pairing P J N h d G) (x y : V) :
    G (Q P x) y = G x (Q P y) := by
  rw [Q_apply, Q_apply, H.subL, H.subR, H.self]

theorem Pairing.projected_adj (H : Pairing P J N h d G) {i : ι × ℕ}
    (hi : i ∈ modes ι h) {x y : V} (hx : P x = x) (hy : P y = 0) :
    (d i.1 : ℂ) * G x (lower P J i.1 i.2 y) = G (upper P N i.1 i.2 x) y := by
  rw [lower_apply, ← H.self, hx, H.adj i hi, upper_apply, H.selfQ, Q_apply, hy, sub_zero]

/-- The sign change between the two layers produces the minus sign in (5). -/
theorem Pairing.project (H : Pairing P J N h d G) (R : Prefix P J h) (v : V) :
    AdjointAt (upper P J) (lower P J) (upper P N) h v d
      (fun x y => (G x y).re) (fun x y => -(G x y).re) where
  addG x y z := by rw [H.addL, Complex.add_re]
  addKL x y z := by rw [H.addL, Complex.add_re]; ring
  addKR x y z := by rw [H.addR, Complex.add_re]; ring
  adj i _ u hu := by
    have hx : P (F (upper P J) (lower P J) v i u) = F (upper P J) (lower P J) v i u := by
      simp only [F, lower_apply, map_sub, R.idem]
    have hy : P (upper P J i.1 i.2 v) = 0 := R.orth _
    have ht := congrArg Complex.re (H.projected_adj hu hx hy)
    rw [Complex.re_ofReal_mul] at ht
    rw [mul_neg, ht]

/-- The finite vector-valued Sugawara sum paired against an arbitrary vector. -/
theorem Pairing.full_energy (H : Pairing P J N h d G) (x y : V) :
    energy J h d G x y = G (X J N h x) y := by
  rw [energy, X_apply, H.sumL]
  exact sum_congr rfl fun i hi => H.adj i hi _ _

/-- Orthogonal splitting of the energy, with opposite signs on adjacent layers. -/
theorem Pairing.split_energy (H : Pairing P J N h d G) (R : Prefix P J h) (x y : V) :
    energy (upper P J) h d G x y - energy (lower P J) h d (-G) x y =
      G (X J N h x) y := by
  have hs (a b : V) : G (Q P a) (Q P b) - (-G) (P a) (P b) = G a b := by
    simp only [Pi.neg_apply, Q_apply, H.subL, H.subR, H.self, R.idem]
    abel
  rw [← H.full_energy, energy, energy, energy, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [upper_apply, upper_apply, lower_apply, lower_apply, ← mul_sub, hs]

/-- The second equation of (6), on the upper component of the second slot. -/
theorem Pairing.lower_energy (H : Pairing P J N h d G) (R : Prefix P J h)
    (x : V) {y : V} (hy : P y = 0) :
    G (X (lower P J) (upper P N) h x) y = -energy (lower P J) h d (-G) x y := by
  rw [X_apply, H.sumL, energy, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hx : P (lower P J i.1 i.2 x) = lower P J i.1 i.2 x := R.idem _
  rw [← H.projected_adj hi hx hy, Pi.neg_apply, Pi.neg_apply, mul_neg, neg_neg]

/-- The square estimate directly in terms of an ordinary complex pairing,
a single projection, and unprojected current equations. -/
theorem projected_nonneg (C : CurrentAt P J N f h v) (R : Prefix P J h)
    (H : Pairing P J N h d G) (hd : ∀ a, 0 ≤ d a)
    (hlower : ∀ i ∈ modes ι h, ∀ u ∈ modes ι h,
      let z := F (upper P J) (lower P J) v i u
      0 ≤ -(G z z).re) :
    0 ≤ -(energy (upper P J) h d G (X (lower P J) (upper P N) h v) v).re := by
  simp only [energy, Complex.re_sum, Complex.re_ofReal_mul]
  exact neg_energy_nonneg _ _ _ _ _ _ _ _ _ _ (C.project R) (H.project R v) hd hlower

end Atlas28.Square
end
