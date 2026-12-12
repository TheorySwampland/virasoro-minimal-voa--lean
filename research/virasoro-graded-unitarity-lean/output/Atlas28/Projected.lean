/-
The three Chevalley data fabc, adjointColour and sugawaraWeight are copied
into a separate namespace from LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965,
VOA/Examples/AffineSl2.lean, AffineSl2VermaDual.lean and
AffineSl2BelowCriticalCompact.lean, respectively.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license described in input/leanvoa/LICENSE.
-/
module

public import Atlas28.Lowest
public import Atlas28.Square
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed positivity from the projected current relations

The input to Atlas28.Lowest.ProjectedCurrent.positive is local to one
layer. We derive the commutators used in the square calculation, transport
horizontal adjoints through the projection, exclude a negative direction
and specialize to the Chevalley basis. The real horizontal charge need
only be integral in the singular-symbol case.
-/

@[expose] public section

/-!
## Obtaining the square identity from a single projection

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

/-!
## Current algebra input for the square identity

The operator convention agrees with `VOA.AffineVOA.current_comm` in LeanVOA
(faedf8eb). The central term is kept for every pair of modes, with arbitrary
coefficient `z a b m`. Dual colours absorb the normalization of the negative
currents. In the Chevalley basis the colour involution exchanges E and F,
and the weights of E, F, H are 1, 1, 1/2.
-/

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

/-!
## Horizontal action on the two energies

In the ordinary and dual current bases, a horizontal generator acts with
opposite transposed matrices. Their contractions commute with this generator.
This applies before and after projection and gives adjointness for the sum of
the two energies without assuming positivity in the current weight.
-/

noncomputable section
namespace Atlas28.Square

open Finset

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
variable (T : Module.End ℂ V) (J N : ι → ℕ → Module.End ℂ V)
variable (c : ι → ι → ℂ)

/-- A horizontal action on the two mode families. -/
structure Covariant : Prop where
  pos : ∀ (b : ι) (n : ℕ), 0 < n → ∀ x,
    T (J b n x) - J b n (T x) = ∑ a : ι, c b a • J a n x
  neg : ∀ (b : ι) (n : ℕ), 0 < n → ∀ x,
    T (N b n x) - N b n (T x) = -(∑ a : ι, c a b • N a n x)

variable {T J N c}
variable {M : ι → ℤ → Module.End ℂ V} {s : ι → ι} {d : ι → ℝ}
variable {f : ι → ι → ι → ℂ} {z : ι → ι → ℤ → ℂ} {P U : Module.End ℂ V}
variable {h : ℕ} {G : V → V → ℂ}

/-- Both transformation rules follow from the ordinary mode commutators. -/
theorem CurrentLaw.horizontal (C : CurrentLaw M f z) (D : DualColours s d f) (a : ι) :
    Covariant (M a 0) (posMode M) (negMode M s d) (f a) where
  pos b n hn x := by
    simpa only [posMode, Nat.cast_zero, zero_add] using C.pos a b 0 n (by omega) x
  neg b n hn x := by
    simpa only [posMode, Nat.cast_zero, Nat.sub_zero] using C.mixed_lt D a b hn x

/-- A projection commuting with a horizontal generator gives the same
transformation laws for the lowering and raising components. -/
theorem Covariant.project (C : Covariant T J N c) (hp : ∀ x, T (P x) = P (T x)) :
    Covariant T (lower P J) (upper P N) c where
  pos b n hn x := by
    simp only [lower_apply, hp, ← map_sub, C.pos b n hn, map_sum, map_smul]
  neg b n hn x := by
    have hq (y : V) : T (Q P y) = Q P (T y) := by
      rw [Q_apply, map_sub, hp, Q_apply]
    simp only [upper_apply, hq, ← map_sub, C.neg b n hn, map_neg, map_sum, map_smul]

/-- Contraction of a representation with its dual commutes with the action. -/
theorem Covariant.X_comm (C : Covariant T J N c) (h : ℕ) (x : V) :
    T (X J N h x) = X J N h (T x) := by
  rw [X_apply, X_apply, map_sum, ← sub_eq_zero, ← sum_sub_distrib, modes, sum_product_right]
  refine sum_eq_zero ?_
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp hn).1
  let Z : ι → ι → V := fun b a => c b a • N b n (J a n x)
  have term (b : ι) : T (N b n (J b n x)) - N b n (J b n (T x)) =
      (∑ a : ι, Z b a) - (∑ a : ι, Z a b) := by
    calc
      _ = (T (N b n (J b n x)) - N b n (T (J b n x))) +
          (N b n (T (J b n x)) - N b n (J b n (T x))) := by abel
      _ = _ := by
        rw [C.neg b n hn', ← map_sub, C.pos b n hn']
        simp only [Z, map_sum, map_smul]
        abel
  change (∑ b : ι, (T (N b n (J b n x)) - N b n (J b n (T x)))) = 0
  rw [sum_congr rfl (fun b _ => term b), sum_sub_distrib, sum_comm, sub_self]

/-- Stability under a generator and its adjoint gives commutation with
the projection. Only separation on the preceding step is used. -/
theorem Pairing.comm_projection (H : Pairing P J N h d G) (R : Prefix P J h)
    (adj : ∀ x y, G (T x) y = G x (U y))
    (ht : ∀ x, P x = x → P (T x) = T x)
    (hu : ∀ y, P y = y → P (U y) = U y)
    (sep : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0) :
    ∀ x, T (P x) = P (T x) := by
  intro x
  apply sub_eq_zero.mp
  refine sep _ ?_ ?_
  · rw [map_sub, ht _ (R.idem x), R.idem]
  · intro y hy
    rw [H.subL, adj, H.self, hu y hy, H.self, hy, adj, sub_self]

/-- Both the difference and the lowering energy are compatible with
horizontal adjoints. Adding twice the latter gives the positive candidate. -/
theorem Pairing.energy_adj (H : Pairing P J N h d G) (R : Prefix P J h)
    (C : Covariant T J N c) (adj : ∀ x y, G (T x) y = G x (U y))
    (ht : ∀ x, T (P x) = P (T x)) (hu : ∀ y, U (P y) = P (U y))
    (x : V) {y : V} (hy : P y = 0) :
    energy (upper P J) h d G (T x) y + energy (lower P J) h d (-G) (T x) y =
      energy (upper P J) h d G x (U y) + energy (lower P J) h d (-G) x (U y) := by
  have hy' : P (U y) = 0 := by rw [← hu, hy, map_zero]
  have hd : energy (upper P J) h d G (T x) y - energy (lower P J) h d (-G) (T x) y =
      energy (upper P J) h d G x (U y) - energy (lower P J) h d (-G) x (U y) := by
    rw [H.split_energy R, H.split_energy R, ← C.X_comm, adj]
  have hl : energy (lower P J) h d (-G) (T x) y = energy (lower P J) h d (-G) x (U y) := by
    apply neg_injective
    rw [← H.lower_energy R _ hy, ← H.lower_energy R _ hy', ← (C.project ht).X_comm, adj]
  calc
    _ = (energy (upper P J) h d G (T x) y - energy (lower P J) h d (-G) (T x) y) +
          2 * energy (lower P J) h d (-G) (T x) y := by ring
    _ = _ := by rw [hd, hl]; ring

/-- The two horizontal adjoints needed by the lowest-weight argument
are special cases, obtained by choosing the negative root or the Cartan. -/
theorem CurrentLaw.energy_adj (C : CurrentLaw M f z) (D : DualColours s d f)
    (R : StablePrefix M P) (H : Pairing P (posMode M) (negMode M s d) h d G)
    (adj : ∀ a x y, G (M a 0 x) y = G x (M (s a) 0 y))
    (sep : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0)
    (a : ι) (x : V) {y : V} (hy : P y = 0) :
    energy (upper P (posMode M)) h d G (M a 0 x) y +
        energy (lower P (posMode M)) h d (-G) (M a 0 x) y =
      energy (upper P (posMode M)) h d G x (M (s a) 0 y) +
        energy (lower P (posMode M)) h d (-G) x (M (s a) 0 y) := by
  have hp (b : ι) := H.comm_projection (R.toPrefix h) (adj b)
    (R.stable b 0 le_rfl) (R.stable (s b) 0 le_rfl) sep
  exact H.energy_adj (R.toPrefix h) (C.horizontal D a) (adj a) (hp a) (hp (s a)) x hy

end Atlas28.Square
end

/-!
## Positivity of a layer from the current calculation

The two forms `a,b` are the lower-weight energies of the components preserving
and lowering the filtration. The sign argument uses only the two kernel
implications on lowest vectors. It never divides by the Casimir gap, so the
resonant case is included.
-/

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

/-!
## The projected current argument on the actual weight subspace

The signs act on a single positive-weight layer `U` in a possibly infinite
ambient module. Projection and current algebra give both energy identities,
the square bound and the horizontal adjoints. The two remaining kernel tests
refer to ordinary positive currents and the projection to the preceding step.
-/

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

#check @Atlas28.Lowest.ProjectedCurrent.positive
#print axioms Atlas28.Square.CurrentAt.project
#print axioms Atlas28.Square.projected_nonneg
#print axioms Atlas28.Square.CurrentLaw.energy_adj
#print axioms Atlas28.Lowest.LayerSign.positive_real
#print axioms Atlas28.Lowest.ProjectedCurrent.positive
