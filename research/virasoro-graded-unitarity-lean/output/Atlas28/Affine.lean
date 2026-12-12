/-
The restricted-radical argument is adapted to ambient weight spaces from
VOA/Examples/AffineSl2BelowCriticalNoWall.lean (LeanVOA faedf8eb).
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in output/VOA/LICENSE.
-/
module

public import Atlas28.Lowest
public import Atlas28.Projected
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From unprojected currents to all signed layers

The result is Atlas28.CurrentData.all_weights. In order, we define the
layers, construct bounded orthogonal projections, locate current images,
derive the horizontal-image criterion from spanning words and carry out
the induction on weight. The hypotheses require no projection at an
unknown weight and no positivity at the induction weight.
-/

@[expose] public section

/-!
## Homogeneous layers in the ambient current module

Weights are integers and negative weight spaces will be zero. Using tests
at all strictly smaller filtration indices makes the zero step immediate.
The form uses LeanVOA's convention, conjugate-linear in the first slot.
-/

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

omit [AddCommGroup V] [Module ℂ V] in
theorem twist_re (G : V → V → ℂ) (p : ℕ) (x y : V) :
    (twist G p x y).re = (-1 : ℝ) ^ p * (G x y).re := by
  have hc : (-1 : ℂ)^p = (((-1 : ℝ)^p : ℝ) : ℂ) := by simp
  rw [twist, hc, Complex.re_ofReal_mul]

omit [AddCommGroup V] [Module ℂ V] in
theorem twist_succ (G : V → V → ℂ) (p : ℕ) : twist G (p+1) = -twist G p := by
  funext x y
  simp [twist, pow_succ]

omit [AddCommGroup V] [Module ℂ V] in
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

/-!
## A projection onto the previous step through a finite weight bound

The restriction to a single step may be indefinite. Its nonsingularity and
finite dimension solve the projection equations by testing on a finite
basis. The ambient space may be infinite dimensional. Summing the projections
over weights through the bound gives one projection for the local calculation
in `Atlas28.Projected`. No positivity assumptions enter this construction.
-/

noncomputable section
namespace Atlas28.Square

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {G : V → V → ℂ} {S : Submodule ℂ V} {P : Module.End ℂ V}

/-- An algebraic orthogonal projection onto a single subspace. -/
structure Onto (S : Submodule ℂ V) (G : V → V → ℂ) (P : Module.End ℂ V) : Prop where
  mem : ∀ x, P x ∈ S
  fix : ∀ x ∈ S, P x = x
  test : ∀ y ∈ S, ∀ x, G y (P x) = G y x

theorem Onto.self (A : Onto S G P) (H : HermitianData G) (x y : V) :
    G (P x) y = G x (P y) := by
  rw [← A.test _ (A.mem x) y, ← H.symm (P y) (P x), A.test _ (A.mem y), H.symm]

/-- Finite testing on the first slot determines the vector in the second slot. -/
theorem exists_onto (H : HermitianData G) (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (sep : ∀ x ∈ S, (∀ y ∈ S, G y x = 0) → x = 0) :
    ∃ P : Module.End ℂ V, Onto S G P := by
  classical
  let e := Module.finBasis ℂ S
  let T : V →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) :=
    { toFun := fun x i => G (e i) x
      map_add' := fun x y => funext fun i => H.add_right _ x y
      map_smul' := fun a x => funext fun i => H.smul_right a _ x }
  let L : V → S →ₗ[ℂ] ℂ := fun x =>
    { toFun := fun y => G x y
      map_add' := fun y z => H.add_right x y z
      map_smul' := fun a y => H.smul_right a x y }
  have test (x y : V) (he : T x = T y) : ∀ u ∈ S, G u x = G u y := by
    have hL : L x = L y := by
      apply e.ext
      intro i
      change G x (e i) = G y (e i)
      rw [← H.symm (e i) x, ← H.symm (e i) y]
      exact congrArg (star : ℂ → ℂ) (congrFun he i)
    intro u hu
    rw [← H.symm x u, ← H.symm y u]
    exact congrArg (star : ℂ → ℂ) (LinearMap.congr_fun hL ⟨u, hu⟩)
  let A := T.comp S.subtype
  have inj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    apply Subtype.ext
    refine sep x x.property ?_
    intro y hy
    have he : T x = T 0 := hx.trans (map_zero T).symm
    rw [test _ _ he y hy, ← H.symm 0 y, H.zero_left, star_zero]
  have dim : Module.finrank ℂ S = Module.finrank ℂ (Fin (Module.finrank ℂ S) → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_fin]
  let E := A.linearEquivOfInjective inj dim
  let Q₀ := S.subtype.comp (E.symm.toLinearMap.comp T)
  refine ⟨Q₀, fun x => (E.symm (T x)).property, ?_, ?_⟩
  · intro x hx
    exact congrArg Subtype.val (E.symm_apply_apply (⟨x, hx⟩ : S))
  · intro y hy x
    exact test (Q₀ x) x (E.apply_symm_apply (T x)) y hy

/-- The projection at cutoff `h` and previous step `p`. The layer to be
proved positive is numbered `p + 1`. Every projected vector is a finite sum
of vectors in the specified preceding steps. -/
structure StepProjection (R : ℕ → ℤ → Submodule ℂ V) (p h : ℕ) (G : V → V → ℂ)
    (P : Module.End ℂ V) : Prop where
  idem : ∀ x, P (P x) = P x
  self : ∀ x y, G (P x) y = G x (P y)
  sep : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0
  image : ∀ q, ∀ n ≤ (h : ℤ), ∀ x ∈ R q n, P x ∈ R p n
  fix : ∀ n ≤ (h : ℤ), ∀ x ∈ R p n, P x = x
  test : ∀ n ≤ (h : ℤ), ∀ x ∈ R p n, ∀ y, G x (P y) = G x y
  decompose : ∀ x, ∃ u : Fin (h + 1) → V, (∀ i, u i ∈ R p (i.val : ℤ)) ∧ P x = ∑ i, u i

/-- Assemble the projection using only weight spaces up to `h`. -/
theorem exists_stepProjection (R : ℕ → ℤ → Submodule ℂ V) (p h : ℕ)
    (G : V → V → ℂ) (H : HermitianData G)
    (finite : ∀ n ≤ (h : ℤ), FiniteDimensional ℂ (R p n))
    (orth : ∀ q (m n : ℤ), m ≠ n → ∀ x ∈ R p m, ∀ y ∈ R q n, G x y = 0)
    (negative : ∀ q n, n < 0 → R q n = ⊥)
    (nd : ∀ n ≤ (h : ℤ), ∀ x ∈ R p n, (∀ y ∈ R p n, G y x = 0) → x = 0) :
    ∃ P : Module.End ℂ V, StepProjection R p h G P := by
  classical
  let w : Fin (h + 1) → ℤ := fun i => i.val
  have hw (i) : w i ≤ (h : ℤ) := by dsimp [w]; omega
  have projections (i : Fin (h + 1)) : ∃ T : Module.End ℂ V, Onto (R p (w i)) G T := by
    let _ := finite _ (hw i)
    exact exists_onto H _ (nd _ (hw i))
  choose U hU using projections
  let P : Module.End ℂ V := ∑ i, U i
  have hP (x : V) : P x = ∑ i, U i x := LinearMap.sum_apply _ _ x
  have single (q n) (x : V) (hx : x ∈ R q n) (i) (hi : w i = n) : P x = U i x := by
    rw [hP]
    refine sum_eq_single_of_mem i (mem_univ _) ?_
    intro j _ hji
    have hne : w j ≠ n := by
      intro he
      apply hji
      apply Fin.ext
      dsimp only [w] at he hi
      omega
    refine nd _ (hw j) _ ((hU j).mem x) ?_
    intro y hy
    rw [(hU j).test y hy x]
    exact orth q _ _ hne y hy x hx
  have homogeneous (q n) (hn : n ≤ (h : ℤ)) (x : V) (hx : x ∈ R q n) :
      P x ∈ R p n ∧ (q = p → P x = x) := by
    rcases lt_or_ge n 0 with hneg | hn0
    · rw [negative q n hneg, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact ⟨(R p n).zero_mem, fun _ => rfl⟩
    let i : Fin (h + 1) := ⟨n.toNat, by omega⟩
    have hi : w i = n := Int.toNat_of_nonneg hn0
    rw [single q n x hx i hi]
    rw [← hi] at hx ⊢
    refine ⟨(hU i).mem x, ?_⟩
    intro hq
    subst q
    exact (hU i).fix x hx
  have fix (n) (hn : n ≤ (h : ℤ)) (x) (hx : x ∈ R p n) : P x = x :=
    (homogeneous p n hn x hx).2 rfl
  have self (x y : V) : G (P x) y = G x (P y) := by
    have left : G (∑ i, U i x) y = ∑ i, G (U i x) y :=
      map_sum (AddMonoidHom.mk' (fun a => G a y) (fun a b => H.add_left a b y))
        (fun i => U i x) univ
    have right : G x (∑ i, U i y) = ∑ i, G x (U i y) :=
      map_sum (AddMonoidHom.mk' (G x) (H.add_right x)) (fun i => U i y) univ
    rw [hP, hP, left, right]
    exact sum_congr rfl fun i _ => (hU i).self H x y
  refine ⟨P, ?_, self, ?_, fun q n hn x hx => (homogeneous q n hn x hx).1, fix, ?_, ?_⟩
  · intro x
    rw [hP x, map_sum]
    exact sum_congr rfl fun i _ => fix _ (hw i) _ ((hU i).mem x)
  · intro x hx hz
    rw [← hx, hP]
    refine sum_eq_zero ?_
    intro i _
    refine nd _ (hw i) _ ((hU i).mem x) ?_
    intro y hy
    rw [(hU i).test y hy x, ← H.symm x y, hz y (fix _ (hw i) _ hy), star_zero]
  · intro n hn x hx y
    rw [← self, fix n hn x hx]
  · intro x
    exact ⟨fun i => U i x, fun i => (hU i).mem x, hP x⟩

variable {R : ℕ → ℤ → Submodule ℂ V} {p h : ℕ}

/-- A map taking each bounded component into a bounded component preserves
the full projected subspace. -/
theorem StepProjection.stable (A : StepProjection R p h G P) (T : Module.End ℂ V)
    (ht : ∀ n ≤ (h : ℤ), ∀ x ∈ R p n, ∃ m ≤ (h : ℤ), T x ∈ R p m) :
    ∀ x, P x = x → P (T x) = T x := by
  intro x hx
  obtain ⟨u, hu, he⟩ := A.decompose x
  rw [hx.symm.trans he, map_sum, map_sum]
  refine sum_congr rfl ?_
  intro i _
  obtain ⟨m, hm, hmem⟩ := ht _ (by omega) _ (hu i)
  exact A.fix m hm _ hmem

/-- Apply bounded stability to the nonnegative modes. -/
theorem StepProjection.stablePrefix {ι : Type*} (A : StepProjection R p h G P)
    (M : ι → ℤ → Module.End ℂ V)
    (hm : ∀ a (m : ℤ), 0 ≤ m → ∀ n ≤ (h : ℤ), ∀ x ∈ R p n, M a m x ∈ R p (n - m)) :
    StablePrefix M P where
  idem := A.idem
  stable a m ha := A.stable (M a m) fun n hn x hx =>
    ⟨n - m, by omega, hm a m ha n hn x hx⟩

end Atlas28.Square
end

/-!
## Position of both current components in the induction

The projection onto the preceding step was constructed only through weight
`h`. The lowered component is in layer `p` even when `p = 0`, since the
test against strictly earlier steps then has empty domain. The positivity
of the three required families of vectors follows from the induction
hypothesis at weights strictly below `h`.
-/

noncomputable section
namespace Atlas28.Square

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]
variable {R : ℕ → ℤ → Submodule ℂ V} {M : ι → ℤ → Module.End ℂ V} {s : ι → ι}
variable {G : V → V → ℂ} {P : Module.End ℂ V} {p h : ℕ}

/-- The filtration input for transporting layers. -/
structure LayerAction (R : ℕ → ℤ → Submodule ℂ V) (M : ι → ℤ → Module.End ℂ V)
    (s : ι → ι) (G : V → V → ℂ) : Prop where
  mono : ∀ i j n, i ≤ j → R i n ≤ R j n
  preserve : ∀ a (n : ℤ), 0 ≤ n → ∀ p k x, x ∈ R p k → M a n x ∈ R p (k - n)
  raise : ∀ a (n : ℕ), 0 < n → ∀ p k x, x ∈ R p k → M a (-(n : ℤ)) x ∈ R (p + 1) (k + n)
  adj : ∀ a (n : ℤ) x y, G (M a n x) y = G x (M (s a) (-n) y)

theorem LayerAction.horizontal (L : LayerAction R M s G) {H : HermitianData G}
    {n : ℤ} (a : ι) {x : V} (hx : x ∈ layer H R p n) :
    M a 0 x ∈ layer H R p n := by
  refine ⟨by simpa only [sub_zero] using L.preserve a 0 le_rfl p n x hx.1, ?_⟩
  intro i hi y hy
  have hy' : M (s a) 0 y ∈ R i n := by
    simpa only [sub_zero] using L.preserve (s a) 0 le_rfl i n y hy
  rw [← H.symm (M a 0 x) y, L.adj, neg_zero, ← H.symm (M (s a) 0 y) x,
    hx.2 i hi _ hy', star_zero, star_zero]

namespace StepProjection

/-- A uniform change of sign preserves the projection and separation. -/
theorem signed (A : StepProjection R p h G P) (k : ℕ) :
    StepProjection R p h (twist G k) P where
  idem := A.idem
  self x y := by rw [twist, twist, A.self]
  sep x hx hz := A.sep x hx fun y hy => (twist_eq_zero _ _ _ _).mp (hz y hy)
  image := A.image
  fix := A.fix
  test n hn x hx y := by rw [twist, twist, A.test n hn x hx y]
  decompose := A.decompose

theorem stable_of_action (A : StepProjection R p h G P) (L : LayerAction R M s G) :
    StablePrefix M P :=
  A.stablePrefix M fun a n hn k _ x hx => L.preserve a n hn p k x hx

/-- The complementary projection takes the current step into its new layer. -/
theorem Q_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (hm : ∀ i j n, i ≤ j → R i n ≤ R j n)
    {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V} (hx : x ∈ R (p + 1) n) :
    Q P x ∈ layer H R (p + 1) n := by
  rw [Q_apply, mem_layer_succ H R hm]
  refine ⟨sub_mem hx (hm _ _ _ (Nat.le_succ p) (A.image _ _ hn _ hx)), ?_⟩
  intro y hy
  have hs : G y (x - P x) = G y x - G y (P x) :=
    map_sub (AddMonoidHom.mk' (G y) (H.add_right y)) x (P x)
  rw [hs, A.test n hn y hy x, sub_self]

theorem orth (A : StepProjection R p h G P) {H : HermitianData G}
    {n : ℤ} (hn : n ≤ (h : ℤ)) (nd : SeparatedAt G R n)
    {x : V} (hx : x ∈ layer H R (p + 1) n) : P x = 0 := by
  refine nd p _ (A.image _ n hn x hx.1) ?_
  intro y hy
  rw [A.test n hn y hy x]
  exact hx.2 _ (Nat.lt_succ_self p) y hy

/-- Separation of the new layer follows by testing first its projection
and then its complement. This is independent of any sign conclusion. -/
theorem layer_separates (A : StepProjection R p h G P) (H : HermitianData G)
    (hm : ∀ i j n, i ≤ j → R i n ≤ R j n) (nd : SeparatedAt G R h) :
    ∀ x ∈ layer H R (p + 1) h,
      (∀ y ∈ layer H R (p + 1) h, twist G (p + 1) x y = 0) → x = 0 := by
  intro x hx hz
  refine nd (p + 1) x hx.1 ?_
  intro y hy
  have hpy : G (P y) x = 0 :=
    hx.2 p (Nat.lt_succ_self p) (P y) (A.image _ _ le_rfl y hy)
  have hq : G x (Q P y) = 0 :=
    (twist_eq_zero G (p + 1) x _).mp (hz _ (A.Q_mem H hm le_rfl hy))
  rw [show y = Q P y + P y by rw [Q_apply, sub_add_cancel], H.add_left,
    ← H.symm x (Q P y), hq, hpy, star_zero, add_zero]

theorem upper_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (L : LayerAction R M s G) {n : ℤ} (hn : n ≤ (h : ℤ))
    {x : V} (hx : x ∈ R (p + 1) n) (a : ι) (l : ℕ) :
    upper P (posMode M) a l x ∈ layer H R (p + 1) (n - l) :=
  A.Q_mem H L.mono (by omega) (L.preserve a l (by omega) (p + 1) n x hx)

/-- A positive current applied to the top layer is orthogonal to every
step strictly below the preceding step. -/
theorem lower_mem (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V}
    (hx : x ∈ layer H R (p + 1) n) (a : ι) {l : ℕ} (hl : 0 < l) :
    lower P (posMode M) a l x ∈ layer H R p (n - l) := by
  have hle : n - (l : ℤ) ≤ (h : ℤ) := by omega
  change P (M a l x) ∈ layer H R p (n - l)
  refine ⟨A.image _ _ hle _ (L.preserve a l (by omega) (p + 1) n x hx.1), ?_⟩
  intro i hi y hy
  have ht := L.raise (s a) l hl i _ y hy
  rw [sub_add_cancel] at ht
  rw [A.test _ hle y (L.mono i p _ hi.le hy), ← H.symm (M a l x) y, L.adj,
    ← H.symm (M (s a) (-(l : ℤ)) y) x, hx.2 (i + 1) (by omega) _ ht,
    star_zero, star_zero]

/-- Both orders have total weight `n - i.2 - u.2`. Negative weights are
allowed in the statement. -/
theorem F_mem (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V}
    (hx : x ∈ layer H R (p + 1) n) (i u : ι × ℕ) (hi : 0 < i.2) (hu : 0 < u.2) :
    F (upper P (posMode M)) (lower P (posMode M)) x i u ∈
      layer H R p (n - i.2 - u.2) := by
  rw [F]
  apply Submodule.sub_mem
  · exact A.lower_mem L (by omega) (A.upper_mem H L hn hx.1 i.1 i.2) u.1 hu
  · rw [show n - (i.2 : ℤ) - (u.2 : ℤ) = n - (u.2 : ℤ) - (i.2 : ℤ) by omega]
    exact A.lower_mem L (by omega) (A.upper_mem H L hn hx.1 u.1 u.2) i.1 hi

variable [Fintype ι]

/-- The negative dual mode is applied to weight `h - u.2`, so this
calculation never needs the preceding projection at weight above `h`. -/
theorem X_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (L : LayerAction R M s G) (d : ι → ℝ) {x : V} (hx : x ∈ R (p + 1) h) :
    X (lower P (posMode M)) (upper P (negMode M s d)) h x ∈ layer H R (p + 1) h := by
  rw [X_apply]
  refine Submodule.sum_mem _ ?_
  intro u hu
  have hu' := (mem_modes.mp hu).1
  have hb : lower P (posMode M) u.1 u.2 x ∈ R p ((h : ℤ) - u.2) :=
    A.image _ _ (by omega) _ (L.preserve u.1 u.2 (by omega) (p + 1) h x hx)
  have hn := L.raise (s u.1) u.2 hu' p _ _ hb
  rw [sub_add_cancel] at hn
  rw [upper_apply, negMode_apply]
  exact A.Q_mem H L.mono le_rfl (Submodule.smul_mem _ _ hn)

/-- The upper-component term of the energy has its sign at a lower weight. -/
theorem upper_pos (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h) (i : ι × ℕ) (hi : i ∈ modes ι h) :
    let y := upper P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < (twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  exact hs ((h : ℤ) - i.2) (by omega) _ _ (A.upper_mem H L le_rfl hx.1 i.1 i.2)

/-- The minus sign for a projected lower component changes layer parity. -/
theorem lower_pos (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h) (i : ι × ℕ) (hi : i ∈ modes ι h) :
    let y := lower P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < -(twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  intro y hy
  rw [twist_succ, Pi.neg_apply, Pi.neg_apply, Complex.neg_re, neg_neg]
  exact hs ((h : ℤ) - i.2) (by omega) _ _ (A.lower_mem L le_rfl hx i.1 hp) hy

/-- The entire rectangular family of double-current images lies in weights
strictly below the induction bound. -/
theorem pair_nonneg (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h)
    (i : ι × ℕ) (hi : i ∈ modes ι h) (u : ι × ℕ) (hu : u ∈ modes ι h) :
    let y := F (upper P (posMode M)) (lower P (posMode M)) x i u
    0 ≤ -(twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  have hq := (mem_modes.mp hu).1
  intro y
  rw [twist_succ, Pi.neg_apply, Pi.neg_apply, Complex.neg_re, neg_neg]
  by_cases hy : y = 0
  · rw [hy, twist, H.zero_left, mul_zero, Complex.zero_re]
  · exact (hs ((h : ℤ) - i.2 - u.2) (by omega) _ _
      (A.F_mem L le_rfl hx i u hp hq) hy).le

end StepProjection
end Atlas28.Square
end

/-!
## The zero-mode image of the corrected current filtration

A negative current passing through a Sugawara creation operator produces
another negative current at the sum of their depths. This term has one less
factor and itself belongs to the current image. Thus the image of every
horizontal mode already lies in the sum of the negative-current images,
even before factoring out the previous step.

Only mode relations and homogeneous spanning by words enter the proof.
No separation, positivity or choice of a complementary layer is required.
-/

noncomputable section

namespace Atlas28

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A negative current acting on a vector in the previous step. The input
weight is specified, so no claim of stability above the cutoff is needed. -/
def currentImages (M : Fin 3 → ℤ → Module.End ℂ V) (R : ℕ → ℤ → Submodule ℂ V)
    (p : ℕ) (h : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ (a : Fin 3) (n : ℕ) (w : V), 0 < n ∧
    w ∈ R p (h-n) ∧ M a (-(n : ℤ)) w = v}

/-- `T r` acts by `L (-r-2)`. Only the current bracket with one zero
index is used, so its central part always vanishes. -/
structure HorizontalData (M : Fin 3 → ℤ → Module.End ℂ V)
    (R : ℕ → ℤ → Submodule ℂ V) (T : ℕ → Module.End ℂ V)
    (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : Prop where
  mono : ∀ i j h, i ≤ j → R i h ≤ R j h
  preserve : ∀ a p h x, x ∈ R p h → M a 0 x ∈ R p h
  stress : ∀ (r : ℕ) p h x, x ∈ R p h → T r x ∈ R (p+1) (h + r + 2)
  bracket : ∀ a b (n : ℕ), 0 < n → ∀ x,
    M a 0 (M b (-(n : ℤ)) x) =
      (∑ c, f a b c • M c (-(n : ℤ)) x) + M b (-(n : ℤ)) (M a 0 x)
  covariance : ∀ (r : ℕ) a (m : ℤ) x, T r (M a m x) =
    M a m (T r x) + ((-m : ℤ) : ℂ) • M a (-(r : ℤ) - 2 + m) x

/-- The alphabet may use any encoding of the current and stress letters.
Equalities of conformal weights are part of the presentation. -/
structure CorrectedWords (M : Fin 3 → ℤ → Module.End ℂ V)
    (R : ℕ → ℤ → Submodule ℂ V) (T : ℕ → Module.End ℂ V)
    {ι : Type*} (W : List ι → V) (wt : List ι → ℤ) : Prop where
  spans : ∀ p h, R p h ≤ Submodule.span ℂ
    {x | ∃ w : List ι, w.length ≤ p ∧ wt w = h ∧ W w = x}
  mem : ∀ w, W w ∈ R w.length (wt w)
  vacuum : ∀ a, M a 0 (W []) = 0
  head : ∀ l w,
    (∃ (b : Fin 3) (n : ℕ), 0 < n ∧ wt (l :: w) = wt w + n ∧
      W (l :: w) = M b (-(n : ℤ)) (W w)) ∨
    (∃ r : ℕ, wt (l :: w) = wt w + r + 2 ∧ W (l :: w) = T r (W w))

variable {M : Fin 3 → ℤ → Module.End ℂ V} {R : ℕ → ℤ → Submodule ℂ V}
variable {T : ℕ → Module.End ℂ V} {f : Fin 3 → Fin 3 → Fin 3 → ℂ}

theorem currentImages_mem (M : Fin 3 → ℤ → Module.End ℂ V)
    {p : ℕ} {h : ℤ} {x : V} (hx : x ∈ R p h) (b : Fin 3) (n : ℕ) (hn : 0 < n) :
    M b (-(n : ℤ)) x ∈ currentImages M R p (h+n) :=
  Submodule.subset_span ⟨b, n, x, hn, by rwa [add_sub_cancel_right], rfl⟩

namespace HorizontalData

variable (A : HorizontalData M R T f)

include A

theorem images_mono {p q : ℕ} (hpq : p ≤ q) (h : ℤ) :
    currentImages M R p h ≤ currentImages M R q h := by
  unfold currentImages
  apply Submodule.span_mono
  rintro _ ⟨a, n, w, hn, hw, rfl⟩
  exact ⟨a, n, w, hn, A.mono _ _ _ hpq hw, rfl⟩

/-- Prepending a current to a word. A zero mode distributes through it,
and the bracket has the same strictly negative mode number. -/
theorem on_current {p : ℕ} {h : ℤ} {x : V} (hx : x ∈ R p h)
    (a b : Fin 3) (n : ℕ) (hn : 0 < n) :
    M a 0 (M b (-(n : ℤ)) x) ∈ currentImages M R p (h+n) := by
  rw [A.bracket a b n hn]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) ?_
  · exact Submodule.smul_mem _ _ (currentImages_mem M hx c n hn)
  · exact currentImages_mem M (A.preserve a p h x hx) b n hn

/-- Move a negative current through one stress letter. In the commutator
term the source vector has its original cost and the mode has depth
`n + r + 2`. -/
theorem stress_image (r : ℕ) {p : ℕ} {h : ℤ} {x : V} (hx : x ∈ currentImages M R p h) :
    T r x ∈ currentImages M R (p+1) (h+r+2) := by
  have hi : currentImages M R p h ≤ (currentImages M R (p+1) (h+r+2)).comap (T r) := by
    rw [currentImages, Submodule.span_le]
    rintro _ ⟨a, n, y, hn, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, A.covariance]
    apply Submodule.add_mem
    · refine Submodule.subset_span ⟨a, n, T r y, hn, ?_, rfl⟩
      rw [show h + (r : ℤ) + 2 - n = h - n + r + 2 by omega]
      exact A.stress r p _ y hy
    · apply Submodule.smul_mem
      refine Submodule.subset_span ⟨a, n+r+2, y, by omega, ?_, ?_⟩
      · rw [show h + (r : ℤ) + 2 - ((n+r+2 : ℕ) : ℤ) = h - n by omega]
        exact A.mono _ _ _ (Nat.le_succ _) hy
      · rw [show -((n+r+2 : ℕ) : ℤ) = -(r : ℤ) - 2 + -(n : ℤ) by omega]
  exact hi hx

variable {ι : Type*} {W : List ι → V} {wt : List ι → ℤ} (D : CorrectedWords M R T W wt)

include D

/-- The stress case of the word induction uses only its strictly shorter tail.
The empty tail is treated separately, since the bottom step has no predecessor. -/
theorem on_word (a : Fin 3) (w : List ι) :
    M a 0 (W w) ∈ currentImages M R (w.length - 1) (wt w) := by
  induction w with
  | nil =>
    rw [D.vacuum]
    exact Submodule.zero_mem _
  | cons l w ih =>
    rw [List.length_cons, Nat.add_sub_cancel]
    rcases D.head l w with ⟨b, n, hn, ht, he⟩ | ⟨r, ht, he⟩
    · rw [ht, he]
      exact A.on_current (D.mem w) a b n hn
    · have hc : T r (M a 0 (W w)) = M a 0 (T r (W w)) := by
        simpa only [neg_zero, Int.cast_zero, zero_smul, add_zero] using A.covariance r a 0 (W w)
      rw [ht, he, ← hc]
      cases w with
      | nil =>
        rw [D.vacuum, map_zero]
        exact Submodule.zero_mem _
      | cons l' w' =>
        rw [List.length_cons, Nat.add_sub_cancel] at ih
        exact A.stress_image r ih

/-- Every horizontal image is a sum of negative-current images at the
prescribed weight. This includes all three horizontal generators. -/
theorem on_step (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ R (p+1) h, M a 0 x ∈ currentImages M R p h := by
  have hi : R (p+1) h ≤ (currentImages M R p h).comap (M a 0) := by
    refine (D.spans (p+1) h).trans ?_
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact A.images_mono (show w.length - 1 ≤ p by omega) _ (A.on_word D a w)
  exact fun _ hx => hi hx

/-- Descent to an arbitrary quotient with the image filtration. It suffices
to intertwine the currents, since the stress calculation was done upstairs. -/
theorem on_quotient {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : V →ₗ[ℂ] U) (N : Fin 3 → ℤ → Module.End ℂ U)
    (S : ℕ → ℤ → Submodule ℂ U) (flag : ∀ p h, S p h = (R p h).map π)
    (inter : ∀ a m y, N a m (π y) = π (M a m y))
    (a : Fin 3) (p : ℕ) (h : ℤ) :
    ∀ x ∈ S (p+1) h, N a 0 x ∈ currentImages N S p h := by
  have hi : currentImages M R p h ≤ (currentImages N S p h).comap π := by
    rw [currentImages, Submodule.span_le]
    rintro _ ⟨b, n, y, hn, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨b, n, π y, hn, ?_, inter b (-(n : ℤ)) y⟩
    rw [flag]
    exact Submodule.mem_map_of_mem hy
  intro x hx
  rw [flag] at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [inter]
  exact hi (A.on_step D a p h y hy)

end HorizontalData
end Atlas28
end

/-!
## Induction by weight for the corrected current filtration

The layer computation uses a projection onto already separated steps. We
first derive separation at the new weight from signs only at strictly lower
weights. The sign step may then use these new separation conclusions, but
no same-weight positivity.
-/

noncomputable section

namespace Atlas28

open Square Lowest

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {G : V → V → ℂ} {R : ℕ → ℤ → Submodule ℂ V}
variable {M : Fin 3 → ℤ → Module.End ℂ V} {m : ℕ} {z : Fin 3 → Fin 3 → ℤ → ℂ}

/-- Input on homogeneous vectors of the original current module. In
particular there is no choice of projections, signed decompositions,
or positivity above the vacuum in these fields. -/
structure CurrentData (m : ℕ) (R : ℕ → ℤ → Submodule ℂ V) (G : V → V → ℂ)
    (M : Fin 3 → ℤ → Module.End ℂ V) (z : Fin 3 → Fin 3 → ℤ → ℂ) : Prop where
  herm : HermitianData G
  finite : ∀ p n, FiniteDimensional ℂ (R p n)
  mono : ∀ i j n, i ≤ j → R i n ≤ R j n
  orth : ∀ i j n l, n ≠ l → ∀ x ∈ R i n, ∀ y ∈ R j l, G x y = 0
  neg : ∀ p n, n < 0 → R p n = ⊥
  zero_step : ∀ n, 0 < n → R 0 n = ⊥
  vacuum_eq : ∀ p, R p 0 = R 0 0
  vacuum_pos : ∀ x ∈ R 0 0, x ≠ 0 → 0 < (G x x).re
  law : CurrentLaw M fabc z
  central : ∀ a b, z a b 0 = 0
  adj : ∀ a (n : ℤ) x y, G (M a n x) y = G x (M (adjointColour a) (-n) y)
  preserve : ∀ a (n : ℤ), 0 ≤ n → ∀ p k x, x ∈ R p k → M a n x ∈ R p (k-n)
  raise : ∀ a (n : ℕ), 0 < n → ∀ p k x, x ∈ R p k → M a (-(n : ℤ)) x ∈ R (p+1) (k+n)
  joint : ∀ p (h : ℕ), 0 < h → ∀ x ∈ R p h,
    (∀ a (n : ℕ), 0 < n → M a n x = 0) → x = 0
  sugawara : ∀ p (t h : ℕ), t ≤ h → ∀ x ∈ R p t, contraction M h x =
    (2 / ((2 * m + 1 : ℕ) : ℂ) * t) • x + (-1 / 2 : ℂ) • casimir M x
  socle : ∀ p (h : ℕ), 0 < h → ∀ x ∈ R (p+1) h, x ∉ R p h →
    ∀ c : ℂ, M 1 0 x = 0 → M 2 0 x = c • x →
    (∀ a (n : ℕ), 0 < n → M a n x ∈ R p ((h : ℤ)-n)) →
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1))
  horizontal_image : ∀ p (h : ℕ), ∀ x ∈ R (p+1) h,
    M 2 0 x ∈ R p h ⊔ currentImages M R p h

namespace CurrentData

variable (C : CurrentData m R G M z)

include C

theorem zero_mode (a : Fin 3) {p : ℕ} {n : ℤ} {x : V} (hx : x ∈ R p n) :
    M a 0 x ∈ R p n := by
  simpa only [sub_zero] using C.preserve a 0 le_rfl p n x hx

theorem cutoff {p h : ℕ} {x : V} (hx : x ∈ R p h) (a : Fin 3) (n : ℕ) (hn : h < n) :
    M a n x = 0 := by
  have he := C.preserve a n (by omega) p h x hx
  rw [C.neg _ _ (by omega)] at he
  exact he

theorem contraction_mem {p h : ℕ} {x : V} (hx : x ∈ R p h) :
    contraction M h x ∈ R p h := by
  rw [C.sugawara p h h le_rfl x hx]
  refine add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ?_)
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (C.zero_mode _ (C.zero_mode _ hx))

/-- The commutator calculation has no omitted contributions: every
current with larger index vanishes for grading reasons. -/
theorem pair_energy (p h : ℕ) (x y : V) :
    weightedEnergy h sugawaraWeight (twist G p) (LinearMap.id : V →ₗ[ℂ] V)
      (posMode M) x y = twist G p (contraction M h x) y := by
  have H := hermitian_twist C.herm p
  have hp : Pairing (0 : Module.End ℂ V) (posMode M)
      (negMode M adjointColour sugawaraWeight) h sugawaraWeight (twist G p) := by
    refine ⟨H.add_left, H.add_right, ?_, ?_⟩
    · intro u v
      rw [LinearMap.zero_apply, LinearMap.zero_apply, H.zero_left, H.zero_right]
    · intro i _ a b
      rw [negMode_apply, H.smul_left, Complex.conj_ofReal]
      simp only [twist, C.adj, dual_colours.invol i.1, neg_neg, posMode]
  exact hp.full_energy x y

/-- A vector in the restricted radical goes to the corresponding
orthogonal layer at lower weight under every positive current. -/
theorem radical_layer {p h : ℕ} {x : V} (hx : x ∈ R p h)
    (ho : ∀ y ∈ R p h, G y x = 0) (a : Fin 3) (n : ℕ) (hn : 0 < n) :
    M a n x ∈ layer C.herm R p ((h : ℤ)-n) := by
  refine ⟨C.preserve a n (by omega) _ _ _ hx, ?_⟩
  intro i hi y hy
  have hr := C.raise (adjointColour a) n hn i _ y hy
  rw [sub_add_cancel] at hr
  have hz := ho _ (C.mono _ _ _ (Nat.succ_le_of_lt hi) hr)
  rwa [C.adj, dual_colours.invol a, neg_neg] at hz

/-- The local no-wall argument uses signs only below the new weight. -/
theorem separated {h : ℕ} (hh : 0 < h)
    (hl : ∀ n : ℤ, n < h → SignedAt C.herm R n) :
    SeparatedAt G R h := by
  intro p x hx ho
  have he := weightedEnergy_test (inc := (LinearMap.id : V →ₗ[ℂ] V))
    (L := posMode M) (h := h) x colour_weight_pos (hermitian_twist C.herm p)
    (by
      intro i hi
      have hn := (mem_modes.mp hi).1
      exact hl ((h : ℤ)-i.2) (by omega) p _ (C.radical_layer hx ho i.1 i.2 hn))
  have hz : (weightedEnergy h sugawaraWeight (twist G p)
      (LinearMap.id : V →ₗ[ℂ] V) (posMode M) x x).re = 0 := by
    rw [C.pair_energy, twist, ho _ (C.contraction_mem hx), mul_zero, Complex.zero_re]
  apply C.joint p h hh x hx
  intro a n hn
  rcases le_or_gt n h with hn'|hn'
  · exact he.2.mp hz (a,n) (mem_modes.mpr ⟨hn, hn'⟩)
  · exact C.cutoff hx a n hn'

theorem signed_nonpositive {n : ℤ} (hn : n ≤ 0) : SignedAt C.herm R n := by
  intro p x hx hne
  have hm := hx.1
  rcases lt_or_eq_of_le hn with hn|rfl
  · rw [C.neg _ _ hn] at hm
    exact (hne hm).elim
  · rw [C.vacuum_eq] at hm
    have hp := C.vacuum_pos x hm hne
    cases p with
    | zero => simpa [twist] using hp
    | succ p =>
      have he := hx.2 0 (Nat.succ_pos p) x hm
      simp [he] at hp

/-- All induction bookkeeping is isolated here. The local sign calculation
can now assume prefix separation through the current weight. -/
theorem by_weight
    (local_step : ∀ h : ℕ, 0 < h →
      (∀ n : ℤ, n < h → SignedAt C.herm R n) →
      (∀ n : ℤ, n ≤ h → SeparatedAt G R n) →
      ∀ p, ∀ x ∈ layer C.herm R (p+1) h, x ≠ 0 →
        0 < (twist G (p+1) x x).re) :
    ∀ n : ℤ, SeparatedAt G R n ∧ SignedAt C.herm R n := by
  suffices main : ∀ h : ℕ, SignedAt C.herm R h by
    intro n
    have hs : SignedAt C.herm R n := by
      by_cases hn : n ≤ 0
      · exact C.signed_nonpositive hn
      · simpa only [Int.toNat_of_nonneg (le_of_not_ge hn)] using main n.toNat
    exact ⟨hs.separated (fun i j => C.mono i j n), hs⟩
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    by_cases hh : 0 < h
    · have hl : ∀ n : ℤ, n < h → SignedAt C.herm R n := by
        intro n hn
        by_cases hn' : n ≤ 0
        · exact C.signed_nonpositive hn'
        · have he : (n.toNat : ℤ) = n := by omega
          rw [← he]
          exact ih _ (by omega)
      have ha : ∀ n : ℤ, n ≤ h → SeparatedAt G R n := by
        intro n hn
        rcases lt_or_eq_of_le hn with hlt|rfl
        · exact (hl n hlt).separated (fun i j => C.mono i j n)
        · exact C.separated hh hl
      intro p x hx hne
      cases p with
      | zero =>
        have hm := hx.1
        rw [C.zero_step _ (by omega)] at hm
        exact (hne hm).elim
      | succ p => exact local_step h hh hl ha p x hx hne
    · exact C.signed_nonpositive (by omega)

end CurrentData
end Atlas28
end

/-!
## Graded sign for a filtered boundary current module

The hypotheses are on unprojected currents only. The singular-vector and
horizontal-image inputs are used in different zero-energy cases. The
projection at weight h is constructed locally after proving separation at
h. This avoids assuming the desired positivity to obtain the projection.
-/

noncomputable section
namespace Atlas28.CurrentData

open Square Lowest

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {G : V → V → ℂ} {R : ℕ → ℤ → Submodule ℂ V}
variable {M : Fin 3 → ℤ → Module.End ℂ V} {m : ℕ} {z : Fin 3 → Fin 3 → ℤ → ℂ}
variable (C : CurrentData m R G M z)
variable {p h : ℕ} {P : Module.End ℂ V}

include C

theorem layerAction : LayerAction R M adjointColour G :=
  ⟨C.mono, C.preserve, C.raise, C.adj⟩

/-- If all lowering components vanish, negative currents from the
preceding step pair to zero. No basis of pure stress words is needed. -/
theorem images_orthogonal (A : StepProjection R p h G P)
    {x : V} (hz : ∀ a (n : ℕ), 0 < n → P (M a n x) = 0)
    {y : V} (hy : y ∈ currentImages M R p h) : G y x = 0 := by
  unfold currentImages at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, n, w, hn, hw, rfl⟩ := hy
    rw [C.adj, neg_neg, ← A.test _ (by omega) w hw,
      hz _ _ hn, C.herm.zero_right]
  | zero => exact C.herm.zero_left _
  | add y w _ _ hy hw => rw [C.herm.add_left, hy, hw, add_zero]
  | smul c y _ hy => rw [C.herm.smul_left, hy, mul_zero]

theorem kill_horizontal (A : StepProjection R p h G P)
    (nd : SeparatedAt G R h) (x : V) (hx : x ∈ layer C.herm R (p+1) h)
    (hz : ∀ a (n : ℕ), 0 < n → P (M a n x) = 0) : M 2 0 x = 0 := by
  refine nd (p+1) _ (C.zero_mode _ hx.1) ?_
  intro y hy
  have he : G (M 2 0 y) x = 0 := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (C.horizontal_image p h y hy)
    rw [← huv, C.herm.add_left, hx.2 _ (Nat.lt_succ_self p) u hu,
      C.images_orthogonal A hz hv, add_zero]
  rw [C.adj, neg_zero] at he
  exact he

/-- The singular representative is nonzero in the associated graded:
membership in the preceding step together with orthogonality would
contradict its already established restricted nondegeneracy. -/
theorem singular (A : StepProjection R p h G P) (hh : 0 < h) (nd : SeparatedAt G R h)
    (x : V) (hx : x ∈ layer C.herm R (p+1) h) (c : ℂ) (hne : x ≠ 0)
    (hf : M 1 0 x = 0) (hc : M 2 0 x = c • x)
    (hz : ∀ a (n : ℕ), 0 < n → P (M a n x) = M a n x) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1)) := by
  refine C.socle p h hh x hx.1 ?_ c hf hc ?_
  · exact fun hm => hne (nd p x hm (hx.2 p (Nat.lt_succ_self p)))
  · intro a n hn
    have hm := C.preserve a n (by omega) _ _ x hx.1
    have him := A.image (p+1) ((h : ℤ) - n) (by omega) _ hm
    rwa [hz a n hn] at him

/-- Even below the induction weight one may retain the *same* upper
bound in the finite Sugawara sum. -/
theorem lower_sugawara (A : StepProjection R p h G P)
    (x : V) (hx : x ∈ layer C.herm R (p+1) h)
    (i : Fin 3 × ℕ) (hi : i ∈ modes (Fin 3) h) :
    let y := P (M i.1 i.2 x)
    ∃ α : ℂ, contraction M h y = α • y + (-1 / 2 : ℂ) • casimir M y := by
  have hl := (mem_modes.mp hi).2
  have hm := A.image (p+1) ((h : ℤ) - i.2) (by omega) _
    (C.preserve i.1 i.2 (by omega) _ _ x hx.1)
  rw [← Nat.cast_sub hl] at hm
  exact ⟨_, C.sugawara p (h-i.2) h (Nat.sub_le _ _) _ hm⟩

theorem projected (A : StepProjection R p h G P) (hh : 0 < h)
    (hl : ∀ n : ℤ, n < h → SignedAt C.herm R n) (nd : SeparatedAt G R h) :
    ProjectedCurrent m h (layer C.herm R (p+1) h) M P (twist G (p+1)) z where
  hermitian := hermitian_twist C.herm _
  law := C.law
  central_zero := C.central
  adj a n x y := by rw [twist, twist, C.adj]
  stablePrefix := A.stable_of_action C.layerAction
  self := (A.signed (p+1)).self
  prefix_separates := (A.signed (p+1)).sep
  separates := A.layer_separates C.herm C.mono nd
  orth _ hx := A.orth le_rfl nd hx
  horizontal a _ hx := C.layerAction.horizontal a hx
  stableX _ hx := A.X_mem C.herm C.layerAction sugawaraWeight hx.1
  cutoff _ hx := C.cutoff hx.1
  joint _ hx := C.joint (p+1) h hh _ hx.1
  sugawara _ hx := C.sugawara _ h h le_rfl _ hx.1
  lower_sugawara := C.lower_sugawara A
  upper_pos := A.upper_pos C.layerAction hl
  lower_pos := A.lower_pos C.layerAction hl
  pair_nonneg := A.pair_nonneg C.layerAction hl
  socle := C.singular A hh nd
  cokernel := C.kill_horizontal A nd

/-- The filtered-current theorem at all weights and steps. -/
theorem all_weights : ∀ n : ℤ, SeparatedAt G R n ∧ SignedAt C.herm R n := by
  apply C.by_weight
  intro h hh hl hnd p x hx hne
  obtain ⟨P, A⟩ := exists_stepProjection R p h G C.herm (fun n _ => C.finite p n)
    (C.orth p) C.neg (fun n hn => hnd n hn p)
  have := C.finite (p+1) h
  have : FiniteDimensional ℂ (layer C.herm R (p+1) h) :=
    Submodule.finiteDimensional_of_le (layer_le C.herm R (p+1) h)
  obtain ⟨r, hr, he⟩ := (C.projected A hh hl (hnd _ le_rfl)).positive hh x hx hne
  rw [he, Complex.ofReal_re]
  exact hr

end Atlas28.CurrentData
end

#check @Atlas28.CurrentData.all_weights
#print Atlas28.CurrentData
#print Atlas28.SignedAt
#print Atlas28.SeparatedAt
#print axioms Atlas28.Square.exists_stepProjection
#print axioms Atlas28.Square.StepProjection.pair_nonneg
#print axioms Atlas28.HorizontalData.on_quotient
#print axioms Atlas28.CurrentData.separated
#print axioms Atlas28.CurrentData.all_weights
