module

public import Atlas28.Lowest
public import Atlas28.SquareCurrent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A projection onto the previous step through a finite weight bound

The restriction to a single step may be indefinite. Its nonsingularity and
finite dimension solve the projection equations by testing on a finite
basis. The ambient space may be infinite dimensional. Summing the projections
over weights through the bound gives one projection for the local calculation
in `SquareProjection`. No positivity assumptions enter this construction.
-/

@[expose] public section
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
    letI := finite _ (hw i)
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
