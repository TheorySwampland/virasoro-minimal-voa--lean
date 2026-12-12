/-
The stability of the span of negative words adapts LeanVOA
faedf8eb9e3fe275d3ac09e645aac694e496e965, VOA/Examples/VirasoroSpanning.lean,
lines 62–106. Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license (see input/leanvoa/LICENSE).
-/
module

public import Atlas28.Moment
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A vacuum functional on the cyclic subspace

This construction needs an action with a nonzero vacuum, not a VOA.
The nonzero eigenspaces of L₀ do not meet the vacuum line. A functional
equal to one on the vacuum and zero on these eigenspaces gives a dual
vacuum after restriction to the span of negative words. Every nonempty
word has weight at least two, which is needed at mode 1.
-/

@[expose] public section
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def anomaly (c : ℚ) (m n : ℤ) : ℂ :=
  if m+n = 0 then ((m : ℂ)^3-m)/12 * (c : ℂ) else 0

def modeLaw (c : ℚ) (L : ℤ → Module.End ℂ V) : Prop :=
  ∀ (m n : ℤ) x, L m (L n x) - L n (L m x) =
    ((m : ℂ)-n) • L (m+n) x + anomaly c m n • x

structure Cyclic (c : ℚ) (L : ℤ → Module.End ℂ V) (Ω : V) : Prop where
  nonzero : Ω ≠ 0
  kill : ∀ m : ℤ, -1 ≤ m → L m Ω = 0
  comm : modeLaw c L

namespace Cyclic

def space (L : ℤ → Module.End ℂ V) (Ω : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (wordVector L Ω))

variable {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V}

theorem word_mem (u : Word) : wordVector L Ω u ∈ space L Ω :=
  Submodule.subset_span ⟨u, rfl⟩

def vacuum (L : ℤ → Module.End ℂ V) (Ω : V) : space L Ω := ⟨Ω, word_mem []⟩

theorem create (i : ℕ) {x : V} (hx : x ∈ space L Ω) :
    L (-(2 + (i : ℤ))) x ∈ space L Ω := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨u, rfl⟩ := hx; exact word_mem (i :: u)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

variable (A : Cyclic c L Ω)

include A

theorem stable_word (m : ℤ) (u : Word) :
    L m (wordVector L Ω u) ∈ space L Ω := by
  induction u generalizing m with
  | nil =>
    rw [wordVector_nil]
    rcases le_or_gt (-1) m with hm|hm
    · rw [A.kill m hm]; exact Submodule.zero_mem _
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(2+(i : ℤ)) := ⟨(-m-2).toNat, by omega⟩
      exact word_mem [i]
  | cons i u ih =>
    rw [wordVector_cons, sub_eq_iff_eq_add.mp (A.comm m _ _)]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (ih _))
      (Submodule.smul_mem _ _ (word_mem u))) (create i (ih _))

theorem stable (m : ℤ) : ∀ x ∈ space L Ω, L m x ∈ space L Ω := by
  have h : space L Ω ≤ (space L Ω).comap (L m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact A.stable_word m u
  exact fun _ hx => h hx

def mode (A : Cyclic c L Ω) (m : ℤ) : Module.End ℂ (space L Ω) :=
  (L m).restrict (A.stable m)

theorem mode_comm : modeLaw c A.mode := by
  intro m n x
  exact Subtype.ext (A.comm m n x.val)

theorem mode_kill (m : ℤ) (hm : -1 ≤ m) : A.mode m (vacuum L Ω) = 0 :=
  Subtype.ext (A.kill m hm)

private theorem shift {x : V} {a : ℂ} (hx : L 0 x = a • x) (m : ℤ) :
    L 0 (L m x) = (a-m) • L m x := by
  have he := sub_eq_iff_eq_add.mp (A.comm 0 m x)
  simpa [anomaly, hx, sub_eq_add_neg, add_smul, add_comm] using he

theorem grade (u : Word) :
    L 0 (wordVector L Ω u) = (weight u : ℂ) • wordVector L Ω u := by
  induction u with
  | nil => simp [weight, wordVector_nil, A.kill 0 (by omega)]
  | cons i u ih =>
    rw [wordVector_cons, A.shift ih]
    have hw : weight (i::u) = i+2 + weight u := by simp [weight]
    rw [hw]
    congr 1
    push_cast
    ring

theorem dual_vacuum :
    ∃ f : space L Ω →ₗ[ℂ] ℂ, f (vacuum L Ω) = 1 ∧
      ∀ (i : ℤ), i ≤ 1 → ∀ x, f (A.mode i x) = 0 := by
  let J : Set ℂ := {a | a ≠ 0}
  let P : Submodule ℂ V := ⨆ a ∈ J, Module.End.eigenspace (L 0) a
  have hd : Disjoint (Module.End.eigenspace (L 0) 0) P :=
    (Module.End.eigenspaces_iSupIndep (L 0)).disjoint_biSup (by simp [J])
  have hv : Ω ∈ Module.End.eigenspace (L 0) 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact A.kill 0 (by omega)
  have hn : Ω ∉ P := fun hh => A.nonzero (Submodule.disjoint_def.mp hd Ω hv hh)
  obtain ⟨f, hf, hvac⟩ := LinearMap.exists_extend_of_notMem (0 : P →ₗ[ℂ] ℂ) hn 1
  refine ⟨f.comp (space L Ω).subtype, hvac, ?_⟩
  intro i hi
  have hw (u : Word) : f (L i (wordVector L Ω u)) = 0 := by
    by_cases he : (weight u : ℤ) = i
    · cases u with
      | nil =>
        simp only [weight, List.map_nil, List.sum_nil] at he
        rw [wordVector_nil, A.kill i (by omega), map_zero]
      | cons k u =>
        simp only [weight, List.map_cons, List.sum_cons] at he
        omega
    have ha : (weight u : ℂ) - i ∈ J := by
      exact sub_ne_zero.mpr (by exact_mod_cast he)
    have hm := Module.End.mem_eigenspace_iff.mpr (A.shift (A.grade u) i)
    have hp : L i (wordVector L Ω u) ∈ P :=
      (le_iSup_of_le ((weight u : ℂ) - i) (le_iSup_of_le ha le_rfl) :
        Module.End.eigenspace (L 0) ((weight u : ℂ) - i) ≤ P) hm
    exact LinearMap.congr_fun hf ⟨_, hp⟩
  have h : space L Ω ≤ LinearMap.ker (f.comp (L i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact hw u
  exact fun x => LinearMap.mem_ker.mp (h x.property)

end Cyclic
end Atlas28
end

/-!
## Evaluation pairing

The original action and its contragredient give a normalized bilinear
pairing. Only the word matrix of this pairing is used. No definiteness
or nondegeneracy of this auxiliary space is asserted.
-/
noncomputable section
namespace Atlas28.Cyclic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V}

abbrev Pair (V : Type*) [AddCommGroup V] [Module ℂ V] := V × (V →ₗ[ℂ] ℂ)

def liftMode (M : ℤ → Module.End ℂ V) (n : ℤ) : Module.End ℂ (Pair V) where
  toFun x := (M n x.1, x.2.comp (M (-n)))
  map_add' x y := Prod.ext (map_add _ x.1 y.1) (LinearMap.ext fun _ => rfl)
  map_smul' a x := Prod.ext (map_smul _ a x.1) (LinearMap.ext fun _ => rfl)

def evaluation (V : Type*) [AddCommGroup V] [Module ℂ V] : LinearMap.BilinForm ℂ (Pair V) where
  toFun x := x.2.comp (LinearMap.fst ℂ V (V →ₗ[ℂ] ℂ))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem anomaly_flip (c : ℚ) (m n : ℤ) : anomaly c (-n) (-m) = anomaly c m n := by
  by_cases h : m+n=0
  · rw [show -n = m by omega, show -m = n by omega]
  · have h' : -n + -m ≠ 0 := by omega
    simp only [anomaly, ite_eq_right h', ite_eq_right h]

theorem lift_law (M : ℤ → Module.End ℂ V) (hm : modeLaw c M) :
    modeLaw c (liftMode M) := by
  intro m n x
  refine Prod.ext (hm m n x.1) ?_
  apply LinearMap.ext
  intro y
  change x.2 (M (-n) (M (-m) y)) - x.2 (M (-m) (M (-n) y)) =
    ((m : ℂ) - n) • x.2 (M (-(m+n)) y) + anomaly c m n • x.2 y
  rw [← map_sub, hm, map_add, map_smul, map_smul, anomaly_flip, neg_add_rev,
    Int.cast_neg, Int.cast_neg, neg_sub_neg]

/-- A nonzero cyclic vacuum suffices to realize the locked evaluator. -/
theorem to_vacuum (A : Cyclic c L Ω) :
    ∃ v : Pair (space L Ω), VacuumData c (liftMode A.mode) v (evaluation (space L Ω)) ∧
      liftMode A.mode (-1) v = 0 := by
  obtain ⟨f, hf, hz⟩ := A.dual_vacuum
  let v : Pair (space L Ω) := (vacuum L Ω, f)
  have hkill (m : ℤ) (hm : -1 ≤ m) : liftMode A.mode m v = 0 :=
    Prod.ext (A.mode_kill m hm) (LinearMap.ext fun x => hz (-m) (by omega) x)
  refine ⟨v, ⟨hf, fun m hm => hkill m (by omega), fun _ _ _ => rfl, ?_⟩, hkill _ le_rfl⟩
  intro m n
  apply LinearMap.ext
  intro x
  have hl := lift_law A.mode A.mode_comm m n x
  by_cases h : m+n = 0 <;>
    simpa only [anomaly, h, ite_true, ite_false, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
      zero_smul] using hl

end Atlas28.Cyclic
end

#check @Atlas28.Cyclic.to_vacuum
#print axioms Atlas28.Cyclic.stable
#print axioms Atlas28.Cyclic.dual_vacuum
#print axioms Atlas28.Cyclic.lift_law
#print axioms Atlas28.Cyclic.to_vacuum
