module

public import Atlas28.Mobius

/-!
# A change of test coordinates on each length step

The conjugation is performed on the coefficients of the second state.
This description works even when the chosen representation was not
equipped with a conjugation. Only its normalized matrix elements enter.
In particular, no linear independence of the creation words is needed.
-/

@[expose] public section
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {q : ℕ} {L : ℤ → Module.End ℂ V} {Ω : V} {β : LinearMap.BilinForm ℂ V}

def testVector (X : Word → V) (b : State) : V :=
  b.sum fun w x => star x • X w

theorem testVector_mem (X : Word → V) {h p : ℕ} {b : State} (hb : InStep h p b) :
    testVector X b ∈ wordSpan X h p := by
  rw [testVector, Finsupp.sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, (hb w hw).1, (hb w hw).2, rfl⟩)

@[simp] theorem testVector_single (X : Word → V) (w : Word) :
    testVector X (Finsupp.single w 1) = X w := by
  simp [testVector]

theorem single_step {h p : ℕ} {w : Word} (hw : weight w = h) (hl : w.length ≤ p) :
    InStep h p (Finsupp.single w 1) := by
  intro u hu
  rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hu
  exact hu.symm ▸ And.intro hw hl

theorem pairing_column (X : Word → V) (B : LinearMap.BilinForm ℂ V)
    (T : Module.End ℂ V) {e : Word → Word → ℚ}
    (he : ∀ u v, (e u v : ℂ) = B (X u) (T (X v))) (a b : State) :
    pairing e a b = B (realize X a) (T (testVector X b)) := by
  simp only [pairing, Finsupp.sum, realize_apply, testVector]
  rw [map_sum T, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [map_smul T, LinearMap.map_smul₂, map_smul (B _), smul_eq_mul,
      smul_eq_mul, he, mul_assoc]

theorem test_on_span (X : Word → V) (B : LinearMap.BilinForm ℂ V)
    (T : Module.End ℂ V) {e : Word → Word → ℚ}
    (he : ∀ u v, (e u v : ℂ) = B (X u) (T (X v))) (h p : ℕ) (a : State) :
    (∀ b : State, InStep h p b → pairing e a b = 0) ↔
      ∀ y ∈ wordSpan X h p, B (realize X a) (T y) = 0 := by
  constructor
  · intro ho
    refine zero_on_wordSpan X ((B (realize X a)).comp T) ?_
    intro w hw hl
    have hz := ho _ (single_step hw hl)
    rwa [pairing_column X B T he, testVector_single] at hz
  · intro ho b hb
    rw [pairing_column X B T he]
    exact ho _ (testVector_mem X hb)

theorem twice_length_le_weight (u : Word) : 2 * u.length ≤ weight u := by
  induction u with
  | nil => simp [weight]
  | cons n u ih =>
    have hw : weight (n :: u) = n+2 + weight u := by simp [weight]
    rw [hw, List.length_cons]
    omega

namespace VacuumData

variable (d : VacuumData (centralCharge q) L Ω β)
include d

theorem plane_column (h : ℕ) (u v : Word) :
    (planeEntry q h u v : ℂ) =
      β (wordVector L Ω u) (planeOp (L (-1)) (L 1) h (wordVector L Ω v)) := by
  simp only [planeEntry, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    d.matrixElement_eq, virWord_append, virWord_replicate,
    planeOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem plane_test_iff (hkill : L (-1) Ω = 0) (h p : ℕ) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry q h) a b = 0) ↔
      ∀ y ∈ wordSpan (wordVector L Ω) h p, β (realize (wordVector L Ω) a) y = 0 := by
  rw [test_on_span _ β _ (d.plane_column h)]
  constructor
  · intro ho y hy
    obtain ⟨z, hz, rfl⟩ := d.plane_surjective hkill h p y hy
    exact ho z hz
  · exact fun ho y hy => ho _ (d.plane_preserves hkill h p y hy)

/-- The same right-testing space for the two forms at every weight and
every step, without imposing a homogeneous support condition on a. -/
theorem plane_iff_radial_tests (hkill : L (-1) Ω = 0) (h p : ℕ) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry q h) a b = 0) ↔
    (∀ b : State, InStep h p b → pairing (fun u v => matrixElement q u [] v) a b = 0) := by
  rw [d.plane_test_iff hkill]
  exact (test_on_span _ β LinearMap.id d.radial_eq h p a).symm

/-- At every exhaustive step we get the full radial radical exactly. -/
theorem plane_iff_null (hkill : L (-1) Ω = 0) (h p : ℕ) (hp : h / 2 ≤ p) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry q h) a b = 0) ↔ NullAt q h a := by
  rw [d.plane_test_iff hkill]
  have hs (v : Word) :
      pairing (fun u w => matrixElement q u [] w) a (Finsupp.single v 1) =
        β (realize (wordVector L Ω) a) (wordVector L Ω v) := by
    rw [pairing_column _ β LinearMap.id d.radial_eq, testVector_single]
    rfl
  constructor
  · intro ho v hv
    rw [hs]
    exact ho _ (Submodule.subset_span ⟨v, hv, by have := twice_length_le_weight v; omega, rfl⟩)
  · intro hn
    refine zero_on_wordSpan _ _ fun v hv _ => ?_
    rw [← hs]
    exact hn v hv

end VacuumData
end Atlas28
end

#check @Atlas28.VacuumData.plane_iff_radial_tests
#check @Atlas28.VacuumData.plane_iff_null
#print axioms Atlas28.pairing_column
#print axioms Atlas28.VacuumData.plane_column
#print axioms Atlas28.VacuumData.plane_iff_radial_tests
#print axioms Atlas28.VacuumData.plane_iff_null
