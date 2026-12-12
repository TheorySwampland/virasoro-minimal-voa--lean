module

public import ResearchAtlas.Atlas0028VirasoroGradedUnitarity.Definition
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# From the Atlas representatives to the length filtration

The family of vacuum words may contain linear relations, including null vectors.
We use the image of all supported combinations, with no independence hypothesis.
The bilinear form receives the conjugate of the second representative.
-/

@[expose] public section
noncomputable section

namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (X : Word → V)

/-- Linear extension of the chosen family of real words. -/
def realize : State →ₗ[ℂ] V := Finsupp.linearCombination ℂ X

theorem realize_apply (a : State) :
    realize X a = a.sum fun w c => c • X w := rfl

@[simp] theorem realize_single (w : Word) :
    realize X (Finsupp.single w 1) = X w := by
  rw [realize, Finsupp.linearCombination_single, one_smul]

/-- All orders of the modes are allowed in each homogeneous length step. -/
def wordSpan (h p : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ w : Word, weight w = h ∧ w.length ≤ p ∧ X w = x}

/-- The image of the entire step of representatives, including its linear relations. -/
theorem realize_range (h p : ℕ) (x : V) :
    x ∈ wordSpan X h p ↔ ∃ a : State, InStep h p a ∧ realize X a = x := by
  have hs : {y | ∃ w : Word, weight w = h ∧ w.length ≤ p ∧ X w = y} =
      X '' {w : Word | weight w = h ∧ w.length ≤ p} := by
    apply Set.ext
    intro y
    exact ⟨fun ⟨w, hw, hl, he⟩ => ⟨w, ⟨hw, hl⟩, he⟩,
      fun ⟨w, ⟨hw, hl⟩, he⟩ => ⟨w, hw, hl, he⟩⟩
  rw [wordSpan, hs, Finsupp.mem_span_image_iff_linearCombination]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, fun _ hw => (Finsupp.mem_supported ℂ a).mp ha hw, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (Finsupp.mem_supported ℂ a).mpr (fun w hw => ha w hw), he⟩

theorem realize_mem {h p : ℕ} {a : State} (ha : InStep h p a) :
    realize X a ∈ wordSpan X h p :=
  (realize_range X h p _).mpr ⟨a, ha, rfl⟩

theorem wordSpan_mono {h p p' : ℕ} (hp : p ≤ p') :
    wordSpan X h p ≤ wordSpan X h p' := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, hl, he⟩
  exact ⟨w, hw, hl.trans hp, he⟩

theorem length_le_weight (w : Word) : w.length ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Testing a linear functional on individual words suffices on their span. -/
theorem zero_on_wordSpan {h p : ℕ} (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ w : Word, weight w = h → w.length ≤ p → f (X w) = 0) :
    ∀ y ∈ wordSpan X h p, f y = 0 := by
  have hle : wordSpan X h p ≤ LinearMap.ker f := by
    rw [wordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, hl, rfl⟩
    exact LinearMap.mem_ker.mpr (hf w hw hl)
  exact fun _ hy => LinearMap.mem_ker.mp (hle hy)

variable (β : LinearMap.BilinForm ℂ V) (ρ : V →+ V)
variable (hρ : ∀ (c : ℂ) (x : V), ρ (c • x) = (starRingEnd ℂ) c • ρ x)
variable (hfix : ∀ w, ρ (X w) = X w)
variable {entry : Word → Word → ℚ}

include hρ hfix

/-- Insert a linear operator in the first slot before conjugating the second.
In particular this covers the finite plane operator and the identity. -/
theorem pairing_op_eq (T : Module.End ℂ V)
    (hentry : ∀ u v, (entry u v : ℂ) = β (T (X u)) (X v)) (a b : State) :
    pairing entry a b = β (T (realize X a)) (ρ (realize X b)) := by
  simp only [pairing, realize_apply, Finsupp.sum]
  rw [map_sum T, map_sum ρ, LinearMap.map_sum₂]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul T, hρ, hfix, LinearMap.map_smul₂, map_smul (β _),
    smul_eq_mul, smul_eq_mul, starRingEnd_apply, hentry, mul_assoc]

theorem pairing_eq (hentry : ∀ u v, (entry u v : ℂ) = β (X u) (X v)) (a b : State) :
    pairing entry a b = β (realize X a) (ρ (realize X b)) :=
  pairing_op_eq X β ρ hρ hfix LinearMap.id hentry a b

/-- Orthogonality against every supported representative tests the whole step. -/
theorem pairing_eq_zero_on_span (T : Module.End ℂ V)
    (hentry : ∀ u v, (entry u v : ℂ) = β (T (X u)) (X v))
    {h p : ℕ} {a : State} (ht : ∀ b : State, InStep h p b → pairing entry a b = 0) :
    ∀ y ∈ wordSpan X h p, β (T (realize X a)) y = 0 := by
  apply zero_on_wordSpan X
  intro w hw hl
  have hs : InStep h p (Finsupp.single w 1) := by
    simp [InStep, hw, hl]
  have hz := ht _ hs
  rw [pairing_op_eq X β ρ hρ hfix T hentry, realize_single, hfix] at hz
  exact hz

/-- A representative killed by the quotient passes every radial test. -/
theorem nullAt_of_realize_eq_zero {q h : ℕ} {a : State}
    (hentry : ∀ u v, (matrixElement q u [] v : ℂ) = β (X u) (X v))
    (ha : realize X a = 0) : NullAt q h a := by
  intro w _
  rw [pairing_eq X β ρ hρ hfix (entry := fun u v => matrixElement q u [] v) hentry,
    ha, LinearMap.map_zero₂]

/-- The length cutoff `h` already includes every word of weight `h`. -/
theorem nullAt_iff_orthogonal {q h : ℕ} {a : State}
    (hentry : ∀ u v, (matrixElement q u [] v : ℂ) = β (X u) (X v)) :
    NullAt q h a ↔ ∀ y ∈ wordSpan X h h, β (realize X a) y = 0 := by
  constructor
  · intro hn
    apply zero_on_wordSpan X
    intro w hw _
    have ht := hn w hw
    rw [pairing_eq X β ρ hρ hfix (entry := fun u v => matrixElement q u [] v) hentry,
      realize_single, hfix] at ht
    exact ht
  · intro ht w hw
    rw [pairing_eq X β ρ hρ hfix (entry := fun u v => matrixElement q u [] v) hentry,
      realize_single, hfix]
    exact ht _ (Submodule.subset_span ⟨w, hw, (length_le_weight w).trans_eq hw, rfl⟩)

/-- Under nondegeneracy on the full weight space, the radial radical is precisely
the kernel of the map of representatives, for any filtration step. -/
theorem nullAt_iff_realize_eq_zero {q h p : ℕ} {a : State}
    (hentry : ∀ u v, (matrixElement q u [] v : ℂ) = β (X u) (X v))
    (ha : InStep h p a)
    (hnd : ∀ x ∈ wordSpan X h h, (∀ y ∈ wordSpan X h h, β x y = 0) → x = 0) :
    NullAt q h a ↔ realize X a = 0 := by
  constructor
  · intro hn
    have ha' : InStep h h a := by
      intro w hw
      exact ⟨(ha w hw).1, (length_le_weight w).trans_eq (ha w hw).1⟩
    exact hnd _ (realize_mem X ha')
      ((nullAt_iff_orthogonal X β ρ hρ hfix hentry).mp hn)
  · exact nullAt_of_realize_eq_zero X β ρ hρ hfix hentry

end Atlas28
end
