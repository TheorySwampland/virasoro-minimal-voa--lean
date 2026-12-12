module

public import Atlas28.Plane
public import Atlas28.Shift
public import Atlas28.WordFinite

/-!
# From radial layers to the two tests in Atlas 28

The assumptions refer only to the ordinary mode action, its vacuum, form,
real structure and radial layer signs. No plane orthogonality, plane sign
or nondegeneracy is assumed.
-/

@[expose] public section
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {q : ℕ} {L : ℤ → Module.End ℂ V} {Ω : V} {β : LinearMap.BilinForm ℂ V}
  {ρ : V →+ V}

/-- Compatibility with the real form in the question. -/
structure RealVacuum (q : ℕ) (L : ℤ → Module.End ℂ V) (Ω : V)
    (β : LinearMap.BilinForm ℂ V) (ρ : V →+ V) : Prop
    extends VacuumData (centralCharge q) L Ω β where
  translate : L (-1) Ω = 0
  antilinear : ∀ (c : ℂ) x, ρ (c • x) = (starRingEnd ℂ) c • ρ x
  vacuum : ρ Ω = Ω
  mode : ∀ (m : ℤ) x, ρ (L m x) = L m (ρ x)

namespace RealVacuum

variable (d : RealVacuum q L Ω β ρ)

include d

theorem fix_word (w : Word) : ρ (wordVector L Ω w) = wordVector L Ω w := by
  induction w with
  | nil => exact d.vacuum
  | cons n w ih => rw [wordVector_cons, d.mode, ih]

theorem plane_data :
    PlaneData (wordSpan (wordVector L Ω)) β ρ (L (-1)) (L 1) where
  finite := wordSpan_finite _
  mono := fun _ _ _ hp => wordSpan_mono _ hp
  stable := fun _ _ _ hx => rho_mem_wordSpan _ ρ d.antilinear d.fix_word hx
  down := fun _ _ _ hx => d.toVacuumData.L_one_mem_wordSpan d.translate hx
  up := fun _ _ _ hx => d.toVacuumData.L_neg_one_mem_wordSpan d.translate hx
  adj := by
    intro x y
    rw [d.adj, neg_neg]
  adj' := d.adj 1
  realE := d.mode 1

theorem plane_entry (h : ℕ) (u v : Word) :
    (planeEntry q h u v : ℂ) =
      β (planeOp (L (-1)) (L 1) h (wordVector L Ω u)) (wordVector L Ω v) := by
  rw [d.toVacuumData.planeEntry_eq, d.plane_data.op_form]

/-- This fixes the order of the complex scalar and its conjugate. -/
theorem plane_pairing (h : ℕ) (a b : State) :
    pairing (planeEntry q h) a b =
      β (planeOp (L (-1)) (L 1) h (realize (wordVector L Ω) a))
        (ρ (realize (wordVector L Ω) b)) :=
  pairing_op_eq _ β ρ d.antilinear d.fix_word _ (d.plane_entry h) a b

theorem radial_pairing (a b : State) :
    pairing (fun u v => matrixElement q u [] v) a b =
      β (realize (wordVector L Ω) a) (ρ (realize (wordVector L Ω) b)) :=
  pairing_eq _ β ρ d.antilinear d.fix_word d.toVacuumData.radial_eq a b

/-- The full homogeneous radial tests identify the kernel of realization
on the given step. Only radial signs through this step are needed. -/
theorem null_iff_of_radial {h p : ℕ} {a : State}
    (hs : RadialSign (wordSpan (wordVector L Ω)) β ρ p) (ha : InStep h p a) :
    NullAt q h a ↔ realize (wordVector L Ω) a = 0 := by
  let X := wordVector L Ω
  have cut : wordSpan X h p ≤ wordSpan X h h := by
    apply Submodule.span_mono
    rintro _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, (length_le_weight w).trans_eq hw, rfl⟩
  constructor
  · intro hn
    have ho := (nullAt_iff_orthogonal X β ρ d.antilinear d.fix_word
      d.toVacuumData.radial_eq (h := h) (a := a)).mp hn
    apply d.plane_data.step_nondegenerate hs (realize_mem X ha)
    intro y hy
    rw [d.plane_data.op_adj]
    exact ho _ (cut (d.plane_data.op_mem h p y hy))
  · exact nullAt_of_realize_eq_zero X β ρ d.antilinear d.fix_word d.toVacuumData.radial_eq

/-- Both conclusions with the exact Atlas representative tests. The bound on
the radial input is only the requested step, uniformly in the weight. -/
theorem of_radial (h p : ℕ)
    (hs : RadialSign (wordSpan (wordVector L Ω)) β ρ p) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  let X := wordVector L Ω
  let T := planeOp (L (-1)) (L 1) h
  have hk : ∀ a, realize X a = 0 → NullAt q h a :=
    fun _ => nullAt_of_realize_eq_zero X β ρ d.antilinear d.fix_word d.toVacuumData.radial_eq
  have ht : ∀ (i : ℕ) (a : State),
      (∀ b : State, InStep h i b → pairing (planeEntry q h) a b = 0) →
      ∀ y ∈ wordSpan X h i, β (T (realize X a)) y = 0 :=
    fun _ _ hz => pairing_eq_zero_on_span X β ρ d.antilinear d.fix_word T
      (entry := planeEntry q h) (d.plane_entry h) hz
  constructor
  · intro a ha ho
    exact hk a (d.plane_data.step_nondegenerate hs (realize_mem X ha) (ht p a ho))
  · intro a ha hn ho
    change 0 < (-1 : ℝ) ^ p * (pairing (planeEntry q h) a a).re
    rw [d.plane_pairing]
    refine d.plane_data.layer_pos hs (realize_mem X ha) (fun he => hn (hk a he)) ?_
    intro i hi
    apply ht i a
    intro b hb
    exact ho b fun u hu => ⟨(hb u hu).1, lt_of_le_of_lt (hb u hu).2 hi⟩

end RealVacuum
end Atlas28
end
