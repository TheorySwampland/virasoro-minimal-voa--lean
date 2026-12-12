import Atlas28.Cyclic
import Atlas28.Tests
import VOA.Examples.VirasoroNonvanishing

/-!
# Plane and radial tests at every length, for the locked evaluator

We use the linear-dilaton Virasoro action from LeanVOA solely to realize
the recursive scalar moments. No simplicity or unitarity of a Fock
representation enters. The conclusions refer to the given State, InStep,
pairing and NullAt, with no representation premise.
-/
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

/-- The background charge may be complex. -/
theorem fock_action (c : ℚ) : ∃ z : ℂ, Cyclic c (VOA.Lld z) VOA.vacuum := by
  obtain ⟨z, hz⟩ := VOA.exists_lam (c : ℂ)
  refine ⟨z, VOA.vacuum_ne_zero, fun _ hn => VOA.Lld_vacuum z hn, ?_⟩
  intro m n x
  have hh := LinearMap.congr_fun (VOA.Lld_virasoro z m n) x
  simpa only [anomaly, hz, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply] using hh

/-- For every parameter, every weight and every length, the annihilator
of the plane tests equals the annihilator of the radial tests. -/
theorem plane_iff_radial_tests (q h p : ℕ) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry q h) a b = 0) ↔
    (∀ b : State, InStep h p b → pairing (fun u v => matrixElement q u [] v) a b = 0) := by
  obtain ⟨_, A⟩ := fock_action (centralCharge q)
  obtain ⟨_, d, ht⟩ := A.to_vacuum
  exact d.plane_iff_radial_tests ht h p a

/-- The same equivalence for the exact strict length test of Atlas 28.
At step zero, the second state has empty support. -/
theorem plane_iff_radial_earlier (q h p : ℕ) (a : State) :
    (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) →
      pairing (planeEntry q h) a b = 0) ↔
    (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) →
      pairing (fun u v => matrixElement q u [] v) a b = 0) := by
  cases p with
  | zero =>
    have hz (b : State) (hb : ∀ u ∈ b.support, weight u = h ∧ u.length < 0) : b = 0 := by
      by_contra hn
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hn
      exact (Nat.not_lt_zero _ (hb u hu).2).elim
    constructor <;> intro _ b hb <;> rw [hz b hb] <;> simp [pairing]
  | succ p =>
    simpa only [InStep, Nat.lt_succ_iff] using plane_iff_radial_tests q h p a

/-- The complete radial radical can be tested by the plane form as soon
as the filtration bound exhausts this weight. -/
theorem plane_iff_null (q h p : ℕ) (hp : h / 2 ≤ p) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry q h) a b = 0) ↔ NullAt q h a := by
  obtain ⟨_, A⟩ := fock_action (centralCharge q)
  obtain ⟨_, d, ht⟩ := A.to_vacuum
  exact d.plane_iff_null ht h p hp a

theorem null_plane {q h : ℕ} {a b : State} (hn : NullAt q h a)
    (hb : ∀ u ∈ b.support, weight u = h) : pairing (planeEntry q h) a b = 0 := by
  apply (plane_iff_null q h (h/2) le_rfl a).mpr hn b
  intro u hu
  have he := hb u hu
  exact ⟨he, by have := twice_length_le_weight u; omega⟩

/-- Both original conclusions for every step after the last possible
word length. The strict test now includes every word of this weight. -/
theorem graded_unitary_stabilized (q h p : ℕ) (hp : h / 2 < p) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  constructor
  · exact fun a _ => (plane_iff_null q h p hp.le a).mp
  · intro a _ hn ho
    exfalso
    apply hn
    refine (plane_iff_null q h (h/2) le_rfl a).mp ?_
    intro b hb
    exact ho b (fun u hu => ⟨(hb u hu).1, lt_of_le_of_lt (hb u hu).2 hp⟩)

end Atlas28
end

#check @Atlas28.plane_iff_radial_tests
#check @Atlas28.plane_iff_radial_earlier
#check @Atlas28.plane_iff_null
#check @Atlas28.graded_unitary_stabilized
#print axioms VOA.Lld_virasoro
#print axioms VOA.Lld_vacuum
#print axioms VOA.exists_lam
#print axioms Atlas28.fock_action
#print axioms Atlas28.plane_iff_radial_tests
#print axioms Atlas28.plane_iff_radial_earlier
#print axioms Atlas28.plane_iff_null
#print axioms Atlas28.null_plane
#print axioms Atlas28.graded_unitary_stabilized
