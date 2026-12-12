import Atlas28.Exhaustive
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Rat
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The homogeneous quotient in the locked problem

Work directly with the complex finitely supported coefficients in Atlas.
The quotient here is the weight-h space modulo the full homogeneous
radial radical. It is constructed without choosing a basis of partitions.
Plane evaluation and coefficient conjugation both descend to the quotient.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace Atlas28.Descent

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

abbrev Entry := Word → Word → ℚ
abbrev radial (q : ℕ) : Entry := fun u v => matrixElement q u [] v

/-- Transposition preserves the defining vacuum data. -/
private theorem transpose {V : Type*} [AddCommGroup V] [Module ℂ V]
    {c : ℚ} {L : ℤ → Module.End ℂ V} {Ω : V} {B : LinearMap.BilinForm ℂ V}
    (d : VacuumData c L Ω B) : VacuumData c L Ω B.flip where
  normalized := d.normalized
  kill := d.kill
  adj n x y := by
    change B y (L n x) = B (L (-n) y) x
    rw [d.adj (-n), neg_neg]
  rel := d.rel

theorem radial_symm (q : ℕ) (u v : Word) : radial q u v = radial q v u := by
  obtain ⟨_, A⟩ := fock_action (centralCharge q)
  obtain ⟨_, d, _⟩ := A.to_vacuum
  apply Rat.cast_injective (α := ℂ)
  exact ((transpose d).radial_eq u v).trans (d.radial_eq v u).symm

theorem plane_symm (q h : ℕ) (u v : Word) : planeEntry q h u v = planeEntry q h v u := by
  obtain ⟨_, A⟩ := fock_action (centralCharge q)
  obtain ⟨_, d, _⟩ := A.to_vacuum
  apply Rat.cast_injective (α := ℂ)
  exact ((transpose d).planeEntry_eq h u v).trans (d.planeEntry_eq h v u).symm

def bar (a : State) : State := a.mapRange star (star_zero ℂ)

@[simp] theorem bar_apply (a : State) (u : Word) : bar a u = star (a u) := rfl

@[simp] theorem bar_bar (a : State) : bar (bar a) = a := by ext; simp

@[simp] theorem bar_support (a : State) : (bar a).support = a.support :=
  Finsupp.support_mapRange_eq (star_zero ℂ) a (by intro x hx; simpa using hx)

theorem bar_add (a b : State) : bar (a+b) = bar a + bar b := by ext; simp
theorem bar_smul (z : ℂ) (a : State) : bar (z • a) = star z • bar a := by
  ext
  simp

@[simp] theorem bar_word (u : Word) : bar (Finsupp.single u 1) = Finsupp.single u 1 := by
  rw [bar, Finsupp.mapRange_single, star_one]

private theorem star_rat (r : ℚ) : star (r : ℂ) = (r : ℂ) := by simp

theorem pairing_bar (e : Entry) (a b : State) :
    pairing e (bar a) (bar b) = star (pairing e a b) := by
  simp only [pairing, Finsupp.sum, bar_support, bar_apply, star_star, star_sum, star_mul, star_rat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pairing_hermitian (e : Entry) (hs : ∀ u v, e u v = e v u) (a b : State) :
    star (pairing e a b) = pairing e b a := by
  simp only [pairing, Finsupp.sum, star_sum, star_mul, star_star, star_rat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

def column (e : Entry) (b : State) : Word → ℂ := fun u =>
  b.sum fun v y => star y * (e u v : ℂ)

theorem pairing_linear (e : Entry) (a b : State) :
    pairing e a b = realize (column e b) a := by
  simp only [pairing, column, Finsupp.sum, realize_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pairing_sub (e : Entry) (a a' b : State) :
    pairing e (a-a') b = pairing e a b - pairing e a' b := by
  simp only [pairing_linear, map_sub]

theorem null_bar {q h : ℕ} {a : State} (ha : NullAt q h a) : NullAt q h (bar a) := by
  intro v hv
  have he := pairing_bar (radial q) a (Finsupp.single v 1)
  rw [bar_word, ha v hv, star_zero] at he
  exact he

/-- The carrier and its filtration before taking the radical. -/
abbrev Weight (h : ℕ) : Submodule ℂ State :=
  Finsupp.supported ℂ ℂ {u : Word | weight u = h}

theorem homogeneous {h : ℕ} (a : Weight h) : ∀ u ∈ a.val.support, weight u = h :=
  fun _ hu => (Finsupp.mem_supported ℂ a.val).mp a.property hu

def kernel (q h : ℕ) : Submodule ℂ (Weight h) where
  carrier := {a | NullAt q h a.val}
  zero_mem' := by
    intro v _
    change pairing (radial q) 0 (Finsupp.single v 1) = 0
    rw [pairing_linear, map_zero]
  add_mem' := by
    intro x y hx hy v hv
    change pairing (radial q) (x.val + y.val) (Finsupp.single v 1) = 0
    rw [pairing_linear, map_add, ← pairing_linear, ← pairing_linear, hx v hv, hy v hv, add_zero]
  smul_mem' := by
    intro z x hx v hv
    change pairing (radial q) (z • x.val) (Finsupp.single v 1) = 0
    rw [pairing_linear, map_smul, ← pairing_linear, hx v hv, smul_zero]

abbrev Simple (q h : ℕ) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := ℂ) (M := ↥(Weight h))) (kernel q h)

variable {q h : ℕ}

abbrev project (q : ℕ) (x : Weight h) : Simple q h := (kernel q h).mkQ x

theorem mk_zero (x : Weight h) : project q x = 0 ↔ NullAt q h x.val :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_sub (x y : Weight h) :
    project q x = project q y ↔ NullAt q h (x.val-y.val) := by
  rw [← sub_eq_zero, project, project, ← map_sub]
  exact mk_zero _

def conjWeight (x : Weight h) : Weight h :=
  ⟨bar x.val, (Finsupp.mem_supported ℂ _).mpr (by
    rw [bar_support]
    exact (Finsupp.mem_supported ℂ x.val).mp x.property)⟩

theorem conj_mk_eq {x y : Weight h} (he : project q x = project q y) :
    project q (conjWeight x) = project q (conjWeight y) := by
  have hz := null_bar ((mk_sub x y).mp he)
  have hsub : bar (x.val-y.val) = bar x.val - bar y.val := by ext; simp
  rw [hsub] at hz
  exact (mk_sub _ _).mpr hz

def rep (x : Simple q h) : Weight h := Classical.choose ((kernel q h).mkQ_surjective x)

theorem mk_rep (x : Simple q h) : project q (rep x) = x :=
  Classical.choose_spec ((kernel q h).mkQ_surjective x)

def rho (x : Simple q h) : Simple q h := project q (conjWeight (rep x))

@[simp] theorem rho_mk (x : Weight h) : rho (project q x) = project q (conjWeight x) :=
  conj_mk_eq (mk_rep _)

theorem rho_involutive (x : Simple q h) : rho (rho x) = x := by
  rw [show rho x = project q (conjWeight (rep x)) from rfl, rho_mk,
      show conjWeight (conjWeight (rep x)) = rep x by exact Subtype.ext (bar_bar _), mk_rep]

theorem rho_add (x y : Simple q h) : rho (x+y) = rho x + rho y := by
  obtain ⟨a, rfl⟩ := (kernel q h).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (kernel q h).mkQ_surjective y
  rw [← map_add]
  change rho (project q (a+b)) = rho (project q a) + rho (project q b)
  rw [rho_mk, rho_mk, rho_mk,
    show conjWeight (a+b) = conjWeight a + conjWeight b from Subtype.ext (bar_add _ _)]
  exact map_add _ _ _

theorem rho_smul (z : ℂ) (x : Simple q h) : rho (z • x) = star z • rho x := by
  obtain ⟨a, rfl⟩ := (kernel q h).mkQ_surjective x
  rw [← map_smul]
  change rho (project q (z • a)) = star z • rho (project q a)
  rw [rho_mk, rho_mk,
    show conjWeight (z • a) = star z • conjWeight a from Subtype.ext (bar_smul _ _)]
  exact map_smul _ _ _

/-- Compatibility with the very same radial quotient in either slot. -/
structure Descends (q h : ℕ) (e : Entry) : Prop where
  symm : ∀ u v, e u v = e v u
  zero : ∀ a b : Weight h, NullAt q h a.val → pairing e a.val b.val = 0

theorem plane_descends (q h : ℕ) : Descends q h (planeEntry q h) where
  symm := plane_symm q h
  zero _ b hn := null_plane hn (homogeneous b)

theorem radial_descends (q h : ℕ) : Descends q h (radial q) where
  symm := radial_symm q
  zero a b hn := by
    apply (plane_iff_radial_tests q h (h/2) a.val).mp
      ((plane_iff_null q h (h/2) le_rfl a.val).mpr hn) b.val
    intro u hu
    have hw := homogeneous b u hu
    exact ⟨hw, by have := twice_length_le_weight u; omega⟩

def form (e : Entry) (x y : Simple q h) : ℂ :=
  pairing e (rep x).val (rep y).val

namespace Descends

variable {e : Entry} (H : Descends q h e)
include H

theorem congr_left {a a' : Weight h} (b : Weight h) (ha : project q a = project q a') :
    pairing e a.val b.val = pairing e a'.val b.val := by
  apply sub_eq_zero.mp
  rw [← pairing_sub]
  exact H.zero (a-a') b ((mk_sub a a').mp ha)

theorem congr_right (a : Weight h) {b b' : Weight h} (hb : project q b = project q b') :
    pairing e a.val b.val = pairing e a.val b'.val := by
  rw [← pairing_hermitian e H.symm b.val a.val, ← pairing_hermitian e H.symm b'.val a.val,
    H.congr_left a hb]

theorem form_mk (a b : Weight h) :
    form e (project q a) (project q b) = pairing e a.val b.val := by
  rw [form, H.congr_left _ (mk_rep (project q a)), H.congr_right _ (mk_rep (project q b))]

theorem hermitian (x y : Simple q h) : star (form e x y) = form e y x :=
  pairing_hermitian e H.symm _ _

theorem real_structure (x y : Simple q h) : form e (rho x) (rho y) = star (form e x y) := by
  rw [rho, rho, H.form_mk]
  exact pairing_bar e _ _

theorem add_left (x y z : Simple q h) : form e (x+y) z = form e x z + form e y z := by
  obtain ⟨a, rfl⟩ := (kernel q h).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (kernel q h).mkQ_surjective y
  obtain ⟨c, rfl⟩ := (kernel q h).mkQ_surjective z
  rw [← map_add]
  change form e (project q (a+b)) (project q c) = form e (project q a) (project q c) + form e (project q b) (project q c)
  rw [H.form_mk, H.form_mk, H.form_mk]
  simp only [Submodule.coe_add, pairing_linear, map_add]

theorem smul_left (z : ℂ) (x y : Simple q h) : form e (z • x) y = z * form e x y := by
  obtain ⟨a, rfl⟩ := (kernel q h).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (kernel q h).mkQ_surjective y
  rw [← map_smul]
  change form e (project q (z • a)) (project q b) = z * form e (project q a) (project q b)
  rw [H.form_mk, H.form_mk]
  simp only [Submodule.coe_smul_of_tower, pairing_linear, map_smul, smul_eq_mul]

theorem add_right (x y z : Simple q h) : form e x (y+z) = form e x y + form e x z := by
  rw [← H.hermitian (y+z) x, H.add_left, star_add, H.hermitian, H.hermitian]

theorem smul_right (z : ℂ) (x y : Simple q h) :
    form e x (z • y) = star z * form e x y := by
  rw [← H.hermitian (z • y) x, H.smul_left, star_mul, H.hermitian, mul_comm]

end Descends

def step (q h p : ℕ) : Submodule ℂ (Simple q h) :=
  ((Finsupp.supported ℂ ℂ {u : Word | weight u = h ∧ u.length ≤ p}).comap
    (Weight h).subtype).map (kernel q h).mkQ

theorem mem_step {p : ℕ} {x : Simple q h} :
    x ∈ step q h p ↔ ∃ a : Weight h, InStep h p a.val ∧ project q a = x := by
  rw [step, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, fun _ hu => (Finsupp.mem_supported ℂ _).mp ha hu, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (Finsupp.mem_supported ℂ _).mpr (fun _ hu => ha _ hu), he⟩

theorem rho_step {p : ℕ} {x : Simple q h} (hx : x ∈ step q h p) :
    rho x ∈ step q h p := by
  obtain ⟨a, ha, rfl⟩ := mem_step.mp hx
  refine mem_step.mpr ⟨conjWeight a, ?_, (rho_mk _).symm⟩
  intro u hu
  exact ha u (by change u ∈ (bar a.val).support at hu; rwa [bar_support] at hu)

def word (q : ℕ) (w : Word) : Simple q (weight w) :=
  project q ⟨Finsupp.single w 1, (Finsupp.mem_supported ℂ _).mpr
    (fun u hu => (single_step (w := w) rfl le_rfl u hu).1)⟩

@[simp] theorem rho_word (q : ℕ) (w : Word) : rho (word q w) = word q w := by
  rw [word, rho_mk]
  exact congrArg (project q) (Subtype.ext (bar_word w))

theorem weighted {p : ℕ} {a : State} (ha : InStep h p a) : a ∈ Weight h :=
  (Finsupp.mem_supported ℂ a).mpr (fun _ hu => (ha _ hu).1)

theorem plane_nondegenerate (x : Simple q h)
    (hx : ∀ y, form (planeEntry q h) x y = 0) : x = 0 := by
  obtain ⟨a, hax⟩ := (kernel q h).mkQ_surjective x
  change project q a = x at hax
  rw [← hax, mk_zero]
  apply (plane_iff_null q h (h/2) le_rfl a.val).mp
  intro b hb
  let y : Weight h := ⟨b, weighted hb⟩
  exact ((plane_descends q h).form_mk a y).symm.trans (by rw [hax]; exact hx _)

theorem step_tests {e : Entry} (H : Descends q h e) (a : Weight h) (p : ℕ) :
    (∀ b, InStep h p b → pairing e a.val b = 0) ↔
    (∀ y ∈ step q h p, form e (project q a) y = 0) := by
  constructor
  · intro ho y hy
    obtain ⟨b, hb, rfl⟩ := mem_step.mp hy
    rw [H.form_mk]
    exact ho _ hb
  · intro ho b hb
    let u : Weight h := ⟨b,weighted hb⟩
    exact (H.form_mk a u).symm.trans (ho _ (mem_step.mpr ⟨u,hb,rfl⟩))

theorem zero_tests (x : Simple q h) (p : ℕ) :
    (∀ y ∈ step q h p, form (planeEntry q h) x y = 0) ↔
    (∀ y ∈ step q h p, form (radial q) x y = 0) := by
  have he := (step_tests (plane_descends q h) (rep x) p).symm.trans
    ((plane_iff_radial_tests q h p (rep x).val).trans (step_tests (radial_descends q h) (rep x) p))
  rwa [mk_rep] at he

def earlier (q h p : ℕ) : Submodule ℂ (Simple q h) :=
  ((Finsupp.supported ℂ ℂ {u : Word | weight u = h ∧ u.length < p}).comap
    (Weight h).subtype).map (kernel q h).mkQ

theorem earlier_tests (a : Weight h) (p : ℕ) :
    (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) →
      pairing (planeEntry q h) a.val b = 0) ↔
    (∀ y ∈ earlier q h p, form (planeEntry q h) (project q a) y = 0) := by
  constructor
  · intro ho y hy
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
    change form _ (project q a) (project q b) = 0
    rw [(plane_descends q h).form_mk]
    exact ho _ (fun _ hu => (Finsupp.mem_supported ℂ b.val).mp hb hu)
  · intro ho b hb
    let u : Weight h := ⟨b,(Finsupp.mem_supported ℂ _).mpr fun _ hu => (hb _ hu).1⟩
    have hu : project q u ∈ earlier q h p :=
      Submodule.mem_map.mpr ⟨u,(Finsupp.mem_supported ℂ b).mpr (fun _ ht => hb _ ht),rfl⟩
    exact ((plane_descends q h).form_mk a u).symm.trans (ho _ hu)

/-- Equivalence with the two original clauses. The quotient and its
real structure were constructed using only the fixed rational matrices. -/
theorem quotient_iff (q h p : ℕ) :
    (let B := pairing (planeEntry q h)
     (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
     (∀ a : State, InStep h p a → ¬ NullAt q h a →
       (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
       0 < (-1 : ℝ) ^ p * (B a a).re)) ↔
    (let G : Simple q h → Simple q h → ℂ := form (planeEntry q h)
     (∀ x ∈ step q h p, (∀ y ∈ step q h p, G x y = 0) → x = 0) ∧
     (∀ x ∈ step q h p, x ≠ 0 → (∀ y ∈ earlier q h p, G x y = 0) →
       0 < (-1 : ℝ)^p * (G x x).re)) := by
  have H := plane_descends q h
  constructor
  · rintro ⟨hn,hp⟩
    constructor
    · intro x hx ho
      obtain ⟨a,ha,rfl⟩ := mem_step.mp hx
      exact (mk_zero a).mpr (hn _ ha ((step_tests H a p).mpr ho))
    · intro x hx hne ho
      obtain ⟨a,ha,rfl⟩ := mem_step.mp hx
      rw [H.form_mk]
      exact hp _ ha (mt (mk_zero a).mpr hne) ((earlier_tests a p).mpr ho)
  · rintro ⟨hn,hp⟩
    constructor
    · intro a ha ho
      let x : Weight h := ⟨a,weighted ha⟩
      exact (mk_zero x).mp (hn _ (mem_step.mpr ⟨x,ha,rfl⟩) ((step_tests H x p).mp ho))
    · intro a ha hne ho
      let x : Weight h := ⟨a,weighted ha⟩
      have hv := hp (project q x) (mem_step.mpr ⟨x,ha,rfl⟩) (mt (mk_zero x).mp hne)
        ((earlier_tests x p).mp ho)
      rw [H.form_mk] at hv
      exact hv

end Atlas28.Descent
end

#check @Atlas28.Descent.quotient_iff
#check @Atlas28.Descent.plane_nondegenerate
#print axioms Atlas28.Descent.plane_descends
#print axioms Atlas28.Descent.radial_descends
#print axioms Atlas28.Descent.Descends.form_mk
#print axioms Atlas28.Descent.Descends.smul_right
#print axioms Atlas28.Descent.Descends.real_structure
#print axioms Atlas28.Descent.rho_involutive
#print axioms Atlas28.Descent.rho_smul
#print axioms Atlas28.Descent.rho_word
#print axioms Atlas28.Descent.rho_step
#print axioms Atlas28.Descent.plane_nondegenerate
#print axioms Atlas28.Descent.zero_tests
#print axioms Atlas28.Descent.quotient_iff
