module

public import Atlas28.Induction
public import Atlas28.SquareLayer

/-!
# Graded sign for a filtered boundary current module

The hypotheses are on unprojected currents only. The singular-vector and
horizontal-image inputs are used in different zero-energy cases. The
projection at weight h is constructed locally after proving separation at
h. This avoids assuming the desired positivity to obtain the projection.
-/

@[expose] public section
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
  haveI := C.finite (p+1) h
  haveI : FiniteDimensional ℂ (layer C.herm R (p+1) h) :=
    Submodule.finiteDimensional_of_le (layer_le C.herm R (p+1) h)
  obtain ⟨r, hr, he⟩ := (C.projected A hh hl (hnd _ le_rfl)).positive hh x hx hne
  rw [he, Complex.ofReal_re]
  exact hr

end Atlas28.CurrentData
end
