module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Fintype.Fin

/-!
# The zero-mode image of the corrected current filtration

A negative current passing through a Sugawara creation operator produces
another negative current at the sum of their depths. This term has one less
factor and itself belongs to the current image. Thus the image of every
horizontal mode already lies in the sum of the negative-current images,
even before factoring out the previous step.

Only mode relations and homogeneous spanning by words enter the proof.
No separation, positivity or choice of a complementary layer is required.
-/

@[expose] public section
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
  stress : ∀ r p h x, x ∈ R p h → T r x ∈ R (p+1) (h + r + 2)
  bracket : ∀ a b (n : ℕ), 0 < n → ∀ x,
    M a 0 (M b (-(n : ℤ)) x) =
      (∑ c, f a b c • M c (-(n : ℤ)) x) + M b (-(n : ℤ)) (M a 0 x)
  covariance : ∀ r a (m : ℤ) x, T r (M a m x) =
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
