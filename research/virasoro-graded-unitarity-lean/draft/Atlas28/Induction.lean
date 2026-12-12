/-
The restricted-radical argument is adapted to ambient weight spaces from
VOA/Examples/AffineSl2BelowCriticalNoWall.lean (LeanVOA faedf8eb).
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in ../VOA/LICENSE.
-/
module

public import Atlas28.Layer
public import Atlas28.HorizontalCore
public import Atlas28.LowestCurrent

/-!
# Induction by weight for the corrected current filtration

The layer computation uses a projection onto already separated steps. We
first derive separation at the new weight from signs only at strictly lower
weights. The sign step may then use these new separation conclusions, but
no same-weight positivity.
-/

@[expose] public section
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
