/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 groups the diagonal and inclusion definitions with the generators.
-- Source files are TwoSeriesJetPoincareArr, TwoSeriesArrangementSym and
-- TwoSeriesArrangementGen. The separate example at index two is omitted.
import VOA.Examples.TwoSeriesJetPoincareVdm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace VOA.TwoSeries.JetPoincareArr
open MvPolynomial Finset JetPoincareVdm
noncomputable section
variable {k : ℕ}

/-! ### Diagonals -/

/-- The substitution `x_s ↦ x_{s₀}` for `s ∈ S`. -/
def collapseTo (s₀ : Fin k) (S : Finset (Fin k)) (i : Fin k) : Fin k := if i ∈ S then s₀ else i

/-- `Y` vanishes on the diagonal `{x_s = x_{s'} : s, s' ∈ S}`. -/
def VanishOn (S : Finset (Fin k)) (Y : XP k) : Prop := ∀ s₀ ∈ S, rename (collapseTo s₀ S) Y = 0

/-- `W_n = span {x_l^N Y : Y vanishes on every n-fold diagonal not involving x_l}`. -/
def Wn (k N n : ℕ) : Submodule ℂ (XP k) :=
  Submodule.span ℂ {Z | ∃ (l : Fin k) (Y : XP k),
    (∀ S : Finset (Fin k), #S = n → l ∉ S → VanishOn S Y) ∧ Z = X l ^ N * Y}

/-- **The arrangement inclusion** (the named input for `n ≥ 3`). -/
def ArrangementInclusion (n : ℕ) : Prop :=
  ∀ (k N : ℕ) (f : XP k), (∀ σ : Equiv.Perm (Fin k), rename σ f = f) → f ∈ Lid k N →
    (∀ S : Finset (Fin k), #S = n → VanishOn S f) → f ∈ Wn k N n

end
end VOA.TwoSeries.JetPoincareArr

namespace VOA.TwoSeries.ArrangementSym
open MvPolynomial Finset JetPoincareVdm JetPoincareArr
noncomputable section

/-- **The narrowed arrangement inclusion**: `ArrangementInclusion n` restricted to symmetric,
homogeneous `f` of degree `d`, in the window used by `JetPoincareCoreT0 n`. -/
def SymArrangementInclusion (n : ℕ) : Prop :=
  ∀ (N k d : ℕ), 2 ≤ N → n + 2 ≤ k → 2 * N ≤ d → 2 * N + k < d + n + 2 →
    ∀ f : XP k, f.IsHomogeneous d → (∀ σ : Equiv.Perm (Fin k), rename σ f = f) →
      f ∈ Lid k N → (∀ S : Finset (Fin k), #S = n → VanishOn S f) → f ∈ Wn k N n

/-- The narrowed input is implied by the full one. -/
theorem symArrangementInclusion_of_arrangementInclusion {n : ℕ} (h : ArrangementInclusion n) :
    SymArrangementInclusion n :=
  fun _ k _ _ _ _ _ f _ hσ hL hV => h k _ f hσ hL hV

end
end VOA.TwoSeries.ArrangementSym

namespace VOA.TwoSeries.ArrangementGen

open MvPolynomial Finset JetPoincareVdm JetPoincareArr

noncomputable section

variable {k : ℕ}

/-! ### Vanishing and the ideal property of `W_n` -/

theorem vanishOn_mul_left {S : Finset (Fin k)} {Y : XP k} (g : XP k) (hY : VanishOn S Y) :
    VanishOn S (g * Y) := by
  intro s₀ hs₀
  rw [map_mul, hY s₀ hs₀, mul_zero]

/-- Divisibility by a pair factor inside `S` forces vanishing on the diagonal of `S`. -/
theorem vanishOn_of_dvd {S : Finset (Fin k)} {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S)
    {Y : XP k} (h : (X b - X a : XP k) ∣ Y) : VanishOn S Y := by
  obtain ⟨u, rfl⟩ := h
  intro s₀ _
  rw [map_mul, map_sub, rename_X, rename_X]
  simp [collapseTo, ha, hb]

/-- `W_n` is closed under multiplication by polynomials. -/
theorem mul_mem_Wn {N n : ℕ} (g : XP k) {w : XP k} (hw : w ∈ Wn k N n) : g * w ∈ Wn k N n := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, Y, hY, rfl⟩ := hx
    refine Submodule.subset_span ⟨l, g * Y, fun S hS hlS => vanishOn_mul_left g (hY S hS hlS), ?_⟩
    ring
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-! ### The Laplace step -/

variable {r : ℕ}

/-- **The Laplace step.** If every cofactor `C · Δ(pt \ pt p)` vanishes on the `n`-fold
diagonals avoiding `pt p`, then `C · dD pt m ∈ W_n` for `m ≥ N`. -/
theorem mul_dD_mem_Wn {n N m : ℕ} (hm : N ≤ m) (pt : Fin (r + 1) → Fin k) (C : XP k)
    (hC : ∀ p : Fin (r + 1), ∀ S : Finset (Fin k), #S = n → pt p ∉ S →
      VanishOn S (C * vdm (fun p' => pt (p.succAbove p')))) :
    C * dD pt m ∈ Wn k N n := by
  rw [dD_laplace, mul_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  refine Submodule.subset_span ⟨pt p, X (pt p) ^ (m - N) * ((-1) ^ ((p : ℕ) + r) *
    (C * vdm (fun p' => pt (p.succAbove p')))), fun S hS hpS => ?_, ?_⟩
  · exact vanishOn_mul_left _ (vanishOn_mul_left _ (hC p S hS hpS))
  · rw [dT]
    have h : (X (pt p) ^ m : XP k) = X (pt p) ^ N * X (pt p) ^ (m - N) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    rw [h]; ring

/-! ### Block generators -/

/-- The pair factors `x_b - x_a` (`a < b`, same block) that are not both in the point list. -/
def blockPairs {M : ℕ} (c : Fin k → Fin M) (pt : Fin (r + 1) → Fin k) : Finset (Fin k × Fin k) :=
  univ.filter fun q => q.1 < q.2 ∧ c q.1 = c q.2 ∧ ¬ (q.1 ∈ univ.image pt ∧ q.2 ∈ univ.image pt)

/-- The complementary block-Vandermonde factor. -/
def blockProd {M : ℕ} (c : Fin k → Fin M) (pt : Fin (r + 1) → Fin k) : XP k :=
  pprod (blockPairs c pt)

theorem dvd_vdm_succAbove (pt : Fin (r + 1) → Fin k) (p : Fin (r + 1))
    {x y : Fin (r + 1)} (hxy : x < y) (hxp : x ≠ p) (hyp : y ≠ p) :
    (X (pt y) - X (pt x) : XP k) ∣ vdm (fun p' => pt (p.succAbove p')) := by
  obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxp
  obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyp
  have hlt : x' < y' := (Fin.strictMono_succAbove p).lt_iff_lt.mp hxy
  rw [vdm]
  exact dvd_trans (dvd_prod_of_mem
    (fun q => (X (pt (p.succAbove q)) - X (pt (p.succAbove x')) : XP k)) (mem_Ioi.mpr hlt))
    (dvd_prod_of_mem (fun p'' => ∏ q ∈ Ioi p'',
      (X (pt (p.succAbove q)) - X (pt (p.succAbove p'')) : XP k)) (mem_univ x'))

/-- The cofactors of the block generators vanish on the `n`-fold diagonals avoiding the expanded
point (pigeonhole over the `n - 1` blocks). -/
theorem blockProd_cofactor_vanish {n : ℕ} (hn : 2 ≤ n) (c : Fin k → Fin (n - 1))
    {pt : Fin (r + 1) → Fin k} (hpt : StrictMono pt) (p : Fin (r + 1)) (S : Finset (Fin k))
    (hS : #S = n) (hpS : pt p ∉ S) :
    VanishOn S (blockProd c pt * vdm (fun p' => pt (p.succAbove p'))) := by
  have hlt : (univ : Finset (Fin (n - 1))).card < S.card := by
    rw [card_univ, Fintype.card_fin, hS]; omega
  obtain ⟨a, ha, b, hb, hab, hcab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => mem_univ (c x))
  -- order the pair
  wlog hlt' : a < b generalizing a b
  · exact this b hb a ha hab.symm hcab.symm (lt_of_le_of_ne (not_lt.mp hlt') hab.symm)
  by_cases hboth : a ∈ univ.image pt ∧ b ∈ univ.image pt
  · obtain ⟨x, -, hx⟩ := mem_image.mp hboth.1
    obtain ⟨y, -, hy⟩ := mem_image.mp hboth.2
    have hxy : x < y := hpt.lt_iff_lt.mp (hx ▸ hy ▸ hlt')
    have hxp : x ≠ p := fun h => hpS (h ▸ hx ▸ ha)
    have hyp : y ≠ p := fun h => hpS (h ▸ hy ▸ hb)
    have hd := dvd_vdm_succAbove pt p hxy hxp hyp
    rw [hx, hy] at hd
    exact vanishOn_of_dvd ha hb (dvd_mul_of_dvd_right hd _)
  · have hmem : (a, b) ∈ blockPairs c pt := by
      simp only [blockPairs, mem_filter, mem_univ, true_and]
      exact ⟨hlt', hcab, hboth⟩
    refine vanishOn_of_dvd ha hb (dvd_mul_of_dvd_left ?_ _)
    have hd : (X (a, b).2 - X (a, b).1 : XP k) ∣ ∏ q ∈ blockPairs c pt, (X q.2 - X q.1 : XP k) :=
      Finset.dvd_prod_of_mem (fun q : Fin k × Fin k => (X q.2 - X q.1 : XP k)) hmem
    exact hd

/-- **The block generators lie in `W_n`.** -/
theorem blockProd_mul_dD_mem_Wn {n N m : ℕ} (hn : 2 ≤ n) (hm : N ≤ m) (c : Fin k → Fin (n - 1))
    {pt : Fin (r + 1) → Fin k} (hpt : StrictMono pt) :
    blockProd c pt * dD pt m ∈ Wn k N n :=
  mul_dD_mem_Wn hm pt _ fun p S hS hpS => blockProd_cofactor_vanish hn c hpt p S hS hpS

/-- The block generators: a labelling `c` by `n - 1` blocks, a strictly increasing point list
inside one block, and a power `m ≥ N`. -/
def genSet (n k N : ℕ) : Set (XP k) :=
  {g | ∃ (c : Fin k → Fin (n - 1)) (r : ℕ) (pt : Fin (r + 1) → Fin k) (m : ℕ),
    StrictMono pt ∧ (∀ p, c (pt p) = c (pt 0)) ∧ N ≤ m ∧ g = blockProd c pt * dD pt m}

/-- **The generation input**: every polynomial in `L` vanishing on the `n`-fold diagonals lies in
the ideal generated by the block generators. -/
def GenInclusion (n : ℕ) : Prop :=
  ∀ (k N : ℕ) (f : XP k), f ∈ Lid k N → (∀ S : Finset (Fin k), #S = n → VanishOn S f) →
    f ∈ Ideal.span (genSet n k N)

theorem span_genSet_le_Wn {n N : ℕ} (hn : 2 ≤ n) {f : XP k} (hf : f ∈ Ideal.span (genSet n k N)) :
    f ∈ Wn k N n := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, r, pt, m, hpt, -, hm, rfl⟩ := hx
    exact blockProd_mul_dD_mem_Wn hn hm c hpt
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul]; exact mul_mem_Wn a hx

/-- **The generation input implies the arrangement inclusion.** -/
theorem arrangementInclusion_of_genInclusion {n : ℕ} (hn : 2 ≤ n) (h : GenInclusion n) :
    ArrangementInclusion n :=
  fun k N f _ hL hV => span_genSet_le_Wn hn (h k N f hL hV)

/-- … hence the narrowed input of the endpoint. -/
theorem symArrangementInclusion_of_genInclusion {n : ℕ} (hn : 2 ≤ n) (h : GenInclusion n) :
    ArrangementSym.SymArrangementInclusion n :=
  ArrangementSym.symArrangementInclusion_of_arrangementInclusion
    (arrangementInclusion_of_genInclusion hn h)

theorem Wn_le_Lid {n N : ℕ} {w : XP k} (hw : w ∈ Wn k N n) : w ∈ Lid k N := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, Y, -, rfl⟩ := hx
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_of_tower_mem _ c hx

end

end VOA.TwoSeries.ArrangementGen
