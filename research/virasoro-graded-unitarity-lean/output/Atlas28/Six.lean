import Atlas28.SixScalar
import VOA.Examples.VirasoroGram56
import Mathlib.Tactic.FinCases

/-!
# The third layer at weights six and seven

Use the four universal weight-six states computed by LeanVOA and transport
their Gram entries to the simple quotient. The argument uses the images
only as a spanning family. In particular it includes charges -22/5 and
-68/7 without inverting the singular Gram matrix.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 900000
noncomputable section
namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VirModule VOA.VirSimple VOA.VirGram56 VOA.VirQuotForm
open VOA.VirGradedUnitarity

namespace Six
variable (c : ℂ)

abbrev e₀ : Virasoro.Space c := (maxIdealVir c).mkQ (L6vac c)
abbrev e₁ : Virasoro.Space c := (maxIdealVir c).mkQ (L4L2vac c)
abbrev e₂ : Virasoro.Space c := (maxIdealVir c).mkQ (L3L3vac c)
abbrev t : Virasoro.Space c := (maxIdealVir c).mkQ (L222vac c)

def row : Virasoro.Space c :=
  (-6 * (10*c+13)) • e₀ c + (-3 * (42*c+67)) • e₁ c +
    (93 : ℂ) • e₂ c + (70*c+29) • t c

theorem values :
    (Bsimp c).form (row c) (e₀ c) = 0 ∧
    (Bsimp c).form (row c) (e₁ c) = 0 ∧
    (Bsimp c).form (row c) (e₂ c) = 0 ∧
    (Bsimp c).form (row c) (t c) = factor c := by
  simp only [row, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, e₀, e₁, e₂, t, canB_quot_mkQ, factor,
    canB_L6_L6, canB_L6_L4L2, canB_L6_L3L3, canB_L6_L222,
    canB_L4L2_L6, canB_L4L2_L4L2, canB_L4L2_L3L3, canB_L4L2_L222,
    canB_L3L3_L6, canB_L3L3_L4L2, canB_L3L3_L3L3, canB_L3L3_L222,
    canB_L222_L6, canB_L222_L4L2, canB_L222_L3L3, canB_L222_L222]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem span (f : Virasoro.Space c →ₗ[ℂ] ℂ)
    (h₀ : f (e₀ c) = 0) (h₁ : f (e₁ c) = 0) (h₂ : f (e₂ c) = 0) (ht : f (t c) = 0) :
    ∀ v ∈ (virasoroSimple c).grading 6, f v = 0 := by
  let g := f.comp ((maxIdealVir c).mkQ.comp ((virasoroVOA c).grading 6).subtype)
  have hg : g = 0 := by
    apply (basis6 c).ext
    intro i
    rw [basis6_apply]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact ht
  intro v hv
  rw [virasoroSimple_grading] at hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
  exact LinearMap.congr_fun hg ⟨u, hu⟩

private theorem mem₀ : e₀ c ∈ wordSpan (Boundary.X (virasoroSimple c)) 6 2 := by
  refine Submodule.subset_span ⟨[4], by decide, by decide, ?_⟩
  exact (Virasoro.words_eq c [4]).trans (congrArg _ (negWordVir_L6vac c))

private theorem mem₁ : e₁ c ∈ wordSpan (Boundary.X (virasoroSimple c)) 6 2 := by
  refine Submodule.subset_span ⟨[2,0], by decide, by decide, ?_⟩
  exact (Virasoro.words_eq c [2,0]).trans (congrArg _ (negWordVir_L4L2vac c))

private theorem mem₂ : e₂ c ∈ wordSpan (Boundary.X (virasoroSimple c)) 6 2 := by
  refine Submodule.subset_span ⟨[1,1], by decide, by decide, ?_⟩
  exact (Virasoro.words_eq c [1,1]).trans (congrArg _ (negWordVir_L3L3vac c))

theorem radial (n : ℕ) (hn : 2 ≤ n) :
    RadialAt (Bsimp (boundaryCharge n)) (boundaryVirasoroRealStructure n) 6 3 := by
  let c := boundaryCharge n
  let R := boundaryVirasoroRealStructure n
  have A := Virasoro.model (Virasoro.central_eq n) R
  intro x hx hne ho
  refine A.real_sign (Bsimp_isSymmetric c) 6 3 ?_ x hx hne ho (A.even_top 2 hx ho)
  intro y hy hyn hyo _ hyfix
  have h₀ := hyo 2 (by decide) _ (mem₀ c)
  have h₁ := hyo 2 (by decide) _ (mem₁ c)
  have h₂ := hyo 2 (by decide) _ (mem₂ c)
  have yg : y ∈ (virasoroSimple c).grading 6 := by
    rw [A.span] at hy
    exact (VOA.VirGoodFil.virGradedFlag c).le_grading 3 6 hy
  obtain ⟨d, l, hd, hl, hdc, hlc⟩ := scalar n hn
  obtain ⟨hz₀, hz₁, hz₂, hzt⟩ := values c
  suffices hneg : ((Bsimp c).form y y).re < 0 by
    norm_num
    exact hneg
  refine sign_of_row (Bsimp c).form ((virasoroSimple c).grading 6)
    (e₀ c) (e₁ c) (e₂ c) (t c) (row c) y d l hd hl (span c)
    (A.separates 6 y yg) yg hyn h₀ h₁ h₂ hz₀ hz₁ hz₂ (hzt.trans hlc) ?_ ?_
  · rw [Bsimp_isSymmetric, row, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, h₀, h₁, h₂, smul_zero, smul_zero, smul_zero,
      zero_add, zero_add, zero_add, smul_eq_mul, ← hdc]
  · have ht : t c ∈ (virasoroSimple c).grading 6 := by
      rw [virasoroSimple_grading]
      exact Submodule.mem_map.mpr ⟨_, L222vac_mem c, rfl⟩
    have hfix : R.rho (t c) = t c := by
      have h : Boundary.X (virasoroSimple c) [0,0,0] = t c :=
        (Virasoro.words_eq c [0,0,0]).trans (congrArg _ (negWordVir_L222vac c))
      rw [← h]
      exact A.data.fix_word _
    have hh : star ((Bsimp c).form y (R.rho (t c))) = (Bsimp c).form (t c) (R.rho y) :=
      A.swapped_star 6 ⟨y, yg⟩ ⟨t c, ht⟩
    rw [hfix, hyfix, Bsimp_isSymmetric c (t c) y] at hh
    exact hh

end Six

namespace Virasoro

theorem through_weight_seven (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) (hh : h ≤ 7) :
    let G := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → G a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → G a b = 0) →
        0 < (-1 : ℝ)^p * (G a a).re) := by
  by_cases hp : p = 3
  · subst p
    obtain ⟨n, rfl⟩ := hodd
    exact (model (central_eq n) (boundaryVirasoroRealStructure n)).through_odd_of_even 2 h hh
      (Six.radial n (by omega))
  · exact two_or_stabilized q hq hodd h p (by omega)

end Virasoro
end Atlas28

#check @Atlas28.Six.radial
#check @Atlas28.Virasoro.through_weight_seven
#print axioms VOA.VirGram56.basis6
#print axioms VOA.VirGram56.canGram6_eq
#print axioms Atlas28.Six.values
#print axioms Atlas28.Six.span
#print axioms Atlas28.Six.radial
#print axioms Atlas28.Virasoro.through_weight_seven
