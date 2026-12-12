import Atlas28.Virasoro
import VOA.Examples.TwoSeriesCharacterEndpoint
import VOA.Examples.TwoSeriesCharacterAGCombinatorics

/-!
# A uniform length bound in the actual simple quotient

A Gordon word of length p has energy at least
2p(s+1) - n s(s+1) for every natural s. At s = p / n the
bound also gives p(p+n) ≤ n h. We use spanning only, with
no independence or character formula for these words.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section

namespace Atlas28.Gordon

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VirModule VOA.VirGoodFil VOA.VirSimple VOA.TwoSeries VOA.TwoSeriesCharacter

/-- Necessary inequalities for a new length-p class at weight h. -/
def Fits (n h p : ℕ) : Prop := ∀ s : ℕ, 2*p*(s+1) ≤ h + n*s*(s+1)

theorem Fits.lower {n h p r : ℕ} (hp : Fits n h p) (hr : r ≤ p) : Fits n h r :=
  fun s => le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)) (hp s)

theorem entry {w : List ℕ} {n : ℕ} (hg : GordonGood n w)
    (s i : ℕ) (hi : i + n*s < w.length) : 2*s ≤ w.getD i 0 := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ] at hi
    have hx := hg i (by omega)
    have := ih (i+n) (by omega)
    omega

theorem energy {n : ℕ} (w : List ℕ) (hg : GordonGood n w) :
    Fits n (energyVir w) w.length := by
  intro s
  induction s generalizing w with
  | zero =>
    have h := twice_length_le_weight w
    rw [Virasoro.energy]
    simpa using h
  | succ s ih =>
    induction w with
    | nil => simp
    | cons x w inner =>
      by_cases ht : n * (s + 1) < (x :: w).length
      · have hx := entry hg (s+1) 0 (by simpa using ht)
        rw [List.getD_cons_zero] at hx
        have hw := inner (gordonGood_tail hg)
        rw [List.length_cons, energyVir_cons]
        nlinarith only [hx, hw]
      · have hw := ih (x::w) hg
        have hle := le_of_not_gt ht
        nlinarith only [hw, hle]

theorem Fits.quadratic {n h p : ℕ} (hp : Fits n h p) (hn : 1 ≤ n) :
    p * (p+n) ≤ n*h := by
  let s := p / n
  have hl : n*s ≤ p := Nat.mul_div_le p n
  have hu : p ≤ n*(s+1) := by
    have hm := Nat.mod_lt p hn
    have he := Nat.mod_add_div p n
    rw [Nat.mul_succ]
    dsimp only [s]
    omega
  have h₁ : (n : ℤ)*s ≤ p := by exact_mod_cast hl
  have h₂ : (p : ℤ) ≤ n*((s : ℤ)+1) := by exact_mod_cast hu
  have h₃ : (n : ℤ)*(2*(p : ℤ)*(s+1)) ≤ n*(h + (n : ℤ)*s*(s+1)) := by
    exact_mod_cast Nat.mul_le_mul_left n (hp s)
  have hw := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have he : (p : ℤ)*(p+n) ≤ (n : ℤ)*h := by nlinarith only [hw, h₃]
  exact_mod_cast he

theorem exhausted {c : ℂ} {n h p : ℕ} (hj : HasJetRelations c n)
    (hp : ¬ Fits n h (p+1)) :
    wordSpan (Virasoro.words c) h p = (virasoroSimple c).grading h := by
  rw [Virasoro.span_eq, ← goodFil_top' c h, goodFil_eq_gordonSpan c n hj,
      goodFil_eq_gordonSpan c n hj]
  apply congrArg (fun U : Submodule ℂ (VirUniv c) => U.map (maxIdealVir c).mkQ)
  unfold gordonSpan
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨w,hs,hg,he,_,hy⟩
    exact ⟨w, hs, hg, he, (length_le_energyVir w).trans_eq he, hy⟩
  · rintro ⟨w,hs,hg,he,_,hy⟩
    refine ⟨w,hs,hg,he,?_,hy⟩
    by_contra! hl
    exact hp ((he ▸ energy w hg : Fits n h w.length).lower hl)

theorem full_test (n h p : ℕ) (hp : ¬ Fits n h (p+1)) (a : State) :
    (∀ b : State, InStep h p b → pairing (planeEntry (2*n+3) h) a b = 0) ↔
      NullAt (2*n+3) h a := by
  let L := twoSeriesLevels n
  have hc : (centralCharge (2*n+3) : ℂ) = L.c := by
    rw [show 2*n+3 = 2*(n+1)+1 by omega]
    exact (Boundary.charge (n+1)).trans (twoSeriesLevels_c n).symm
  let R := virasoroSimpleRealStructure L.lam_spec
    (VirGradedUnitarity.boundaryBackgroundCharge_fixed L.m)
  have A := Virasoro.model hc R
  have d := A.data
  rw [d.toVacuumData.plane_test_iff d.translate,
    ← d.toVacuumData.plane_iff_null d.translate h h (by omega) a,
    d.toVacuumData.plane_test_iff d.translate]
  have he : wordSpan (Virasoro.words L.c) h p = wordSpan (Virasoro.words L.c) h h :=
    (exhausted (twoSeries_hasJetRelations_all n) hp).trans
      (Boundary.whole_grade _ _ A.span h).symm
  exact he ▸ Iff.rfl

theorem stable (n h p : ℕ) (hp : ¬ Fits n h p) :
    let B := pairing (planeEntry (2*n+3) h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) →
      NullAt (2*n+3) h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt (2*n+3) h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ)^p * (B a a).re) := by
  refine ⟨fun a _ => (full_test n h p (fun h' => hp (h'.lower (by omega))) a).mp, ?_⟩
  intro a _ hn ho
  cases p with
  | zero => exact (hp fun s => by simp).elim
  | succ p =>
    exact (hn ((full_test n h p hp a).mp (fun b hb =>
      ho b (fun u hu => ⟨(hb u hu).1, Nat.lt_succ_of_le (hb u hu).2⟩)))).elim

theorem quadratic (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ)
    (hp : ((q-3)/2)*h < p*(p + (q-3)/2)) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ)^p * (B a a).re) := by
  obtain ⟨t, rfl⟩ := Boundary.odd_parameter q hq hodd
  rw [show (2*(t+1+1)+1-3)/2 = t+1 by omega] at hp
  rw [show 2*(t+1+1)+1 = 2*(t+1)+3 by omega]
  exact stable (t+1) h p (fun hf => hp.not_ge (hf.quadratic (Nat.succ_pos _)))

end Atlas28.Gordon

#print Atlas28.Gordon.Fits
#check @Atlas28.Gordon.energy
#check @Atlas28.Gordon.full_test
#check @Atlas28.Gordon.quadratic
#print axioms VOA.VirModule.bsaSource_mem_maxIdeal
#print axioms VOA.TwoSeries.twoSeries_hasJetRelations_all
#print axioms VOA.TwoSeriesCharacter.goodFil_eq_gordonSpan
#print axioms Atlas28.Gordon.energy
#print axioms Atlas28.Gordon.Fits.quadratic
#print axioms Atlas28.Gordon.exhausted
#print axioms Atlas28.Gordon.full_test
#print axioms Atlas28.Gordon.stable
#print axioms Atlas28.Gordon.quadratic
