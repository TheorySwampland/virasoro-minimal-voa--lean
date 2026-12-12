import Atlas28.Affine
import Atlas28.Horizontal
import Atlas28.Joint
import Atlas28.Spectrum
import Atlas28.Sugawara
import Atlas28.Transfer
import VOA.Examples.AffineSl2BelowCriticalNoWall
import VOA.Examples.TwoSeriesHodgeBG

/-!
# The compact simple boundary module

Here the height, energy, horizontal-image and joint-kernel inputs are joined
to the current induction. The comparison back to GradedUnitary takes place in
the weight-space subtypes, with the bilinear form cutting out the layers.
-/

noncomputable section
namespace Atlas28

open VOA VOA.TwoSeries VOA.VertexOperatorAlgebra VOA.ConcreteHodge
open VOA.Sl2CosetConcrete

namespace Actual

variable (L : CosetLevels)

abbrev radial : ASpace L → ASpace L → ℂ :=
  sesqForm (affineForm L) (affineRealStructure L)

def center (a b : Fin 3) (n : ℤ) : ℂ :=
  (n : ℂ) * L.kAct * AffineVOA.kappa a b

theorem hermitian : HermitianData (radial L) where
  symm x y := by
    have H := affineCompactLayerData L
    change (starRingEnd ℂ) ((affineForm L).form ((affineRealStructure L).rho x) y) =
      (affineForm L).form ((affineRealStructure L).rho y) x
    rw [← H.conj, H.sq, H.symm x]
  add_right := sesqForm_add_right _ _
  smul_right := sesqForm_smul_right _ _

theorem law : Square.CurrentLaw (aMode L) Lowest.fabc (center L) := by
  intro a b m n x
  have he := LinearMap.congr_fun ((aAction L).current_comm a b m n) x
  have hf : AffineVOA.fabc = Lowest.fabc := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  by_cases hz : m+n = 0 <;>
    simpa only [aMode, center, hf, hz, if_true, if_false, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply] using he

theorem adj (a : Fin 3) (n : ℤ) (x y : ASpace L) :
    radial L (aMode L a n x) y = radial L x (aMode L (Lowest.adjointColour a) (-n) y) := by
  simp only [radial, sesqForm_apply, aMode_rho, map_neg, LinearMap.neg_apply, aMode_adj, neg_neg] <;> rfl

theorem vacuum_eq (p : ℕ) : (affineFlag L).piece p 0 = (affineFlag L).piece 0 0 := by
  refine le_antisymm ?_ ((affineFlag L).mono 0 (Nat.zero_le p))
  have h := (affineFlag L).le_grading p 0
  rwa [(affineFlag L).vacuum_zero, ← (AVOA L).vacuum_grade]

theorem vacuum_pos (x : ASpace L) (hx : x ∈ (affineFlag L).piece 0 0) (hne : x ≠ 0) :
    0 < (radial L x x).re := by
  let v : (AVOA L).grading 0 := ⟨x, (affineFlag L).le_grading 0 0 hx⟩
  let B := LiRadical.gradedForm (affineForm L) 0
  have hv : v ∈ (affineFlag L).layer 0 B 0 := by
    rw [GradedFlag.layer_zero]
    exact hx
  obtain ⟨r, hr, he⟩ := isPosOn_layer_zero_vacuum (affineForm L) (affineRealStructure L)
    (affineFlag L) B (affineForm_normalized L) v hv (fun h => hne (congrArg Subtype.val h))
  change (-1 : ℂ)^0 * radial L x x = (r : ℂ) at he
  rw [pow_zero, one_mul] at he
  rwa [he, Complex.ofReal_re]

theorem orth (i j : ℕ) (n l : ℤ) (hn : n ≠ l)
    (x : ASpace L) (hx : x ∈ (affineFlag L).piece i n)
    (y : ASpace L) (hy : y ∈ (affineFlag L).piece j l) : radial L x y = 0 :=
  (affineForm L).orthogonal_of_ne hn
    ((affineFlag L).le_grading i n ((affineCompactLayerData L).flag i n x hx))
    ((affineFlag L).le_grading j l hy)

theorem preserve (a : Fin 3) (n : ℤ) (hn : 0 ≤ n) (p : ℕ) (w : ℤ)
    (x : ASpace L) (hx : x ∈ (affineFlag L).piece p w) :
    aMode L a n x ∈ (affineFlag L).piece p (w - n) := by
  simpa only [eN, ite_eq_left hn, add_zero] using aMode_flag L a n p w x hx

theorem raise (a : Fin 3) (n : ℕ) (hn : 0 < n) (p : ℕ) (w : ℤ)
    (x : ASpace L) (hx : x ∈ (affineFlag L).piece p w) :
    aMode L a (-(n : ℤ)) x ∈ (affineFlag L).piece (p+1) (w + n) := by
  have he : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
  simpa only [eN, ite_eq_right he, sub_neg_eq_add] using aMode_flag L a (-(n : ℤ)) p w x hx

theorem data (t : ℕ) :
    CurrentData (t+1) (affineFlag (twoSeriesLevels (t+1))).piece
      (radial (twoSeriesLevels (t+1))) (aMode (twoSeriesLevels (t+1)))
      (center (twoSeriesLevels (t+1))) where
  herm := hermitian _
  finite := piece_finiteDimensional' _
  mono _ _ n := (affineFlag _).mono n
  orth := orth _
  neg p n hn := by
    have h := (affineFlag (twoSeriesLevels (t+1))).le_grading p n
    rw [(AVOA _).positivity n hn] at h
    exact le_bot_iff.mp h
  zero_step := (affineFlag _).bot
  vacuum_eq := vacuum_eq _
  vacuum_pos := vacuum_pos _
  law := law _
  central := by intro a b; simp [center]
  adj := adj _
  preserve := preserve _
  raise := raise _
  joint := actual_joint _
  sugawara := actual_sugawara (t+1)
  socle := gap_on_representative t
  horizontal_image := horizontal_image _

/-- The bilinear restriction separates by testing against rho of each word. -/
theorem nondegenerate (n : ℤ) (hs : SeparatedAt (radial L) (affineFlag L).piece n) :
    LayerNondegenerate (affineFlag L) n (LiRadical.gradedForm (affineForm L) n) := by
  intro p
  haveI := (AVOA L).finrank n
  apply BelowCriticalNoWall.nondegenerate_of_separatingRight
  intro x ho
  apply Subtype.ext
  apply Subtype.ext
  refine hs p _ x.property ?_
  intro y hy
  have hy' := (affineCompactLayerData L).flag p n y hy
  exact ho ⟨⟨_, (affineFlag L).le_grading p n hy'⟩, hy'⟩

/-- The signed Hermitian layer in the ambient space agrees with the
bilinear orthogonality tests used to define LeanVOA's layer. -/
theorem positive (n : ℤ) (hs : SignedAt (hermitian L) (affineFlag L).piece n) :
    LayerPositive (affineFlag L) n (LiRadical.gradedForm (affineForm L) n)
      (gradedSesq (affineForm L) (affineRealStructure L) n) := by
  intro p x hx hn
  have hmem : x.val ∈ layer (hermitian L) (affineFlag L).piece p n := by
    refine ⟨hx.1, ?_⟩
    intro i hi y hy
    have hy' := (affineCompactLayerData L).flag i n y hy
    let w : (AVOA L).grading n := ⟨_, (affineFlag L).le_grading i n hy'⟩
    have hw : w ∈ (affineFlag L).pieceLT p n := by
      cases p with
      | zero => omega
      | succ p => exact (affineFlag L).mono n (Nat.le_of_lt_succ hi) hy'
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) w hw
  exact hs.real_value hmem (fun he => hn (Subtype.ext he))

end Actual

theorem affine_input (t : ℕ) : AffineInput t := by
  intro n
  have h := (Actual.data t).all_weights n
  exact ⟨Actual.nondegenerate _ n h.1, Actual.positive _ n h.2⟩

end Atlas28

#print axioms Atlas28.Actual.data
#print axioms Atlas28.affine_input
