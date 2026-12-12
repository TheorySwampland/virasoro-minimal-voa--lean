import Atlas28.OddTop
import Atlas28.RealLayer
import Atlas28.ThroughTwo

/-!
# A real quasi-primary test for precisely the remaining range

All representations, modes, forms, conjugations and length steps here
are the actual ones. The equivalence is a reduction. It does not supply
the real sign at unbounded lengths.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas28
open ResearchAtlas.Atlas0028VirasoroGradedUnitarity
open VOA VOA.VertexOperatorAlgebra

namespace Model
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {q : ℕ}
    {B : InvariantForm W} {R : RealStructure W} {F : GradedFlag W}
    (A : Model q B R F)

include A

theorem repeated_step {h i : ℕ} (hi : h < 2*i)
    {x : V} (hx : x ∈ wordSpan (Boundary.X W) h i)
    (ho : ∀ j, j < i → ∀ y ∈ wordSpan (Boundary.X W) h j, B.form x y = 0) : x = 0 := by
  rw [A.span] at hx
  refine A.separates h x (F.le_grading _ _ hx) ?_
  rw [← Boundary.whole_grade W F A.span]
  apply zero_on_wordSpan
  intro w hw _
  have he := twice_length_le_weight w
  exact ho w.length (by omega) _ (Submodule.subset_span ⟨w, hw, le_rfl, rfl⟩)

end Model

namespace Virasoro
open VOA.VirGradedUnitarity VOA.VirSimple VOA.VirQuotForm

/-- The fixed real subspace in the true simple quotient. -/
def Remaining (n : ℕ) : Prop :=
  let W := virasoroSimple (boundaryCharge n)
  let B := (Bsimp (boundaryCharge n)).form
  let R := boundaryVirasoroRealStructure n
  ∀ h p : ℕ, 3 ≤ p → 2*p ≤ h → h ≠ 2*p+1 →
    ∀ x ∈ wordSpan (Boundary.X W) h p, x ≠ 0 →
      (∀ j, j < p → ∀ y ∈ wordSpan (Boundary.X W) h j, B x y = 0) →
      W.L 1 x = 0 → R.rho x = x → 0 < (-1 : ℝ)^p * (B x x).re

theorem remaining_iff (n : ℕ) (hn : 2 ≤ n) :
    Remaining n ↔
    ∀ h p : ℕ, let G := pairing (planeEntry (2*n+1) h)
      (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → G a b = 0) →
        NullAt (2*n+1) h a) ∧
      (∀ a : State, InStep h p a → ¬ NullAt (2*n+1) h a →
        (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → G a b = 0) →
        0 < (-1 : ℝ)^p * (G a a).re) := by
  let R := boundaryVirasoroRealStructure n
  have A := model (central_eq n) R
  constructor
  · intro hr h p
    refine (A.primary_iff p).mp ?_ h p le_rfl
    intro t i _ x hx hnz ho he
    by_cases hi : i ≤ 2
    · have hsmall := (A.primary_iff 2).mpr
        (fun u j hj => through_two (2*n+1) (by omega) ⟨n, rfl⟩ u j hj)
      exact hsmall t i hi x hx hnz ho he
    rcases lt_or_ge t (2*i) with hlt|hle
    · exact (hnz (A.repeated_step hlt hx ho)).elim
    by_cases hodd : t = 2*i+1
    · subst t
      cases i with
      | zero => omega
      | succ i =>
        exact (hnz (A.odd_top i hx (ho i (Nat.lt_succ_self i)) he)).elim
    exact A.real_sign (Bsimp_isSymmetric _) t i (hr t i (by omega) hle hodd) x hx hnz ho he
  · intro hall h p _ _ _ x hx hnz ho he hfix
    have hp := (A.primary_iff p).mpr (fun u j _ => hall u j)
    have hv := hp h p le_rfl x hx hnz ho he
    change R.rho x = x at hfix
    rwa [hfix] at hv

theorem remaining_iff_upstream (n : ℕ) (hn : 2 ≤ n)
    (R : RealStructure (virasoroSimple (boundaryCharge n))) :
    Remaining n ↔ VirGradedUnitary (boundaryCharge n) R :=
  (remaining_iff n hn).trans (unitarity_iff (central_eq n) R).symm

end Virasoro
end Atlas28

#print Atlas28.Virasoro.Remaining
#check @Atlas28.Virasoro.remaining_iff
#check @Atlas28.Virasoro.remaining_iff_upstream
#print axioms Atlas28.Model.repeated_step
#print axioms Atlas28.Virasoro.remaining_iff
#print axioms Atlas28.Virasoro.remaining_iff_upstream
