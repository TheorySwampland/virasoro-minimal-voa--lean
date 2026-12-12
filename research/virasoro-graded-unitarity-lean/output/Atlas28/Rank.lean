/-
Adapted to the actual simple quotient at a variable level from the following
LeanVOA files at faedf8eb9e3fe275d3ac09e645aac694e496e965.
TwoSeriesInvariantsSocle.lean supplies the labels, TwoSeriesKoszulGr.lean
the quotient action, TwoSeriesSocleDualCore.lean the singular subspace,
TwoSeriesSocleDual.lean the finite-dimensional argument and rank interface.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in VOA/LICENSE.
The transversality clause is never used here. Only the rank inequality
at positive filtration index enters the proof.
-/
import Atlas28.AffineStep
import Atlas28.Symbol

/-!
# From the upstream singular rank to actual graded unitarity

Each associated graded piece is a quotient over all conformal weights.
We use the image of a fixed weight in this quotient. Its finite dimension
comes from the original VOA weight space. Independence of the grading
identifies the intersection with the full preceding filtration step.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section

namespace Atlas28.Socle

def SocleWord (n r j : ℕ) : Type := {x : Fin j → Fin n // ∑ a, ((x a : ℕ) + 1) = r}

abbrev Index (n r : ℕ) : Type := Σ j : Fin (r + 1), SocleWord n r j

def singular {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Fin 3 × ℕ → Module.End ℂ M) (Mdeg : ℤ → Submodule ℂ M)
    (d : ℤ) (c : ℂ) : Submodule ℂ M where
  carrier := {s | s ∈ Mdeg d ∧ (∀ a j, ρ (a, j + 1) s = 0) ∧ ρ (1, 0) s = 0 ∧
    ρ (2, 0) s = c • s}
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, fun a j => by rw [map_add, hx.2.1, hy.2.1, add_zero],
    by rw [map_add, hx.2.2.1, hy.2.2.1, add_zero], by rw [map_add, hx.2.2.2, hy.2.2.2, smul_add]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => map_zero _, map_zero _, by rw [map_zero, smul_zero]⟩
  smul_mem' t x hx := ⟨Submodule.smul_mem _ t hx.1, fun a j => by rw [map_smul, hx.2.1, smul_zero],
    by rw [map_smul, hx.2.2.1, smul_zero], by rw [map_smul, hx.2.2.2, smul_comm]⟩

end Atlas28.Socle

namespace Atlas28.SimpleAffine
open VOA
open Atlas28.Socle

variable (k : ℂ) (hk : k + 2 ≠ 0)

def allWeights (r : ℕ) : Submodule ℂ (Space k hk) := ⨆ n : ℤ, (flag k hk).piece r n

theorem piece_le (r : ℕ) (n : ℤ) : (flag k hk).piece r n ≤ allWeights k hk r :=
  le_iSup (fun d => (flag k hk).piece r d) n

theorem strict_piece {p : ℕ} {h : ℤ} (x : Space k hk)
    (hx : x ∈ (flag k hk).piece (p+1) h) (hy : x ∈ allWeights k hk p) :
    x ∈ (flag k hk).piece p h :=
  CorrectedSource.mem_of_mem_iSup_indep (W k hk).isInternal.submodule_iSupIndep
    (fun d => (flag k hk).le_grading p d) ((flag k hk).le_grading (p+1) h hx) hy

abbrev Piece (p : ℕ) := Gr (allWeights k hk (p+1)) (allWeights k hk p)

def atWeight (p : ℕ) (d : ℤ) : Submodule ℂ (Piece k hk p) :=
  grade (allWeights k hk (p+1)) (allWeights k hk p) ((flag k hk).piece (p+1) d)

theorem atWeight_finite (p : ℕ) (d : ℤ) : FiniteDimensional ℂ (atWeight k hk p d) := by
  let U := allWeights k hk (p+1)
  haveI := Connection.finite (flag k hk) (p+1) d
  haveI : FiniteDimensional ℂ (((flag k hk).piece (p+1) d).comap U.subtype) :=
    LinearEquiv.finiteDimensional
      (Submodule.comapSubtypeEquivOfLe (piece_le k hk (p+1) d)).symm
  unfold atWeight grade
  infer_instance

def Preserves (N : Fin 3 → ℤ → Module.End ℂ (Space k hk)) : Prop :=
  ∀ a (n p : ℕ), ∀ x ∈ allWeights k hk p, N a n x ∈ allWeights k hk p

theorem current_preserves : Preserves k hk (current k hk) := by
  intro a n p x hx
  refine Submodule.iSup_induction (fun d => (flag k hk).piece p d)
    (motive := fun y => current k hk a n y ∈ allWeights k hk p) hx ?_ ?_ ?_
  · intro d y hy
    have h := shift k hk a n p d y hy
    rw [ite_eq_left (Int.natCast_nonneg n), add_zero] at h
    exact piece_le k hk p _ h
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

variable (N : Fin 3 → ℤ → Module.End ℂ (Space k hk)) (st : Preserves k hk N)

def action (p : ℕ) (i : Fin 3 × ℕ) : Module.End ℂ (Piece k hk p) :=
  let U := allWeights k hk (p+1)
  let K := (allWeights k hk p).comap U.subtype
  K.mapQ K ((N i.1 i.2).restrict (st i.1 i.2 (p+1))) (fun _ hx => st i.1 i.2 p _ hx)

theorem action_mk (p : ℕ) (i : Fin 3 × ℕ) (x : allWeights k hk (p+1)) :
    action k hk N st p i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨N i.1 i.2 x, st i.1 i.2 (p+1) x x.2⟩ := rfl

/-- The rank clause from TwoSeriesSocleSpectrum at r=p+1. -/
def RankBound (m : ℕ) : Prop :=
  ∀ (p : ℕ) (d : ℤ) (c : ℂ),
    Module.finrank ℂ (singular (action k hk N st p) (atWeight k hk p) d c) ≤
      Nat.card {i : Index m (p+1) //
        (socleDegree i.2.val : ℤ) = d ∧ c = -(2 * (i.1.val : ℂ))}

theorem gap_of_rank (m : ℕ) (hm : 1 ≤ m) (rank : RankBound k hk N st m)
    (p h : ℕ) (hh : 0 < h) (x : Space k hk)
    (hx : x ∈ (flag k hk).piece (p+1) h) (hn : x ∉ (flag k hk).piece p h)
    (c : ℂ) (hf : N 1 0 x = 0) (hc : N 2 0 x = c • x)
    (hkill : ∀ a (n : ℕ), 0 < n → N a n x ∈ (flag k hk).piece p ((h : ℤ)-n)) :
    ∃ j : ℕ, c = -(2 * (j : ℂ)) ∧
      2 * (h : ℝ) < (2 * (m : ℝ) + 1) * (j * ((j : ℝ) + 1)) :=
  gap_on_class (p := p) hh hm (flag k hk).piece N
    (allWeights k hk (p+1)) (allWeights k hk p) (piece_le k hk _ _) (piece_le k hk _)
    (strict_piece k hk) (action k hk N st p) (fun a n => st a n (p+1))
    (action_mk k hk N st p) (atWeight_finite k hk p h)
    (fun i : Index m (p+1) => i.1.val) (fun i => i.2.val)
    (singular (action k hk N st p) (atWeight k hk p) h) (fun _ _ => Iff.rfl)
    (rank p h) x hx hn c hf hc hkill

/-- The current action is allowed to be written in the upstream super-VOA
notation. Intertwining on all quotient representatives determines it. -/
theorem of_rank (he : current k hk = N)
    (R : RealStructure (W k hk))
    (hR : ∀ a n x, R.rho (N a n x) = -N (Lowest.adjointColour a) n (R.rho x))
    (m : ℕ) (hm : 1 ≤ m) (level : k + 2 = 2 / ((2*m+1 : ℕ) : ℂ))
    (rank : RankBound k hk N st m) :
    GradedUnitary (form k hk) R (flag k hk) := by
  subst N
  exact of_gap k hk R hR m level (gap_of_rank k hk _ st m hm rank)

end Atlas28.SimpleAffine

#print Atlas28.SimpleAffine.RankBound
#check @Atlas28.SimpleAffine.of_rank
#print axioms Atlas28.SimpleAffine.current_preserves
#print axioms Atlas28.SimpleAffine.strict_piece
#print axioms Atlas28.SimpleAffine.atWeight_finite
#print axioms Atlas28.SimpleAffine.action_mk
#print axioms Atlas28.SimpleAffine.gap_of_rank
#print axioms Atlas28.SimpleAffine.of_rank
