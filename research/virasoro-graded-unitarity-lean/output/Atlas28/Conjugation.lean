/-
The semilinear quotient construction adapts VOA/Examples/TwoSeriesAffine.lean
in LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in VOA/LICENSE.
This version works at every noncritical real level, reconstructs the
current sign on the quotient and proves uniqueness of the additive map.
-/
import Atlas28.ConjugationSource
import Atlas28.Rank

/-!
# Compact conjugation on the actual simple affine quotient

The preimage of the maximal ideal is proper. Maximality and involutivity
give stability, so the conjugation descends without a choice of section.
The current law identifies the result uniquely by cyclic generation.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.SimpleAffine

open VOA VOA.AffineVOA VOA.AffineVOA.Inst
open Atlas28.ConjugationSource

variable (k : ℂ) (hk : k + 2 ≠ 0) (hr : (starRingEnd ℂ) k = k)

def liftConj : WakModule k →ₛₗ[starRingEnd ℂ] WakModule k where
  toAddHom := compactRho hr
  map_smul' := compactRho_smul hr

theorem lift_sq (x : WakModule k) : liftConj k hr (liftConj k hr x) = x :=
  compactRho_compactRho hr x

theorem ideal_stable :
    ideal k hk ≤ (ideal k hk).comap (liftConj k hr) := by
  have hi : (U k hk).IsIdeal ((ideal k hk).comap (liftConj k hr)) := by
    intro u v n hv
    change (compactRealStructure hr hk).rho ((U k hk).smul u n v) ∈ ideal k hk
    rw [(compactRealStructure hr hk).map_smul]
    exact QuotVOA.maxGradedIdeal_isIdeal _ _ _ n hv
  have hp : (U k hk).vacuum ∉ (ideal k hk).comap (liftConj k hr) := by
    intro hv
    change (compactRealStructure hr hk).rho (U k hk).vacuum ∈ ideal k hk at hv
    rw [(compactRealStructure hr hk).map_vacuum] at hv
    exact QuotVOA.vacuum_not_mem_maxGradedIdeal _ (closed_vacuum_ne_zero k hk) hv
  have hl := QuotVOA.le_maxGradedIdeal' hi hp
  intro x hx
  apply hl
  change liftConj k hr (liftConj k hr x) ∈ ideal k hk
  rwa [lift_sq]

def onQuotient : Space k hk →ₛₗ[starRingEnd ℂ] Space k hk :=
  (ideal k hk).mapQ (ideal k hk) (liftConj k hr) (ideal_stable k hk hr)

theorem onQuotient_mk (x : WakModule k) :
    onQuotient k hk hr (π k hk x) = π k hk (liftConj k hr x) := rfl

theorem product_mk (u : WakModule k) (n : ℤ) (v : WakModule k) :
    (W k hk).smul (π k hk u) n (π k hk v) = π k hk ((U k hk).smul u n v) :=
  QuotVOA.quotientVOA_mkQ_smul (QuotVOA.maxGradedIdeal_isIdeal (U k hk))
    (QuotVOA.maxGradedIdeal_isGradedIdeal (U k hk)) u n v

def compact : RealStructure (W k hk) where
  rho := (onQuotient k hk hr).toAddMonoidHom
  antilinear := (onQuotient k hk hr).map_smulₛₗ
  map_smul := by
    intro u n v
    obtain ⟨x, rfl⟩ := (ideal k hk).mkQ_surjective u
    obtain ⟨y, rfl⟩ := (ideal k hk).mkQ_surjective v
    change onQuotient k hk hr ((W k hk).smul (π k hk x) n (π k hk y)) =
      (W k hk).smul (onQuotient k hk hr (π k hk x)) n (onQuotient k hk hr (π k hk y))
    rw [product_mk, onQuotient_mk, onQuotient_mk, onQuotient_mk, product_mk]
    exact congrArg (π k hk) ((compactRealStructure hr hk).map_smul x n y)
  map_vacuum := congrArg (π k hk) (compactRealStructure hr hk).map_vacuum
  map_omega := congrArg (π k hk) (compactRealStructure hr hk).map_omega
  parity := fun _ => 1
  sq := by
    intro h v _
    obtain ⟨x, rfl⟩ := (ideal k hk).mkQ_surjective v
    change onQuotient k hk hr (onQuotient k hk hr (π k hk x)) = (1 : ℂ) • π k hk x
    rw [onQuotient_mk, onQuotient_mk, lift_sq, one_smul]

theorem compact_mk (x : WakModule k) :
    (compact k hk hr).rho (π k hk x) = π k hk (compactRho hr x) := rfl

theorem compact_current (a : Fin 3) (n : ℤ) (x : Space k hk) :
    (compact k hk hr).rho (current k hk a n x) =
      -current k hk (Lowest.adjointColour a) n ((compact k hk hr).rho x) := by
  obtain ⟨v, rfl⟩ := (ideal k hk).mkQ_surjective x
  rw [intertwine, compact_mk, compact_mk, intertwine, compactRho_J, map_neg]
  rfl

theorem compact_unique (R : RealStructure (W k hk))
    (hc : ∀ a n x, R.rho (current k hk a n x) =
      -current k hk (Lowest.adjointColour a) n (R.rho x)) :
    R.rho = (compact k hk hr).rho := by
  apply AddMonoidHom.ext
  refine (cyclic k hk).generate (fun x => R.rho x = (compact k hk hr).rho x)
    ?_ ?_ ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro c x hx
    rw [R.antilinear, (compact k hk hr).antilinear, hx]
  · rw [R.map_vacuum, (compact k hk hr).map_vacuum]
  · intro a n _ x hx
    rw [hc, compact_current, hx]

/-- The actual affine conclusion with the singular rank as sole
representation-theoretic input. -/
theorem compact_of_rank (m : ℕ) (hm : 1 ≤ m)
    (level : k + 2 = 2 / ((2*m+1 : ℕ) : ℂ))
    (rank : RankBound k hk (current k hk) (current_preserves k hk) m) :
    GradedUnitary (form k hk) (compact k hk hr) (flag k hk) :=
  of_rank k hk (current k hk) (current_preserves k hk) rfl
    (compact k hk hr) (compact_current k hk hr) m hm level rank

end Atlas28.SimpleAffine

#check @Atlas28.SimpleAffine.compact
#check @Atlas28.SimpleAffine.compact_unique
#check @Atlas28.SimpleAffine.compact_of_rank
#print axioms Atlas28.SimpleAffine.ideal_stable
#print axioms Atlas28.SimpleAffine.compact
#print axioms Atlas28.SimpleAffine.compact_current
#print axioms Atlas28.SimpleAffine.compact_unique
#print axioms Atlas28.SimpleAffine.compact_of_rank
