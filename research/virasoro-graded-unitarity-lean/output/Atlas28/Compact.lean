import Atlas28.Connection

/-!
# Compact conjugation on a current vacuum representation

Negative current modes generate the space from the fixed vacuum. Moving
one mode at a time proves symmetry and conjugation compatibility without
needing a basis or a formula for the coefficients of the conjugation.
-/

namespace Atlas28
open VOA VOA.VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

/-- A normalized current form on a cyclic vacuum representation. -/
structure CurrentVacuum (B : InvariantForm W) (M : Fin 3 → ℤ → Module.End ℂ V) : Prop where
  normal : B.Normalized
  vacuum : ∀ a n, 0 < n → M a n W.vacuum = 0
  adj : ∀ a n x y, B.form (M a n x) y = - B.form x (M a (-n) y)
  generate : ∀ (P : V → Prop), P 0 →
    (∀ x y, P x → P y → P (x+y)) → (∀ (c : ℂ) x, P x → P (c • x)) →
    P W.vacuum → (∀ a n, n < 0 → ∀ x, P x → P (M a n x)) → ∀ x, P x

namespace CurrentVacuum

variable {B : InvariantForm W} {M : Fin 3 → ℤ → Module.End ℂ V}
    (A : CurrentVacuum B M)

include A

theorem vacuum_left (a : Fin 3) (n : ℤ) (hn : n < 0) (x : V) :
    B.form W.vacuum (M a n x) = 0 := by
  have he := A.adj a (-n) W.vacuum x
  rw [A.vacuum _ _ (by omega), map_zero, LinearMap.zero_apply, neg_neg] at he
  exact neg_eq_zero.mp he.symm

theorem vacuum_symm (x : V) : B.form W.vacuum x = B.form x W.vacuum := by
  refine A.generate (fun y => B.form W.vacuum y = B.form y W.vacuum)
    ?_ ?_ ?_ rfl ?_ x
  · simp
  · intro y z hy hz
    rw [map_add, map_add, LinearMap.add_apply, hy, hz]
  · intro c y hy
    rw [map_smul, map_smul, LinearMap.smul_apply, hy]
  · intro a n hn y _
    rw [A.vacuum_left a n hn, A.adj, A.vacuum _ _ (by omega), map_zero, neg_zero]

theorem symmetric : B.IsSymmetric := by
  refine A.generate (fun x => ∀ y, B.form x y = B.form y x)
    ?_ ?_ ?_ A.vacuum_symm ?_
  · intro y
    simp
  · intro x z hx hz y
    rw [map_add, LinearMap.add_apply, map_add, hx, hz]
  · intro c x hx y
    rw [map_smul, LinearMap.smul_apply, map_smul, hx]
  · intro a n _ x hx y
    rw [A.adj, hx, A.adj, neg_neg, neg_neg]

variable (R : RealStructure W)
    (hR : ∀ a n x, R.rho (M a n x) = -M (Lowest.adjointColour a) n (R.rho x))

include hR

theorem involutive (x : V) : R.rho (R.rho x) = x := by
  refine A.generate (fun y => R.rho (R.rho y) = y) ?_ ?_ ?_ ?_ ?_ x
  · simp
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]
  · intro c y hy
    rw [R.antilinear, R.antilinear, starRingEnd_apply, starRingEnd_apply, star_star, hy]
  · rw [R.map_vacuum, R.map_vacuum]
  · intro a n _ y hy
    rw [hR, map_neg, hR, neg_neg, Lowest.dual_colours.invol, hy]

theorem vacuum_conj (x : V) :
    B.form W.vacuum (R.rho x) = (starRingEnd ℂ) (B.form W.vacuum x) := by
  refine A.generate (fun y => B.form W.vacuum (R.rho y) =
      (starRingEnd ℂ) (B.form W.vacuum y)) ?_ ?_ ?_ ?_ ?_ x
  · simp
  · intro u v hu hv
    rw [map_add, map_add, map_add, map_add, hu, hv]
  · intro c y hy
    rw [R.antilinear, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, map_mul]
  · rw [R.map_vacuum, A.normal.vacuum_self, map_one]
  · intro a n hn y _
    rw [hR, map_neg, A.vacuum_left _ n hn, A.vacuum_left _ n hn, neg_zero, map_zero]

theorem conjugate (x y : V) :
    B.form (R.rho x) (R.rho y) = (starRingEnd ℂ) (B.form x y) := by
  refine A.generate (fun v => ∀ w, B.form (R.rho v) (R.rho w) =
      (starRingEnd ℂ) (B.form v w)) ?_ ?_ ?_ ?_ ?_ x y
  · intro w
    simp
  · intro u v hu hv w
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, hu, hv]
  · intro c v hv w
    rw [R.antilinear, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hv,
      smul_eq_mul, smul_eq_mul, map_mul]
  · intro w
    rw [R.map_vacuum, A.vacuum_conj R hR]
  · intro a n _ v hv w
    rw [hR, map_neg, LinearMap.neg_apply, A.adj, neg_neg, A.adj, map_neg, ← hv, hR,
      map_neg, neg_neg]

end CurrentVacuum
end Atlas28

#check @Atlas28.CurrentVacuum.symmetric
#check @Atlas28.CurrentVacuum.involutive
#check @Atlas28.CurrentVacuum.conjugate
#print axioms Atlas28.CurrentVacuum.symmetric
#print axioms Atlas28.CurrentVacuum.involutive
#print axioms Atlas28.CurrentVacuum.conjugate
