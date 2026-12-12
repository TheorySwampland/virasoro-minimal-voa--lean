module

public import Atlas28.SquareCurrent

/-!
# Horizontal action on the two energies

In the ordinary and dual current bases, a horizontal generator acts with
opposite transposed matrices. Their contractions commute with this generator.
This applies before and after projection and gives adjointness for the sum of
the two energies without assuming positivity in the current weight.
-/

@[expose] public section
noncomputable section
namespace Atlas28.Square

open Finset

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
variable (T : Module.End ℂ V) (J N : ι → ℕ → Module.End ℂ V)
variable (c : ι → ι → ℂ)

/-- A horizontal action on the two mode families. -/
structure Covariant : Prop where
  pos : ∀ (b : ι) (n : ℕ), 0 < n → ∀ x,
    T (J b n x) - J b n (T x) = ∑ a : ι, c b a • J a n x
  neg : ∀ (b : ι) (n : ℕ), 0 < n → ∀ x,
    T (N b n x) - N b n (T x) = -(∑ a : ι, c a b • N a n x)

variable {T J N c}
variable {M : ι → ℤ → Module.End ℂ V} {s : ι → ι} {d : ι → ℝ}
variable {f : ι → ι → ι → ℂ} {z : ι → ι → ℤ → ℂ} {P U : Module.End ℂ V}
variable {h : ℕ} {G : V → V → ℂ}

/-- Both transformation rules follow from the ordinary mode commutators. -/
theorem CurrentLaw.horizontal (C : CurrentLaw M f z) (D : DualColours s d f) (a : ι) :
    Covariant (M a 0) (posMode M) (negMode M s d) (f a) where
  pos b n hn x := by
    simpa only [posMode, Nat.cast_zero, zero_add] using C.pos a b 0 n (by omega) x
  neg b n hn x := by
    simpa only [posMode, Nat.cast_zero, Nat.sub_zero] using C.mixed_lt D a b hn x

/-- A projection commuting with a horizontal generator gives the same
transformation laws for the lowering and raising components. -/
theorem Covariant.project (C : Covariant T J N c) (hp : ∀ x, T (P x) = P (T x)) :
    Covariant T (lower P J) (upper P N) c where
  pos b n hn x := by
    simp only [lower_apply, hp, ← map_sub, C.pos b n hn, map_sum, map_smul]
  neg b n hn x := by
    have hq (y : V) : T (Q P y) = Q P (T y) := by
      rw [Q_apply, map_sub, hp, Q_apply]
    simp only [upper_apply, hq, ← map_sub, C.neg b n hn, map_neg, map_sum, map_smul]

/-- Contraction of a representation with its dual commutes with the action. -/
theorem Covariant.X_comm (C : Covariant T J N c) (h : ℕ) (x : V) :
    T (X J N h x) = X J N h (T x) := by
  rw [X_apply, X_apply, map_sum, ← sub_eq_zero, ← sum_sub_distrib, modes, sum_product_right]
  refine sum_eq_zero ?_
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp hn).1
  let Z : ι → ι → V := fun b a => c b a • N b n (J a n x)
  have term (b : ι) : T (N b n (J b n x)) - N b n (J b n (T x)) =
      (∑ a : ι, Z b a) - (∑ a : ι, Z a b) := by
    calc
      _ = (T (N b n (J b n x)) - N b n (T (J b n x))) +
          (N b n (T (J b n x)) - N b n (J b n (T x))) := by abel
      _ = _ := by
        rw [C.neg b n hn', ← map_sub, C.pos b n hn']
        simp only [Z, map_sum, map_smul]
        abel
  change (∑ b : ι, (T (N b n (J b n x)) - N b n (J b n (T x)))) = 0
  rw [sum_congr rfl (fun b _ => term b), sum_sub_distrib, sum_comm, sub_self]

/-- Stability under a generator and its adjoint gives commutation with
the projection. Only separation on the preceding step is used. -/
theorem Pairing.comm_projection (H : Pairing P J N h d G) (R : Prefix P J h)
    (adj : ∀ x y, G (T x) y = G x (U y))
    (ht : ∀ x, P x = x → P (T x) = T x)
    (hu : ∀ y, P y = y → P (U y) = U y)
    (sep : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0) :
    ∀ x, T (P x) = P (T x) := by
  intro x
  apply sub_eq_zero.mp
  refine sep _ ?_ ?_
  · rw [map_sub, ht _ (R.idem x), R.idem]
  · intro y hy
    rw [H.subL, adj, H.self, hu y hy, H.self, hy, adj, sub_self]

/-- Both the difference and the lowering energy are compatible with
horizontal adjoints. Adding twice the latter gives the positive candidate. -/
theorem Pairing.energy_adj (H : Pairing P J N h d G) (R : Prefix P J h)
    (C : Covariant T J N c) (adj : ∀ x y, G (T x) y = G x (U y))
    (ht : ∀ x, T (P x) = P (T x)) (hu : ∀ y, U (P y) = P (U y))
    (x : V) {y : V} (hy : P y = 0) :
    energy (upper P J) h d G (T x) y + energy (lower P J) h d (-G) (T x) y =
      energy (upper P J) h d G x (U y) + energy (lower P J) h d (-G) x (U y) := by
  have hy' : P (U y) = 0 := by rw [← hu, hy, map_zero]
  have hd : energy (upper P J) h d G (T x) y - energy (lower P J) h d (-G) (T x) y =
      energy (upper P J) h d G x (U y) - energy (lower P J) h d (-G) x (U y) := by
    rw [H.split_energy R, H.split_energy R, ← C.X_comm, adj]
  have hl : energy (lower P J) h d (-G) (T x) y = energy (lower P J) h d (-G) x (U y) := by
    apply neg_injective
    rw [← H.lower_energy R _ hy, ← H.lower_energy R _ hy', ← (C.project ht).X_comm, adj]
  calc
    _ = (energy (upper P J) h d G (T x) y - energy (lower P J) h d (-G) (T x) y) +
          2 * energy (lower P J) h d (-G) (T x) y := by ring
    _ = _ := by rw [hd, hl]; ring

/-- The two horizontal adjoints needed by the lowest-weight argument
are special cases, obtained by choosing the negative root or the Cartan. -/
theorem CurrentLaw.energy_adj (C : CurrentLaw M f z) (D : DualColours s d f)
    (R : StablePrefix M P) (H : Pairing P (posMode M) (negMode M s d) h d G)
    (adj : ∀ a x y, G (M a 0 x) y = G x (M (s a) 0 y))
    (sep : ∀ x, P x = x → (∀ y, P y = y → G x y = 0) → x = 0)
    (a : ι) (x : V) {y : V} (hy : P y = 0) :
    energy (upper P (posMode M)) h d G (M a 0 x) y +
        energy (lower P (posMode M)) h d (-G) (M a 0 x) y =
      energy (upper P (posMode M)) h d G x (M (s a) 0 y) +
        energy (lower P (posMode M)) h d (-G) x (M (s a) 0 y) := by
  have hp (b : ι) := H.comm_projection (R.toPrefix h) (adj b)
    (R.stable b 0 le_rfl) (R.stable (s b) 0 le_rfl) sep
  exact H.energy_adj (R.toPrefix h) (C.horizontal D a) (adj a) (hp a) (hp (s a)) x hy

end Atlas28.Square
end
