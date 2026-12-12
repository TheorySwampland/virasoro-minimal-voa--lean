module

public import Atlas28.Layer
public import Atlas28.SquarePrefix

/-!
# Position of both current components in the induction

The projection onto the preceding step was constructed only through weight
`h`. The lowered component is in layer `p` even when `p = 0`, since the
test against strictly earlier steps then has empty domain. The positivity
of the three required families of vectors follows from the induction
hypothesis at weights strictly below `h`.
-/

@[expose] public section
noncomputable section
namespace Atlas28.Square

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]
variable {R : ℕ → ℤ → Submodule ℂ V} {M : ι → ℤ → Module.End ℂ V} {s : ι → ι}
variable {G : V → V → ℂ} {P : Module.End ℂ V} {p h : ℕ}

/-- The filtration input for transporting layers. -/
structure LayerAction (R : ℕ → ℤ → Submodule ℂ V) (M : ι → ℤ → Module.End ℂ V)
    (s : ι → ι) (G : V → V → ℂ) : Prop where
  mono : ∀ i j n, i ≤ j → R i n ≤ R j n
  preserve : ∀ a (n : ℤ), 0 ≤ n → ∀ p k x, x ∈ R p k → M a n x ∈ R p (k - n)
  raise : ∀ a (n : ℕ), 0 < n → ∀ p k x, x ∈ R p k → M a (-(n : ℤ)) x ∈ R (p + 1) (k + n)
  adj : ∀ a (n : ℤ) x y, G (M a n x) y = G x (M (s a) (-n) y)

theorem LayerAction.horizontal (L : LayerAction R M s G) {H : HermitianData G}
    {n : ℤ} (a : ι) {x : V} (hx : x ∈ layer H R p n) :
    M a 0 x ∈ layer H R p n := by
  refine ⟨by simpa only [sub_zero] using L.preserve a 0 le_rfl p n x hx.1, ?_⟩
  intro i hi y hy
  have hy' : M (s a) 0 y ∈ R i n := by
    simpa only [sub_zero] using L.preserve (s a) 0 le_rfl i n y hy
  rw [← H.symm (M a 0 x) y, L.adj, neg_zero, ← H.symm (M (s a) 0 y) x,
    hx.2 i hi _ hy', star_zero, star_zero]

namespace StepProjection

/-- A uniform change of sign preserves the projection and separation. -/
theorem signed (A : StepProjection R p h G P) (k : ℕ) :
    StepProjection R p h (twist G k) P where
  idem := A.idem
  self x y := by rw [twist, twist, A.self]
  sep x hx hz := A.sep x hx fun y hy => (twist_eq_zero _ _ _ _).mp (hz y hy)
  image := A.image
  fix := A.fix
  test n hn x hx y := by rw [twist, twist, A.test n hn x hx y]
  decompose := A.decompose

theorem stable_of_action (A : StepProjection R p h G P) (L : LayerAction R M s G) :
    StablePrefix M P :=
  A.stablePrefix M fun a n hn k _ x hx => L.preserve a n hn p k x hx

/-- The complementary projection takes the current step into its new layer. -/
theorem Q_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (hm : ∀ i j n, i ≤ j → R i n ≤ R j n)
    {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V} (hx : x ∈ R (p + 1) n) :
    Q P x ∈ layer H R (p + 1) n := by
  rw [Q_apply, mem_layer_succ H R hm]
  refine ⟨sub_mem hx (hm _ _ _ (Nat.le_succ p) (A.image _ _ hn _ hx)), ?_⟩
  intro y hy
  have hs : G y (x - P x) = G y x - G y (P x) :=
    map_sub (AddMonoidHom.mk' (G y) (H.add_right y)) x (P x)
  rw [hs, A.test n hn y hy x, sub_self]

theorem orth (A : StepProjection R p h G P) {H : HermitianData G}
    {n : ℤ} (hn : n ≤ (h : ℤ)) (nd : SeparatedAt G R n)
    {x : V} (hx : x ∈ layer H R (p + 1) n) : P x = 0 := by
  refine nd p _ (A.image _ n hn x hx.1) ?_
  intro y hy
  rw [A.test n hn y hy x]
  exact hx.2 _ (Nat.lt_succ_self p) y hy

/-- Separation of the new layer follows by testing first its projection
and then its complement. This is independent of any sign conclusion. -/
theorem layer_separates (A : StepProjection R p h G P) (H : HermitianData G)
    (hm : ∀ i j n, i ≤ j → R i n ≤ R j n) (nd : SeparatedAt G R h) :
    ∀ x ∈ layer H R (p + 1) h,
      (∀ y ∈ layer H R (p + 1) h, twist G (p + 1) x y = 0) → x = 0 := by
  intro x hx hz
  refine nd (p + 1) x hx.1 ?_
  intro y hy
  have hpy : G (P y) x = 0 :=
    hx.2 p (Nat.lt_succ_self p) (P y) (A.image _ _ le_rfl y hy)
  have hq : G x (Q P y) = 0 :=
    (twist_eq_zero G (p + 1) x _).mp (hz _ (A.Q_mem H hm le_rfl hy))
  rw [show y = Q P y + P y by rw [Q_apply, sub_add_cancel], H.add_left,
    ← H.symm x (Q P y), hq, hpy, star_zero, add_zero]

theorem upper_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (L : LayerAction R M s G) {n : ℤ} (hn : n ≤ (h : ℤ))
    {x : V} (hx : x ∈ R (p + 1) n) (a : ι) (l : ℕ) :
    upper P (posMode M) a l x ∈ layer H R (p + 1) (n - l) :=
  A.Q_mem H L.mono (by omega) (L.preserve a l (by omega) (p + 1) n x hx)

/-- A positive current applied to the top layer is orthogonal to every
step strictly below the preceding step. -/
theorem lower_mem (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V}
    (hx : x ∈ layer H R (p + 1) n) (a : ι) {l : ℕ} (hl : 0 < l) :
    lower P (posMode M) a l x ∈ layer H R p (n - l) := by
  have hle : n - (l : ℤ) ≤ (h : ℤ) := by omega
  rw [lower_apply, posMode]
  refine ⟨A.image _ _ hle _ (L.preserve a l (by omega) (p + 1) n x hx.1), ?_⟩
  intro i hi y hy
  have ht := L.raise (s a) l hl i _ y hy
  rw [sub_add_cancel] at ht
  rw [A.test _ hle y (L.mono i p _ hi.le hy), ← H.symm (M a l x) y, L.adj,
    ← H.symm (M (s a) (-(l : ℤ)) y) x, hx.2 (i + 1) (by omega) _ ht,
    star_zero, star_zero]

/-- Both orders have total weight `n - i.2 - u.2`. Negative weights are
allowed in the statement. -/
theorem F_mem (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} {n : ℤ} (hn : n ≤ (h : ℤ)) {x : V}
    (hx : x ∈ layer H R (p + 1) n) (i u : ι × ℕ) (hi : 0 < i.2) (hu : 0 < u.2) :
    F (upper P (posMode M)) (lower P (posMode M)) x i u ∈
      layer H R p (n - i.2 - u.2) := by
  rw [F]
  apply Submodule.sub_mem
  · exact A.lower_mem L (by omega) (A.upper_mem H L hn hx.1 i.1 i.2) u.1 hu
  · rw [show n - (i.2 : ℤ) - (u.2 : ℤ) = n - (u.2 : ℤ) - (i.2 : ℤ) by omega]
    exact A.lower_mem L (by omega) (A.upper_mem H L hn hx.1 u.1 u.2) i.1 hi

variable [Fintype ι]

/-- The negative dual mode is applied to weight `h - u.2`, so this
calculation never needs the preceding projection at weight above `h`. -/
theorem X_mem (A : StepProjection R p h G P) (H : HermitianData G)
    (L : LayerAction R M s G) (d : ι → ℝ) {x : V} (hx : x ∈ R (p + 1) h) :
    X (lower P (posMode M)) (upper P (negMode M s d)) h x ∈ layer H R (p + 1) h := by
  rw [X_apply]
  refine Submodule.sum_mem _ ?_
  intro u hu
  have hu' := (mem_modes.mp hu).1
  have hb : lower P (posMode M) u.1 u.2 x ∈ R p ((h : ℤ) - u.2) :=
    A.image _ _ (by omega) _ (L.preserve u.1 u.2 (by omega) (p + 1) h x hx)
  have hn := L.raise (s u.1) u.2 hu' p _ _ hb
  rw [sub_add_cancel] at hn
  rw [upper_apply, negMode_apply]
  exact A.Q_mem H L.mono le_rfl (Submodule.smul_mem _ _ hn)

/-- The upper-component term of the energy has its sign at a lower weight. -/
theorem upper_pos (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h) (i : ι × ℕ) (hi : i ∈ modes ι h) :
    let y := upper P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < (twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  exact hs ((h : ℤ) - i.2) (by omega) _ _ (A.upper_mem H L le_rfl hx.1 i.1 i.2)

/-- The minus sign for a projected lower component changes layer parity. -/
theorem lower_pos (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h) (i : ι × ℕ) (hi : i ∈ modes ι h) :
    let y := lower P (posMode M) i.1 i.2 x
    y ≠ 0 → 0 < -(twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  intro y hy
  rw [twist_succ, Pi.neg_apply, Pi.neg_apply, Complex.neg_re, neg_neg]
  exact hs ((h : ℤ) - i.2) (by omega) _ _ (A.lower_mem L le_rfl hx i.1 hp) hy

/-- The entire rectangular family of double-current images lies in weights
strictly below the induction bound. -/
theorem pair_nonneg (A : StepProjection R p h G P) (L : LayerAction R M s G)
    {H : HermitianData G} (hs : ∀ n < (h : ℤ), SignedAt H R n)
    (x : V) (hx : x ∈ layer H R (p + 1) h)
    (i : ι × ℕ) (hi : i ∈ modes ι h) (u : ι × ℕ) (hu : u ∈ modes ι h) :
    let y := F (upper P (posMode M)) (lower P (posMode M)) x i u
    0 ≤ -(twist G (p + 1) y y).re := by
  have hp := (mem_modes.mp hi).1
  have hq := (mem_modes.mp hu).1
  intro y
  rw [twist_succ, Pi.neg_apply, Pi.neg_apply, Complex.neg_re, neg_neg]
  by_cases hy : y = 0
  · rw [hy, twist, H.zero_left, mul_zero, Complex.zero_re]
  · exact (hs ((h : ℤ) - i.2 - u.2) (by omega) _ _
      (A.F_mem L le_rfl hx i u hp hq) hy).le

end StepProjection
end Atlas28.Square
end
