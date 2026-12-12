import Atlas28.Top

/-!
# A weight-six sign calculation without dividing by a Gram minor

After clearing denominators the short-vector pairing has coefficient
70c+29. The other scalar vanishes at both exceptional boundary charges.
The argument does not cancel it. Nonzero vectors in the layer force
strict negativity of the diagonal even when the universal Gram matrix
has lower rank.
-/

noncomputable section
namespace Atlas28.Six
open VOA.VirGradedUnitarity

def factor (c : ℂ) : ℂ := 3/4 * c * (2*c-1) * (5*c+22) * (7*c+68)

theorem scalar (n : ℕ) (hn : 2 ≤ n) :
    ∃ d l : ℝ, d < 0 ∧ 0 ≤ l ∧ 70 * boundaryCharge n + 29 = (d : ℂ) ∧
      factor (boundaryCharge n) = (l : ℂ) := by
  let c := boundaryMinimalCentralCharge n
  have hc : c < 0 := boundaryMinimalCentralCharge_neg n hn
  have hu : 5*c + 22 ≤ 0 := by
    have h := neg_boundaryMinimalCentralCharge_sub_twentyTwo_fifths_nonneg n hn
    change 0 ≤ -c - 22/5 at h
    linarith
  have hv : 0 ≤ (5*c+22)*(7*c+68) := by
    rcases hn.eq_or_lt with rfl|hn
    · norm_num [c, boundaryMinimalCentralCharge]
    apply mul_nonneg_of_nonpos_of_nonpos hu
    have he : 7*c+68 = -(((n : ℚ)-3)*(84*n+18)/(2*n+1)) := by
      dsimp [c, boundaryMinimalCentralCharge]
      have hd : 2*(n : ℚ)+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [he]
    have hn' : (3 : ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact neg_nonpos.mpr (by positivity)
  have hd : 70*c + 29 < 0 := by linarith
  have hl : 0 ≤ 3/4 * c * (2*c-1) * (5*c+22) * (7*c+68) := by
    rw [mul_assoc _ (5*c+22) (7*c+68)]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc.le) (by linarith)) hv
  refine ⟨((70*c+29 : ℚ) : ℝ),
    ((3/4 * c * (2*c-1) * (5*c+22) * (7*c+68) : ℚ) : ℝ),
    by exact_mod_cast hd, by exact_mod_cast hl, ?_, ?_⟩
  · simp only [boundaryCharge, c]
    push_cast
    rfl
  · simp only [factor, boundaryCharge, c]
    push_cast
    rfl

/-- The last row of a triangular change of basis. Only the span of the
four vectors is required. The images may be linearly dependent. -/
theorem sign_of_row {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (S : Submodule ℂ V)
    (a b c t z x : V) (d l : ℝ)
    (hd : d < 0) (hl : 0 ≤ l)
    (span : ∀ f : V →ₗ[ℂ] ℂ, f a = 0 → f b = 0 → f c = 0 → f t = 0 → ∀ v ∈ S, f v = 0)
    (sep : (∀ v ∈ S, B x v = 0) → x = 0)
    (hx : x ∈ S) (hne : x ≠ 0)
    (ha : B x a = 0) (hb : B x b = 0) (hc : B x c = 0)
    (hza : B z a = 0) (hzb : B z b = 0) (hzc : B z c = 0)
    (hzt : B z t = (l : ℂ)) (hzx : B z x = (d : ℂ) * B x t)
    (hreal : star (B x t) = B x t) :
    (B x x).re < 0 := by
  have ht : B x t ≠ 0 := fun he => hne (sep (span (B x) ha hb hc he))
  have hr : ((B x t).re : ℂ) = B x t := Complex.conj_eq_iff_re.mp hreal
  have ht' : (B x t).re ≠ 0 := fun he => ht (by rw [← hr, he, Complex.ofReal_zero])
  let f := (l : ℂ) • B x - (B x t) • B z
  have he : f x = 0 := by
    refine span f ?_ ?_ ?_ ?_ x hx
    · simp [f, ha, hza]
    · simp [f, hb, hzb]
    · simp [f, hc, hzc]
    · simp [f, hzt, mul_comm]
  have he' : (l : ℂ) * B x x = (d : ℂ) * ((B x t).re : ℂ)^2 := by
    have heq := sub_eq_zero.mp (show (l : ℂ) * B x x - B x t * B z x = 0 from he)
    rw [heq, hzx, hr]
    ring
  have heR := congrArg Complex.re he'
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at heR
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg hl h)) (heR.trans_lt (mul_neg_of_neg_of_pos hd
    (sq_pos_of_ne_zero ht')))

end Atlas28.Six

#check @Atlas28.Six.scalar
#check @Atlas28.Six.sign_of_row
#print axioms Atlas28.Six.scalar
#print axioms Atlas28.Six.sign_of_row
