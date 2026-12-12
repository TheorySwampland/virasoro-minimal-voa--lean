module

public import ResearchAtlas.Atlas0028VirasoroGradedUnitarity.Definition
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Atlas 28 through one creation mode

This calculation uses only the locked rational evaluator. The recurrence
for a positive mode followed by a string of ones is coupled to the
vanishing of the words with a leading one. This proves the relevant
vacuum Ward identity directly, without an existence hypothesis for a
representation. The plane sum then has a strictly negative first term
and nonpositive remaining terms for every central charge in the problem.
-/

@[expose] public section
noncomputable section

namespace Atlas28

open ResearchAtlas.Atlas0028VirasoroGradedUnitarity

namespace OneMoment

/-- An in-progress computation with the exact remaining depth. -/
def cross (c : ℚ) (m : ℤ) (b r : List ℤ) : ℚ :=
  commute c (vacuumMoment.go c (b.length + r.length)) m b r

private theorem head_cross (c : ℚ) (m : ℤ) (r : List ℤ) (hm : 0 ≤ m) :
    vacuumMoment c (m :: r) = cross c m [] r := by
  simp only [vacuumMoment, List.length_cons, vacuumMoment.go, ite_eq_right (not_lt.mpr hm),
    cross, List.length_nil, zero_add]

private theorem cross_nil (c : ℚ) (m : ℤ) (b : List ℤ) : cross c m b [] = 0 := by
  simp only [cross, commute]

/-- The Witt part of one crossing, when the central term vanishes. -/
private theorem cross_step (c : ℚ) (m n : ℤ) (b r : List ℤ)
    (hz : m + n = 0 → (m : ℚ) ^ 3 - m = 0) :
    cross c m b (n :: r) =
      ((m : ℚ) - n) * vacuumMoment c (b ++ (m + n) :: r) + cross c m (b ++ [n]) r := by
  have h₁ : (b ++ [n]).length + r.length = b.length + (n :: r).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h₂ : (b ++ (m + n) :: r).length = b.length + (n :: r).length := by
    rw [List.length_append, List.length_cons, List.length_cons]
  unfold cross
  rw [commute, h₁, Int.cast_sub, vacuumMoment, h₂]
  by_cases h : m + n = 0
  · rw [ite_eq_left h, hz h, mul_zero, zero_div, zero_mul, add_zero]
  · rw [ite_eq_right h, add_zero]

private theorem cross_one (c : ℚ) (n : ℤ) (b r : List ℤ) :
    cross c 1 b (n :: r) =
      (1 - (n : ℚ)) * vacuumMoment c (b ++ (1 + n) :: r) + cross c 1 (b ++ [n]) r := by
  simpa only [Int.cast_one] using cross_step c 1 n b r (by intro _; norm_num)

private theorem cross_ones (c : ℚ) (b : List ℤ) (k : ℕ) (r : List ℤ) :
    cross c 1 b (List.replicate k 1 ++ r) = cross c 1 (b ++ List.replicate k 1) r := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, cross_one, Int.cast_one,
        sub_self, zero_mul, zero_add, ih, List.append_assoc, List.singleton_append]

/-- A string of ones followed by a single opposite mode has zero moment. -/
theorem ones_zero (c : ℚ) (k : ℕ) :
    vacuumMoment c (List.replicate k 1 ++ [-(k : ℤ)]) = 0 := by
  induction k with
  | zero =>
      simpa only [List.replicate_zero, List.nil_append, Nat.cast_zero, neg_zero,
        cross_nil] using head_cross c 0 [] le_rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, head_cross c 1 _ (by omega), cross_ones,
        List.nil_append, cross_one, cross_nil, add_zero,
        show 1 + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega, ih, mul_zero]

/-- Moment with `i` ones before a nonnegative mode `m` and `j` after it.
The final mode makes the total mode number zero. -/
def block (c : ℚ) (i m j : ℕ) : ℚ :=
  vacuumMoment c (List.replicate i 1 ++
    ((m : ℤ) :: (List.replicate j 1 ++ [-((i : ℤ) + m + j)])))

theorem block_base (c : ℚ) (m : ℕ) :
    block c 0 m 0 = c * ((m : ℚ) ^ 3 - m) / 12 := by
  have hm : ¬ (m : ℤ) < 0 := by omega
  simp only [block, List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add,
    add_zero, vacuumMoment, List.length_cons, List.length_nil, vacuumMoment.go,
    ite_eq_right hm, commute, add_neg_cancel, ite_true, Int.cast_natCast,
    lt_self_iff_false, ite_false, mul_zero, mul_one]

/-- Move the first `1` to the right. Only two crossings contribute. -/
private theorem block_left (c : ℚ) (i m j : ℕ) :
    block c (i + 1) m j =
      (1 - (m : ℚ)) * block c i (m + 1) j +
      ((i : ℚ) + m + j + 2) * block c i m j := by
  let z : ℤ := -(((i + 1 : ℕ) : ℤ) + m + j)
  change vacuumMoment c
    (1 :: (List.replicate i 1 ++ ((m : ℤ) :: (List.replicate j 1 ++ [z])))) = _
  have hc : 1 - (z : ℚ) = (i : ℚ) + m + j + 2 := by dsimp [z]; push_cast; ring
  rw [head_cross c 1 _ (by omega), cross_ones, List.nil_append, cross_one,
    cross_ones, cross_one, cross_nil, add_zero, Int.cast_natCast, hc,
    show 1 + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by omega,
    show 1 + z = -((i : ℤ) + m + j) by dsimp [z]; omega,
    show z = -((i : ℤ) + ((m + 1 : ℕ) : ℤ) + j) by dsimp [z]; omega]
  simp only [block, List.append_assoc, List.nil_append, List.cons_append]

/-- Once `m` has passed a one, all later commutator contributions have a
leading one. This is the inner induction on the remaining suffix. -/
private theorem cross_after_one (c : ℚ) (N : ℕ)
    (lower : ∀ k < N, ∀ i m, block c (i + 1) m k = 0)
    (m j : ℕ) (hj : j ≤ N) (i : ℕ) (z : ℤ)
    (hz : ((i + 1 : ℕ) : ℤ) + m + j + z = 0) :
    cross c m (List.replicate (i + 1) 1) (List.replicate j 1 ++ [z]) = 0 := by
  induction j generalizing i with
  | zero =>
      rw [List.replicate_zero, List.nil_append, cross_step c m z _ _ (by intro h; exfalso; omega),
        cross_nil, add_zero, show (m : ℤ) + z = -((i + 1 : ℕ) : ℤ) by omega,
        ones_zero, mul_zero]
  | succ j ih =>
      rw [List.replicate_succ (n := j), List.cons_append,
        cross_step c m 1 _ _ (by intro h; exfalso; omega), ← List.replicate_succ']
      have ht : vacuumMoment c (List.replicate (i + 1) 1 ++
          (((m : ℤ) + 1) :: (List.replicate j 1 ++ [z]))) = 0 := by
        rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
          show z = -(((i + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + j) by omega]
        exact lower j (by omega) i (m + 1)
      rw [ht, mul_zero, zero_add]
      exact ih (i := i + 1) (by omega) (by omega)

private theorem block_step_of_lower (c : ℚ) (j : ℕ)
    (lower : ∀ k < j + 1, ∀ i m, block c (i + 1) m k = 0) (m : ℕ) :
    block c 0 m (j + 1) = ((m : ℚ) - 1) * block c 0 (m + 1) j := by
  let z : ℤ := -(((0 : ℕ) : ℤ) + m + ((j + 1 : ℕ) : ℤ))
  change vacuumMoment c ((m : ℤ) :: 1 :: (List.replicate j 1 ++ [z])) = _
  have htail : cross c m ([] ++ [1]) (List.replicate j 1 ++ [z]) = 0 :=
    cross_after_one c (j + 1) lower m j (by omega) 0 z (by dsimp [z]; omega)
  rw [head_cross c m _ (by omega), cross_step c m 1 _ _ (by intro h; exfalso; omega),
    htail, add_zero, Int.cast_natCast, Int.cast_one,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
    show z = -(((0 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + j) by dsimp [z]; omega]
  rfl

/-- The first equality gives the cancellation produced by the first one.
The second extends the cancellation through arbitrarily many leading ones. -/
theorem block_law (c : ℚ) (j : ℕ) :
    (∀ m : ℕ, (1 - (m : ℚ)) * block c 0 (m + 1) j +
      ((m : ℚ) + j + 2) * block c 0 m j = 0) ∧
    (∀ i m : ℕ, block c (i + 1) m j = 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
      have hb : ∀ m : ℕ, (1 - (m : ℚ)) * block c 0 (m + 1) j +
          ((m : ℚ) + j + 2) * block c 0 m j = 0 := by
        intro m
        cases j with
        | zero =>
            rw [block_base, block_base]
            push_cast
            ring
        | succ j =>
            have hstep := block_step_of_lower c j (fun k hk => (ih k hk).2)
            rw [hstep (m + 1), hstep m]
            have hp := (ih j (by omega)).1 (m + 1)
            push_cast at hp ⊢
            linear_combination ((m : ℚ) - 1) * hp
      refine ⟨hb, ?_⟩
      intro i
      induction i with
      | zero =>
          intro m
          rw [block_left, Nat.cast_zero, zero_add]
          exact hb m
      | succ i hi =>
          intro m
          rw [block_left, hi, hi, mul_zero, mul_zero, add_zero]

theorem block_step (c : ℚ) (m j : ℕ) :
    block c 0 m (j + 1) = ((m : ℚ) - 1) * block c 0 (m + 1) j :=
  block_step_of_lower c j (fun k _ => (block_law c k).2) m

theorem block_nonpos (c : ℚ) (hc : c ≤ 0) (m j : ℕ) : block c 0 m j ≤ 0 := by
  induction j generalizing m with
  | zero =>
      rw [block_base]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc ?_) (by norm_num)
      cases m with
      | zero => norm_num
      | succ m =>
          push_cast
          rw [show ((m : ℚ) + 1) ^ 3 - (m + 1) = (m : ℚ) * (m + 1) * (m + 2) by ring]
          positivity
  | succ j ih =>
      rw [block_step]
      cases m with
      | zero =>
          have h : block c 0 1 j = 0 := by
            cases j with
            | zero => rw [block_base]; norm_num
            | succ j => rw [block_step]; norm_num
          simp only [Nat.zero_add, h, mul_zero, le_refl]
      | succ m =>
          exact mul_nonpos_of_nonneg_of_nonpos
            (by rw [Nat.cast_succ, add_sub_cancel_right]; positivity) (ih _)

/-- Once the crossed prefix starts with a negative mode, the bra kills
every shorter expectation, at every recursion depth. -/
private theorem negative_prefix (c : ℚ) (d : ℕ) (m : ℤ) (b r : List ℤ) :
    commute c (vacuumMoment.go c d) m (-1 :: b) r = 0 := by
  have kill : ∀ t : List ℤ, vacuumMoment.go c d (-1 :: t) = 0 := by
    intro t
    cases d <;> simp [vacuumMoment.go]
  induction r generalizing b with
  | nil => rw [commute]
  | cons n r ih =>
      simp only [commute, List.cons_append, kill, mul_zero, ite_self, ih, add_zero]

theorem translation_head (c : ℚ) (m : ℕ) (r : List ℤ) :
    vacuumMoment c (((m + 1 : ℕ) : ℤ) :: -1 :: r) =
      ((m : ℚ) + 2) * vacuumMoment c ((m : ℤ) :: r) := by
  have hz : ((m + 1 : ℕ) : ℤ) + -1 = 0 → (((m + 1 : ℕ) : ℤ) : ℚ) ^ 3 -
      (((m + 1 : ℕ) : ℤ) : ℚ) = 0 := by
    intro h
    have : m = 0 := by omega
    subst m
    norm_num
  rw [head_cross c ((m + 1 : ℕ) : ℤ) _ (by omega), cross_step _ _ _ _ _ hz,
    show ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) by omega,
    List.nil_append, List.nil_append, cross, negative_prefix, add_zero]
  push_cast
  ring

theorem translation_nonpos (c : ℚ) (m : ℕ) (r : List ℤ)
    (h : vacuumMoment c ((m : ℤ) :: r) ≤ 0) (j : ℕ) :
    vacuumMoment c (((m + j : ℕ) : ℤ) :: (List.replicate j (-1) ++ r)) ≤ 0 := by
  induction j with
  | zero => simpa only [Nat.add_zero, List.replicate_zero, List.nil_append] using h
  | succ j ih =>
      rw [Nat.add_succ, List.replicate_succ, List.cons_append, translation_head]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ih

end OneMoment

open OneMoment

theorem centralCharge_neg (q : ℕ) (hq : 5 ≤ q) : centralCharge q < 0 := by
  have h : (5 : ℚ) ≤ q := by exact_mod_cast hq
  have hd : (0 : ℚ) ≤ 12 / (q : ℚ) := by positivity
  unfold centralCharge
  linarith

private theorem single_entry (q n : ℕ) (I : List ℤ) :
    matrixElement q [n] I [n] = vacuumMoment (centralCharge q)
      (((n + 2 : ℕ) : ℤ) :: (I ++ [-((n + 2 : ℕ) : ℤ)])) := by
  rw [matrixElement, show ((n + 2 : ℕ) : ℤ) = 2 + (n : ℤ) by omega]
  simp [ket]

/-- The radial diagonal at weight `n+2`. -/
theorem radial_single_eq (q n : ℕ) :
    matrixElement q [n] [] [n] =
      centralCharge q * (((n : ℚ) + 2) ^ 3 - (n + 2)) / 12 := by
  rw [single_entry]
  simpa only [block, List.replicate_zero, List.nil_append, Nat.cast_zero,
    zero_add, add_zero, Nat.cast_add, Nat.cast_ofNat] using block_base (centralCharge q) (n + 2)

theorem radial_single_neg (q : ℕ) (hq : 5 ≤ q) (n : ℕ) :
    matrixElement q [n] [] [n] < 0 := by
  rw [radial_single_eq]
  refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (centralCharge_neg q hq) ?_) (by norm_num)
  rw [show ((n : ℚ) + 2) ^ 3 - (n + 2) = ((n : ℚ) + 1) * (n + 2) * (n + 3) by ring]
  positivity

/-- The inserted modes at every index occurring in the plane sum. -/
theorem descendant_single_nonpos (q : ℕ) (hq : 5 ≤ q) (n j : ℕ) (hj : j ≤ n + 2) :
    matrixElement q [n] (List.replicate j (-1) ++ List.replicate j 1) [n] ≤ 0 := by
  rw [single_entry, List.append_assoc]
  let m := n + 2 - j
  have h : vacuumMoment (centralCharge q)
      ((m : ℤ) :: (List.replicate j 1 ++ [-((n + 2 : ℕ) : ℤ)])) ≤ 0 := by
    rw [show ((n + 2 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + (m : ℤ) + j by dsimp [m]; omega]
    exact block_nonpos _ (centralCharge_neg q hq).le m j
  have h' := translation_nonpos _ m _ h j
  rw [show m + j = n + 2 by dsimp [m]; omega] at h'
  exact h'

/-- Strict negativity of the plane pairing on every one-letter word.
Oddness is unnecessary at this length. -/
theorem planeEntry_single_neg (q : ℕ) (hq : 5 ≤ q) (n : ℕ) :
    planeEntry q (n + 2) [n] [n] < 0 := by
  rw [planeEntry]
  apply Finset.sum_neg'
  · intro j hj
    exact div_nonpos_of_nonpos_of_nonneg
      (descendant_single_nonpos q hq n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (sq_nonneg _)
  · refine ⟨0, by simp, ?_⟩
    simpa only [List.replicate_zero, List.nil_append, Nat.factorial_zero, Nat.cast_one,
      one_pow, div_one] using radial_single_neg q hq n

/-!
## Complex representatives and the quotient tests

At fixed weight there is at most one word of length at most one. Its
diagonal entry has sign determined by the actual word length. The strict
test in the second clause rules out any repeated step of the filtration.
-/

theorem planeEntry_vacuum (q : ℕ) : planeEntry q 0 [] [] = 1 := by
  simp [planeEntry, matrixElement, ket, vacuumMoment, vacuumMoment.go]

/-- The second coefficient is conjugated, including off the diagonal. -/
theorem pairing_single (entry : Word → Word → ℚ) (u v : Word) (x y : ℂ) :
    pairing entry (Finsupp.single u x) (Finsupp.single v y) =
      x * star y * (entry u v : ℂ) := by
  simp [pairing]

private theorem short_word {w : Word} (hw : w.length ≤ 1) :
    w = [] ∨ ∃ i : ℕ, w = [i] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons i t =>
    rw [List.length_cons] at hw
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    exact Or.inr ⟨i, by rw [ht]⟩

private theorem short_word_unique {u v : Word} (hu : u.length ≤ 1) (hv : v.length ≤ 1)
    (he : weight u = weight v) : u = v := by
  rcases short_word hu with rfl | ⟨i, rfl⟩ <;>
    rcases short_word hv with rfl | ⟨j, rfl⟩
  · rfl
  · simp [weight] at he
  · simp [weight] at he
  · simpa [weight] using he

private theorem short_entry_sign (q : ℕ) (hq : 5 ≤ q) {w : Word} (hw : w.length ≤ 1) :
    0 < (-1 : ℝ) ^ w.length * (planeEntry q (weight w) w w : ℝ) := by
  rcases short_word hw with rfl | ⟨n, rfl⟩
  · simp [weight, planeEntry_vacuum]
  · have hn : (planeEntry q (n + 2) [n] [n] : ℝ) < 0 :=
      Rat.cast_lt_zero.mpr (planeEntry_single_neg q hq n)
    simpa [weight] using hn

private theorem one_support {h p : ℕ} (hp : p ≤ 1) {a : State}
    (ha : InStep h p a) {w : Word} (hw : w ∈ a.support) :
    a.support ⊆ {w} := by
  intro u hu
  exact Finset.mem_singleton.mpr <| short_word_unique ((ha u hu).2.trans hp)
    ((ha w hw).2.trans hp) ((ha u hu).1.trans (ha w hw).1.symm)

/-- A nonzero representative has a unique occupied length and its
corresponding signed plane norm is strictly positive. -/
theorem one_occupied_length (q : ℕ) (hq : 5 ≤ q) {h p : ℕ} (hp : p ≤ 1)
    {a : State} (ha : InStep h p a) (hne : a ≠ 0) :
    ∃ r ≤ p, (∀ u ∈ a.support, u.length = r) ∧
      0 < (-1 : ℝ) ^ r * (pairing (planeEntry q h) a a).re := by
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨hwt, hl⟩ := ha w hw
  have hs := one_support hp ha hw
  have he := Finsupp.support_subset_singleton.mp hs
  refine ⟨w.length, hl, fun _ hu => congrArg List.length (Finset.mem_singleton.mp (hs hu)), ?_⟩
  rw [he, ← hwt, pairing_single, Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.ratCast_re, mul_left_comm]
  exact mul_pos (Complex.normSq_pos.mpr (Finsupp.mem_support_iff.mp hw))
    (short_entry_sign q hq (hl.trans hp))

private theorem null_zero (q h : ℕ) : NullAt q h 0 := by
  intro v _
  simp [pairing]

/-- The full radial radical has trivial intersection with every such
step. Only the occupied word is needed to detect a nonzero vector. -/
theorem nullAt_iff_zero_through_one (q : ℕ) (hq : 5 ≤ q) {h p : ℕ} (hp : p ≤ 1)
    {a : State} (ha : InStep h p a) : NullAt q h a ↔ a = 0 := by
  constructor
  · intro hn
    by_contra hne
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hz := hn w (ha w hw).1
    have hd : matrixElement q w [] w ≠ 0 := by
      rcases short_word ((ha w hw).2.trans hp) with rfl | ⟨n, rfl⟩
      · simp [matrixElement, ket, vacuumMoment, vacuumMoment.go]
      · exact (radial_single_neg q hq n).ne
    rw [Finsupp.support_subset_singleton.mp (one_support hp ha hw), pairing_single,
      star_one, mul_one] at hz
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hw) (Rat.cast_ne_zero.mpr hd) hz
  · rintro rfl
    exact null_zero q h

/-- Atlas 28 with no weight cutoff and length at most one. The sign of the
central charge already suffices for these steps, so oddness is unnecessary. -/
theorem graded_unitary_through_one (q : ℕ) (hq : 5 ≤ q) (h p : ℕ) (hp : p ≤ 1) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  constructor
  · intro a ha ho
    by_cases he : a = 0
    · rw [he]
      exact null_zero q h
    obtain ⟨r, _, _, hpos⟩ := one_occupied_length q hq hp ha he
    have hz : pairing (planeEntry q h) a a = 0 := ho a ha
    rw [hz, Complex.zero_re, mul_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  · intro a ha hn ho
    have he : a ≠ 0 := mt (nullAt_iff_zero_through_one q hq hp ha).mpr hn
    obtain ⟨r, hr, hlen, hpos⟩ := one_occupied_length q hq hp ha he
    rcases Nat.eq_or_lt_of_le hr with hrp | hrp
    · subst r
      exact hpos
    · have hz : pairing (planeEntry q h) a a = 0 :=
        ho a fun u hu => ⟨(ha u hu).1, (hlen u hu).trans_lt hrp⟩
      rw [hz, Complex.zero_re, mul_zero] at hpos
      exact (lt_irrefl _ hpos).elim

/-- Through weight three the first step exhausts the whole space.
This includes every cutoff for the vacuum and the empty weight-one space. -/
theorem graded_unitary_low_weight (q : ℕ) (hq : 5 ≤ q) (h p : ℕ) (hh : h ≤ 3) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re) := by
  by_cases hp : p ≤ 1
  · exact graded_unitary_through_one q hq h p hp
  have small : ∀ a, InStep h p a → InStep h 1 a := by
    intro a ha w hw
    have he := (ha w hw).1
    refine ⟨he, ?_⟩
    cases w with
    | nil => simp
    | cons i t =>
      cases t with
      | nil => simp
      | cons j t =>
        simp only [weight, List.map_cons, List.sum_cons] at he
        omega
  have nd := (graded_unitary_through_one q hq h 1 le_rfl).1
  constructor
  · intro a ha ho
    exact nd a (small a ha) fun b hb => ho b fun u hu =>
      ⟨(hb u hu).1, (hb u hu).2.trans (by omega)⟩
  · intro a ha hn ho
    exfalso
    exact hn (nd a (small a ha) fun b hb => ho b fun u hu =>
      ⟨(hb u hu).1, lt_of_le_of_lt (hb u hu).2 (by omega)⟩)

end Atlas28
end

#check @Atlas28.graded_unitary_through_one
#check @Atlas28.graded_unitary_low_weight
#print axioms Atlas28.planeEntry_single_neg
#print axioms Atlas28.nullAt_iff_zero_through_one
#print axioms Atlas28.graded_unitary_through_one
#print axioms Atlas28.graded_unitary_low_weight
