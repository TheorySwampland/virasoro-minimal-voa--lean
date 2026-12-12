module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Virasoro vacuum-word pairings

For the (2,q) minimal models, the vacuum Virasoro commutator computes the radial
Shapovalov form on words. Global conformal covariance then gives the plane two-point
form at separation i on each weight space. See [Arabi Ardehali–Beem–Lemos–Rastelli,
§3.3 and Appendix B](https://arxiv.org/html/2507.23781v2#A2).
-/

@[expose] public section
namespace ResearchAtlas.Atlas0028VirasoroGradedUnitarity

noncomputable section

/-- Virasoro central charge of the (2,q) minimal model in Atlas 28. -/
def centralCharge (q : ℕ) : ℚ := 13 - 12 / (q : ℚ) - 3 * q

/-- Commute a nonnegative mode L_m through the suffix until it kills the vacuum.
The two shorter vacuum words are produced by the Witt and central terms of [L_m,L_n].
The already traversed prefix occurs in its original order. -/
def commute (c : ℚ) (eval : List ℤ → ℚ) (m : ℤ) (before : List ℤ) : List ℤ → ℚ
  | [] => 0
  | n :: rest =>
    ((m - n : ℤ) : ℚ) * eval (before ++ (m + n) :: rest) +
      (if m + n = 0 then c * ((m : ℚ) ^ 3 - m) / 12 * eval (before ++ rest) else 0) +
      commute c eval m (before ++ [n]) rest

/-- Normalized vacuum expectation of a word of Virasoro modes using the vacuum
commutation rules. Each commutator removes at least one mode, so the word's
length bounds the required recursion depth. A negative leading mode kills the bra. -/
def vacuumMoment (c : ℚ) (modes : List ℤ) : ℚ :=
  let rec go : ℕ → List ℤ → ℚ
    | _, [] => 1
    | 0, _ :: _ => 0
    | depth + 1, m :: rest => if m < 0 then 0 else commute c (go depth) m [] rest
  go modes.length modes

/-- A list of offsets n_i stands for the ordered product of creation modes L_(-2-n_i)
applied to the vacuum. All such words are allowed, including the empty word. -/
abbrev Word : Type := List ℕ

/-- The L₀ eigenvalue of the mode word. -/
def weight (u : Word) : ℕ := (u.map (· + 2)).sum

/-- Mode indices in the ket, acting on the vacuum. -/
def ket (u : Word) : List ℤ := u.map fun n => -(2 + (n : ℤ))

/-- The normalized Shapovalov pairing of two real vacuum words with the indicated
list of extra modes inserted between the bra and the ket. -/
def matrixElement (q : ℕ) (u : Word) (insertions : List ℤ) (v : Word) : ℚ :=
  vacuumMoment (centralCharge q) ((ket u).reverse.map Neg.neg ++ insertions ++ ket v)

/-- Real matrix elements of the plane two-point form at separation i on weight h.
They are the sum of radial pairings of L₁ʲ descendants divided by (j!)².
See the tower calculation in the accompanying statement and Appendix B of
Arabi Ardehali–Beem–Lemos–Rastelli, arXiv:2507.23781v2. -/
def planeEntry (q h : ℕ) (u v : Word) : ℚ :=
  ∑ j ∈ Finset.range (h + 1),
    matrixElement q u (List.replicate j (-1) ++ List.replicate j 1) v /
      (j.factorial : ℚ) ^ 2

/-- Finite complex linear combinations of vacuum words before quotienting null states. -/
abbrev State : Type := Word →₀ ℂ

/-- Extend a real word matrix linearly in the first slot and antilinearly in the second.
Conjugation fixes the vacuum and every mode word. -/
def pairing (entry : Word → Word → ℚ) (a b : State) : ℂ :=
  a.sum fun u x => b.sum fun v y => x * star y * (entry u v : ℂ)

/-- Representatives in the weight-h filtration step G_p. -/
def InStep (h p : ℕ) (a : State) : Prop :=
  ∀ u ∈ a.support, weight u = h ∧ u.length ≤ p

/-- Vanishing in the simple vacuum representation L(c,0) means orthogonality
to every word of this weight under the ordinary Shapovalov form. -/
def NullAt (q h : ℕ) (a : State) : Prop :=
  ∀ v : Word, weight v = h →
    pairing (fun u w => matrixElement q u [] w) a (Finsupp.single v 1) = 0

end
end ResearchAtlas.Atlas0028VirasoroGradedUnitarity
