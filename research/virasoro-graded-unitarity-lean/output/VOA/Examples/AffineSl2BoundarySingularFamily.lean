/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
-- Atlas 28 moves the boundary arithmetic to the following import.
import VOA.Examples.AffineSl2BoundaryLevel
import VOA.Examples.AffineSl2BoundaryMaximalIdeal
-- Atlas 28 retains the full general candidate and maximal-generation
-- arguments. The two worked examples and the separate free-field route are omitted.

namespace VOA
namespace AffineSl2BoundarySingularFamily

open VertexOperatorAlgebra
open AffineVOA AffineVOA.Inst AffineVOA.Strong
open AffineSl2BoundaryC2 QuasiLisseSl2 Sl2Pres
open Sl2Symbol

noncomputable section

/-! ### Adamović--Milas parameter conversion

Adamović--Milas write an admissible level in lowest terms as `a/q`.  For the boundary family
their numerator is `2-2q`.  The integer called `N=2q+a-1` in their Theorem 3.1.4 is therefore
exactly one.  Their singular weight

`k Lambda_0 - q N delta + N alpha`

consequently has conformal weight `q=2n+1` and horizontal highest weight two. -/

/-- The integer numerator in the Adamović--Milas convention `k=a/q`. -/
def amNumerator (n : ℕ) : ℤ := 2 - 2 * (denominator n : ℤ)

/-- The denominator in the same convention. -/
def amDenominator (n : ℕ) : ℕ := denominator n

/-- Their auxiliary integer `N=2q+a-1`. -/
def amN (n : ℕ) : ℤ := 2 * (amDenominator n : ℤ) + amNumerator n - 1

@[simp] theorem amNumerator_eq (n : ℕ) : amNumerator n = -4 * (n : ℤ) := by
  simp [amNumerator, denominator]
  ring

@[simp] theorem amN_eq_one (n : ℕ) : amN n = 1 := by
  simp [amN, amDenominator, amNumerator]

/-- The repository's boundary-level formula is literally the Adamović--Milas rational
parameter. -/
theorem level_eq_amFraction (n : ℕ) :
    level n = (amNumerator n : ℂ) / (amDenominator n : ℂ) := by
  rw [level, amNumerator, amDenominator]
  field_simp [denominator_cast_ne_zero n]
  push_cast
  ring

/-- The delta coefficient in the Adamović--Milas singular weight is the expected conformal
weight `2n+1`. -/
@[simp] theorem am_singularConformalWeight (n : ℕ) :
    (amDenominator n : ℤ) * amN n = (denominator n : ℤ) := by
  simp [amDenominator]

/-! ## The representation-theoretic packages -/

/-- The intrinsic affine highest-weight data of a boundary singular-vector candidate.

The level equality is retained as data because it lets the structure also package concrete
vectors whose ambient `WakModule k` type has already been fixed, without transporting vectors
through equality of level parameters. -/
structure Candidate (k : ℂ) (n : ℕ) where
  /-- The boundary family starts at `n=1`, equivalently at odd denominator `p=3`. -/
  indexPositive : 1 ≤ n
  /-- This is the boundary level `-2+2/(2n+1)`. -/
  isBoundaryLevel : k = level n
  /-- Noncriticality, needed by the closed affine VOA construction. -/
  noncritical : k + 2 ≠ 0
  /-- The singular-vector candidate. -/
  vector : WakModule k
  /-- It has the predicted conformal weight `2n+1`. -/
  homogeneous : vector ∈ gradingZA k (denominator n : ℤ)
  /-- It is horizontal-highest. -/
  horizontalRaising : J k colE 0 vector = 0
  /-- Its horizontal Cartan weight is two. -/
  horizontalCharge : J k colH 0 vector = (2 : ℂ) • vector
  /-- Every strictly positive current mode annihilates it. -/
  positiveSingular : SingP k vector
  /-- The candidate is an honest nonzero vector. -/
  nonzero : vector ≠ 0

/-- The primitive-vector route to irreducibility.  Primitive existence is internal, from
positive energy and horizontal `sl₂` local nilpotence on current words.  The sole field here is
therefore the model-specific uniqueness assertion: after quotienting by the displayed singular
vector, every remaining affine primitive vector is on the vacuum line. -/
structure PrimitiveCriterionData (k : ℂ) (n : ℕ) extends Candidate k n where
  onlyVacuumPrimitive :
    AffineSl2BoundaryMaximalIdeal.OnlyVacuumAffinePrimitives
      k noncritical vector

namespace Candidate

/-- A candidate plus model-specific primitive uniqueness gives the complete primitive-criterion
package.  The primitive-existence theorem is proved, not an input. -/
noncomputable def toPrimitiveCriterionData {k : ℂ} {n : ℕ} (C : Candidate k n)
    (honly : AffineSl2BoundaryMaximalIdeal.OnlyVacuumAffinePrimitives
      k C.noncritical C.vector) :
    PrimitiveCriterionData k n where
  toCandidate := C
  onlyVacuumPrimitive := honly

end Candidate

/-- The additional data needed by the boundary `C₂` presentation.

`maximalGeneration` is exactly the conclusion of the Adamović--Milas maximal-submodule theorem.
The symbol identity is obtained on paper from affine highest-weight data, the
Arakawa--Jiang--Moreau nonvanishing theorem, and the one-dimensional harmonic line in
`S^(2n+1)(sl₂)` of horizontal highest weight two. -/
structure ClassicalData (k : ℂ) (n : ℕ) extends Candidate k n where
  /-- Nonzero normalization of the highest `C₂` symbol. -/
  symbolCoefficient : ℂ
  symbolCoefficient_ne_zero : symbolCoefficient ≠ 0
  /-- The highest symbol is the expected harmonic vector. -/
  highestSymbol :
    mk₂ (affineSl2VOA_closed k noncritical) vector =
      symbolCoefficient • symbolAlg k noncritical (eSym * casSym ^ n)
  /-- The primitive singular vector generates the maximal vacuum ideal. -/
  maximalGeneration :
    QuotVOA.maxGradedIdeal (affineSl2VOA_closed k noncritical) =
      SingVec.idealGen (affineSl2VOA_closed k noncritical) vector

/-- The literal representation-theoretic payload of Adamović--Milas, Theorem 3.1.4, after
specializing its admissible parameters to the boundary family.

The published formula `L(k,0) = M(k,0) / U(ŝl₂)v_sing` says precisely that the quotient by the
singular current submodule is irreducible.  We therefore carry current irreducibility, not a VOA
ideal equality.  `AffineSl2BoundaryMaximalIdeal` proves it equivalent to generation of the maximal
current submodule and transports it to the maximal graded VOA ideal.

The direct irreducible-quotient theorem remains the strongest source-faithful import.  The
alternative `PrimitiveCriterionData` route shows that it can be reduced to the literal assertion
that every affine primitive vector in the singular quotient lies on the vacuum line; primitive
existence is proved internally. -/
structure AdamovicMilasData (k : ℂ) (n : ℕ) extends Candidate k n where
  quotientIrreducible :
    AffineSl2BoundaryMaximalIdeal.SingularQuotientCurrentIrreducible
      k noncritical vector

namespace PrimitiveCriterionData

/-- The quotient is nonzero from the already stored positive-weight singular-vector data. -/
theorem quotientNonzero {k : ℂ} {n : ℕ} (D : PrimitiveCriterionData k n) :
    (⊤ : Submodule ℂ
      (WakModule k ⧸ SingVec.idealGen (affineSl2VOA_closed k D.noncritical) D.vector)) ≠ ⊥ := by
  apply AffineSl2BoundaryMaximalIdeal.singularQuotient_top_ne_bot_of_SingP
    k D.noncritical D.vector D.positiveSingular D.nonzero
    (w := (denominator n : ℤ))
  · exact_mod_cast denominator_pos n
  · exact D.homogeneous

/-- Internal primitive existence plus vacuum-line uniqueness gives current irreducibility. -/
theorem quotientIrreducible {k : ℂ} {n : ℕ} (D : PrimitiveCriterionData k n) :
    AffineSl2BoundaryMaximalIdeal.SingularQuotientCurrentIrreducible
      k D.noncritical D.vector :=
  AffineSl2BoundaryMaximalIdeal.currentIrreducible_of_onlyVacuumAffinePrimitives
    k D.noncritical D.vector D.quotientNonzero D.onlyVacuumPrimitive

/-- The primitive-vector package promotes to the direct Adamović--Milas irreducible-quotient
package by a proved adapter. -/
noncomputable def toAdamovicMilasData {k : ℂ} {n : ℕ} (D : PrimitiveCriterionData k n) :
    AdamovicMilasData k n where
  toCandidate := D.toCandidate
  quotientIrreducible := D.quotientIrreducible

/-- The same criterion gives maximal affine-current-submodule generation. -/
theorem maximalSubmodule {k : ℂ} {n : ℕ} (D : PrimitiveCriterionData k n) :
    AffineSl2BoundaryMaximalIdeal.AffineVacuumMaximalSubmoduleGenerated
      k D.noncritical D.vector :=
  AffineSl2BoundaryMaximalIdeal.affineVacuumMaximalSubmoduleGenerated_of_onlyVacuumAffinePrimitives
    k D.noncritical D.vector D.quotientNonzero D.onlyVacuumPrimitive

end PrimitiveCriterionData

namespace AdamovicMilasData

/-- The irreducible-quotient statement transported to maximal generation of the affine current
submodule. -/
theorem maximalSubmodule {k : ℂ} {n : ℕ} (D : AdamovicMilasData k n) :
    AffineSl2BoundaryMaximalIdeal.AffineVacuumMaximalSubmoduleGenerated
      k D.noncritical D.vector :=
  (AffineSl2BoundaryMaximalIdeal.affineVacuumMaximalSubmoduleGenerated_iff_currentIrreducible
    k D.noncritical D.vector).2 D.quotientIrreducible

/-- The published affine-module conclusion transported to the exact VOA maximal-ideal equality. -/
theorem maximalGeneration {k : ℂ} {n : ℕ} (D : AdamovicMilasData k n) :
    QuotVOA.maxGradedIdeal (affineSl2VOA_closed k D.noncritical) =
      SingVec.idealGen (affineSl2VOA_closed k D.noncritical) D.vector :=
  AffineSl2BoundaryMaximalIdeal.maxGradedIdeal_eq_idealGen_of_affineVacuumMaximalSubmoduleGenerated
    k D.noncritical D.vector D.maximalSubmodule

/-- Adding the independent highest-symbol input upgrades the published singular-vector theorem
to all data needed by the boundary `C₂` presentation. -/
noncomputable def toClassicalData {k : ℂ} {n : ℕ} (D : AdamovicMilasData k n)
    (coefficient : ℂ) (hcoefficient : coefficient ≠ 0)
    (hsymbol :
      mk₂ (affineSl2VOA_closed k D.noncritical) D.vector =
        coefficient • symbolAlg k D.noncritical (eSym * casSym ^ n)) :
    ClassicalData k n where
  toCandidate := D.toCandidate
  symbolCoefficient := coefficient
  symbolCoefficient_ne_zero := hcoefficient
  highestSymbol := hsymbol
  maximalGeneration := D.maximalGeneration

end AdamovicMilasData

namespace ClassicalData

/-- Positive-current singularity gives the uniform representative PBW upper bound. -/
theorem singularC2PBWUpper {k : ℂ} {n : ℕ} (D : ClassicalData k n) :
    SingularC2PBWUpper k D.noncritical n D.vector :=
  singularC2PBWUpper_of_highestSymbol_and_SingP k D.noncritical n D.vector
    D.symbolCoefficient D.symbolCoefficient_ne_zero D.highestSymbol D.positiveSingular

/-- The full boundary `C₂` presentation follows from `ClassicalData`.  Universal affine symbol
injectivity is supplied internally by the proved Wakimoto/PBW theorem. -/
theorem exactPresentation {k : ℂ} {n : ℕ} (D : ClassicalData k n) :
    Presentation.IsExactPresentation (boundaryIdeal n)
      (quotientSymbol k D.noncritical
        (QuotVOA.maxGradedIdeal (affineSl2VOA_closed k D.noncritical))
        (QuotVOA.maxGradedIdeal_isIdeal _)
        (QuotVOA.maxGradedIdeal_isGradedIdeal _)) :=
  exact_boundary_simple_of_highestSymbol_and_SingP k D.noncritical n D.vector
    D.symbolCoefficient D.symbolCoefficient_ne_zero D.highestSymbol
    (AffineSl2WakimotoLiLeading.universalSymbolAlg_injective k D.noncritical)
    D.maximalGeneration D.positiveSingular

end ClassicalData

end
end AffineSl2BoundarySingularFamily
end VOA
