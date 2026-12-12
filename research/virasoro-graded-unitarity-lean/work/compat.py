"""Explicit imports and small elaboration edits after cutting unused branches."""
from pathlib import Path
EX=Path('VOA/Examples')
def file(key):return (EX/(key+'.lean')) if '/' not in key else Path('VOA')/(key+'.lean')
def local_changes(lib):
    changes={}
    def update(key,before,after):
        p=file(key)
        s=changes.get(p,lib[p]).decode()
        if s.count(before)!=1:raise ValueError((p,before))
        changes[p]=s.replace(before,after).encode()
    def add(key,*names):
        p=file(key)
        s=changes.get(p,lib[p]).decode()
        i=s.index('import ')
        extra='-- Atlas 28 makes the dependencies of this proof explicit.\n'
        extra+=''.join('import '+n+'\n' for n in names)
        changes[p]=(s[:i]+extra+s[i:]).encode()
    add('AffineSl2ScreeningPolynomial','Mathlib.Algebra.Algebra.Rat')
    add('AffineSl2WakimotoDescendants','Mathlib.Algebra.MvPolynomial.CommRing')
    add('AffineSl2BelowCriticalNoWall','Mathlib.Basic.Complex.BigOperators')
    update('JetProductLocal','import Mathlib\n',"""-- Atlas 28 narrows the umbrella to polynomial and finite-sum tools.
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
""")
    add('AffineSl2FockTopMatrices','Mathlib.Algebra.MvPolynomial.CommRing')
    add('SymbolModelJetDual','Mathlib.RingTheory.Derivation.Lie')
    update('SymbolModelJetDual','''  | mul_X p x hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, hp, smul_eq_mul, smul_eq_mul]
    congr 1
    obtain ⟨b, j⟩ := x
    congr 1
    fin_cases b
    · simp [jetDerVal, killU_shiftVar_zero]
    · simp [jetDerVal, killU_shiftVar_one]''','''  | mul_X p x hp =>
    -- Atlas 28 checks the identity on a generator before the product rule.
    have hx : killU (jetDer (2, m) (X x)) = jetDer (2, m) (killU (X x)) := by
      obtain ⟨b, j⟩ := x
      fin_cases b
      · simp [jetDerVal, killU_shiftVar_zero]
      · simp [jetDerVal, killU_shiftVar_one]
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, hp, smul_eq_mul, smul_eq_mul, hx]''')
    add('Commutative/InfiniteJet','Mathlib.Algebra.MvPolynomial.Variables')
    for key in ('Filtered/LiModeLeibniz','Filtered/LiModeJacobi'):
        update(key,'cbz_eq_zero_of_lt (by positivity) hlarge','cbz_lt (by positivity) hlarge')
    add('JetProductLower','Mathlib.Data.Sym.Card')
    update('TwoSeriesModelCharEval','lowC 0 3 a = -MvPolynomial.C (X a)',
        'lowC 0 3 a = -(MvPolynomial.C (X a : TPoly) : MPoly TPoly)')
    add('TwoSeriesModelCharGF','Mathlib.RingTheory.MvPowerSeries.Rename')
    update('TwoSeriesMembershipTest', '''  simp [ψn, tn, testT, testSer]
  first
    | exact (Ideal.Quotient.lift_mk ..).trans (MvPolynomial.aeval_X ..)
    | (rw [Ideal.Quotient.lift_mk]; simp)''', '''  -- Atlas 28 evaluates the lift on this generator before reducing the series.
  change testT n (X m) = _
  rw [testT, MvPolynomial.aeval_X, testSer, PowerSeries.coeff_mk]''')
    add('TwoSeriesInclDegOne','Mathlib.RingTheory.PowerSeries.Binomial')
    return changes
