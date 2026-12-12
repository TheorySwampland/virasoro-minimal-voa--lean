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
    return changes
