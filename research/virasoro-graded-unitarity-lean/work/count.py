"""Factor the coefficient and socle-label identities out of the BRST application.

These identities are used on the transfer path before the singular rank
estimate is turned into a sign. Keep the original declaration names and
the exact distinction between a coefficient equality and a dimension bound.
"""
from pathlib import Path
if __package__:from .character import ex
else:from character import ex

R,A,L,P,D=[ex('RRLower'+s) for s in ('QBinomial','Andrews','Limit','Partition','Reduction')]
G,C,B=[ex(s) for s in ('LeeYangTransferAssemblyCharacter','LeeYangCharacterCount','LeeYangCharacterReduction')]
S,E,F,I,K=[ex('TwoSeriesCharacter'+s) for s in ('AGSeries','AGEval','AGFormal','AGIdentity','KacCount')]
M,W,Y=[ex('TwoSeriesSocleCount'+s) for s in ('Multisum','Words','Gordon')]
SO=ex('TwoSeriesInvariantsSocle')
OUTER=ex('TwoSeriesSocleCountIdentity')
SHORT=[R,A,L,P,G,C,B,D,S,E,F,M,W,OUTER]

def narrow(lib):
    def original(f):return lib[f].decode()
    data={}
    def replace(f,old,new):
        s=data.get(f,original(f))
        if s.count(old)!=1:raise ValueError((f,old))
        data[f]=s.replace(old,new)
    def add(f,text):
        s=data.get(f,original(f))
        i=s.index('import ')
        data[f]=s[:i]+'-- Atlas 28 makes this dependency explicit.\n'+text+'\n'+s[i:]
    replace(R,'import Mathlib\n','''-- Atlas 28 replaces the Mathlib umbrella by direct imports.
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
''')
    add(L,'''import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card''')
    add(P,'import Mathlib.Combinatorics.Enumerative.Partition.Basic')
    replace(G,'import VOA.Examples.LeeYangTransferAssemblyAffine',
        '-- Atlas 28 separates the numerical definition from the affine construction.\n'
        'import VOA.Examples.VirasoroGoodFiltration\nimport VOA.Examples.LeeYangRigidity')
    for f in [ex('LeeYangTransferAssemblyInputs'),ex('InvariantSymbolCyclic')]:
        add(f,'import VOA.Examples.LeeYangTransferAssemblyAffine')
    replace(S,'import Mathlib\n','''-- Atlas 28 uses only the power-series dependencies.
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
''')
    # Give the finite alternating coefficient a definition independent
    # of the interpretation of the Kac labels.
    k=original(K)
    a=k.index('/-- The Rocha-Caridi exponent')
    b=k.index('/-- **Matching a line',a)
    coeff=k[a:b]
    data[K]=k[:a]+k[b:]
    add(K,'import VOA.Examples.TwoSeriesCharacterAGFormal')
    i=original(I)
    x=i.index('namespace VOA.TwoSeriesCharacter.AG\n')
    y=i.index('namespace VOA.TwoSeries\n',x)
    data[F]=i[:i.index('import VOA.')]+"""-- Atlas 28 moves the formal-series argument and its coefficient definition
-- from TwoSeriesCharacterAGIdentity and TwoSeriesCharacterKacCount.
import VOA.Examples.TwoSeriesCharacterAGEval
import VOA.Examples.TwoSeriesCharacterAGCombinatorics
import VOA.Examples.RRLowerAndrews

namespace VOA.TwoSeriesCharacter.KacGram
open Finset
noncomputable section
variable (n : ℕ)

"""+coeff+"""end
end VOA.TwoSeriesCharacter.KacGram

"""+i[x:y].rstrip()+'\n'
    data[I]=i[:x]+i[y:]
    add(I,'import VOA.Examples.TwoSeriesCharacterAGFormal')
    replace(M,'import VOA.Examples.TwoSeriesCharacterAGIdentity\nimport VOA.Examples.TwoSeriesCharacterGU',
        '-- Atlas 28 imports only the series involved in the multisum.\n'
        'import VOA.Examples.TwoSeriesCharacterAGFormal')
    # Labels, degree, count and the count theorem precede any application
    # to a concrete cohomology class.
    z=original(SO)
    a=z.index('/-! ### Socle words')
    b=z.index('\nend\n\nend VOA.SocleEval',a)
    data[SO]=z[:a]+z[b:]
    add(SO,'import VOA.Examples.TwoSeriesSocleCountIdentity')
    y=original(Y)
    j=y.index('namespace VOA.SocleCount\n')
    l=y.index('namespace VOA.TwoSeries\n',j)
    data[OUTER]=y[:y.index('import VOA.')]+"""-- Atlas 28 groups the socle labels from TwoSeriesInvariantsSocle with the
-- counting proof from TwoSeriesSocleCountGordon. No affine hypothesis enters.
import VOA.Examples.TwoSeriesSocleCountWords

namespace VOA.SocleEval
open scoped BigOperators
noncomputable section

"""+z[a:b]+"""
end
end VOA.SocleEval

"""+y[j:l].rstrip()+'\n'
    data[Y]=y[:j]+'-- Atlas 28 moves the counting proof to TwoSeriesSocleCountIdentity.\n'+y[l:]
    add(ex('RRLowerAndrews'),'''import Mathlib.Algebra.Order.Interval.Finset.SuccPred''')
    add(ex('RRLowerAndrews'),'''import Mathlib.Order.SuccPred.Int''')
    return {p:d.encode() for p,d in data.items()}

if __name__=='__main__':
    from restore import OUT,upstream,port_snapshot,source,imports
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create only the counting closure')
    args=parser.parse_args()
    lib,_=port_snapshot(upstream())
    lib.update(narrow(lib))
    for f in SHORT:
        p=OUT/f
        for m in imports(lib[f].decode()):
            if m.startswith('VOA.') and not (OUT/source(m)).exists():raise ValueError(m)
        if args.write and not p.exists():
            with p.open('xb') as dst:dst.write(lib[f])
        if p.read_bytes()!=lib[f]:raise ValueError(p)
        print(f.name,len(lib[f].splitlines()),'lines')
