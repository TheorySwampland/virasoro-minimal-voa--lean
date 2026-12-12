"""Recover the all-slot jet argument without the BRST dependencies.

Shared polynomial declarations are moved, preserving their namespace and
text. The remaining files import the same declarations when restoring the
reduced transfer. No precompiled Lean library is used by this script.
"""
from pathlib import Path
if __package__:from .arrangement import file,ARR,split_arrangement
else:from arrangement import file,ARR,split_arrangement
RING,GRADING,DUAL,TWO=[file(i) for i in ('JetRing','JetGrading','JetPoincareDual','JetPoincareTwo')]
SHORT=[RING,GRADING,DUAL,TWO,ARR]

def between(text,start,until):
    a=text.index(start)
    b=text.index(until,a)
    return text[a:b]

def ring(text):
    if text.count('import Mathlib\n')!=1: raise ValueError('jet ring dependency')
    return text.replace('import Mathlib\n','''-- Atlas 28 uses the direct dependencies of these definitions.
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
''')

def split_jet(lib):
    files={RING:ring(lib[RING].decode())}
    def move(stem,start,until):
        f=file(stem)
        if f not in files:
            s=lib[f].decode()
            if 'Copyright (c) 2026 Fedor K. Popov.' not in s: raise ValueError(f)
            x=s.index('import VOA.')
            files[f]=s[:x]+'-- Atlas 28 moves shared jet declarations into the following import.\nimport VOA.Examples.TwoSeriesJetGrading\n'+s[x:]
        s=files[f]
        part=between(s,start,until)
        if s.count(part)!=1: raise ValueError(f)
        files[f]=s.replace(part,'')
        return '-- From '+f.name+'\n'+part
    header=files[RING].split('-- Atlas 28')[0]
    files[GRADING]=header+"""-- Atlas 28 regroups declarations from the files named below.
-- Every declaration keeps its original namespace, signature and proof.
import VOA.Examples.TwoSeriesJetRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VOA.TwoSeries.StrictModel
open MvPolynomial
noncomputable section
section Line
variable (R : Type) [CommRing R] [Algebra ℂ R]

"""+move('MembershipLine','/-- The `ℂ`-span of the products','variable {R} in\ntheorem one_mem_tMonW')+"""end Line
section Box
variable {R : Type} [CommRing R] [Algebra ℂ R]

"""+move('MembershipEndpoint','/-- The span of the products `t_', 'theorem boxW_le_tMonW')+"""end Box

namespace InclLow

"""+move('InclLow','theorem boxW_map','theorem cut_tMonW_le_V')+move('InclLow','theorem cut_tMonW_le_boxW','/-- Homogeneity: scaling')+"""end InclLow

namespace LiftDegN

"""+move('LiftDegN','/-- The weight `T_m ↦ m + 1`','theorem pw_tDeg')+"""end LiftDegN

namespace HighJet
open InclLow LiftDegN

"""+move('HighJet','/-- The jet `(Tⁿ)_j`.','/-! ### Weighted homogeneity')+move('HighJet','/-! ### `T`-monomial spans','/-- A polynomial homogeneous of degree')+move('HighJet','/-- A `T`-polynomial in `T_0','theorem mem_of_natCast_mul_mem')+move('HighJet','/-- **The jet-ideal Poincaré lemma**','/-- **`N = 0`**')+"""end HighJet

namespace HighDegSucc
open LiftDegN

"""+move('HighDegSucc','theorem eq_zero_of_wt_lt','theorem mem_jetIdealT_one')+"""end HighDegSucc
end
end VOA.TwoSeries.StrictModel
"""
    d=lib[DUAL].decode()
    d=d[:d.index('import VOA.')]+"""-- Atlas 28 keeps the general polarization and coefficient identities.
-- The special calculation of the index-two orthogonality is omitted.
import VOA.Examples.TwoSeriesJetPoincareVdm
import VOA.Examples.TwoSeriesJetGrading

"""+d[d.index('namespace VOA.TwoSeries.JetPoincareDual'):]
    d=d.replace(between(d,'/-! ### The key orthogonality','/-! ### The polarization'),'')
    d=d.replace(between(d,'/-! ### Orthogonality to the jet','/-! ### `pol` on monomials'),'')
    files[DUAL]=d
    t=lib[TWO].decode()
    files[TWO]=t[:t.index('import VOA.')]+"""-- Atlas 28 retains just the general exponent and box lemmas.
import VOA.Examples.TwoSeriesJetPoincareDual
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

"""+between(t,'namespace VOA.TwoSeries.JetPoincareTwo','/-! ### The main theorem')+"""end
end VOA.TwoSeries.JetPoincareTwo
"""
    a=split_arrangement(lib)[ARR].decode()
    files[ARR]=a[:a.index('/-!\n')]+"""-- Atlas 28 retains the full argument for arbitrary indices and slots.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace

"""+between(a,'namespace VOA.TwoSeries.JetPoincareArr','/-- The core input of the endpoint')+"""end
end VOA.TwoSeries.JetPoincareArr
"""
    # The uniform proof uses HighReduce directly at every positive degree.
    # LiftDegN's shared definitions have already moved into JetGrading.
    h=file('HighJet')
    files[h]=files[h].replace('import VOA.Examples.TwoSeriesLiftDegN',
        '-- Atlas 28 uses only the general jet shift calculus.\n'
        'import VOA.Examples.TwoSeriesTailWitt').replace('open InclLow SingTailDiag LiftDegN TailWitt',
        'open InclLow LiftDegN TailWitt')
    return {f:s.encode() for f,s in files.items()}

if __name__=='__main__':
    import argparse
    from restore import OUT,upstream,port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create the five pure jet modules')
    args=parser.parse_args()
    port,_=port_snapshot(upstream())
    files=split_jet(port)
    for f in SHORT:
        p=OUT/f
        if args.write and not p.exists():
            with p.open('xb') as dst:dst.write(files[f])
        if p.read_bytes()!=files[f]:raise ValueError(p)
        print(f.name,len(files[f].splitlines()),'lines')

def slice_only(lib):
    """Remove applications of the conditional core-T0 transfer.

    The reduced solution uses the actual spectrum and its stronger
    all-slot polynomial input directly. The slice map and its proofs
    are retained until the unconditional maximal-ideal result.
    """
    out={}
    for name,last in [('DSSlice','twoSeries_gradedUnitary_of_dsSlice'),
                      ('SliceMap','twoSeries_gradedUnitary_of_sliceArakawa'),
                      ('ArakawaUnconditional','twoSeries_gradedUnitary_of_affine')]:
        f=file(name)
        s=lib[f].decode()
        n=s.index('theorem '+last+' (')
        start=s.rindex('/--',0,n)
        end=s.index('\nend\n',n)
        s=s[:start].rstrip()+'\n\n-- Atlas 28 uses the socle transfer directly. The extra application is omitted.\n'+s[end:]
        if name=='DSSlice':
            s=s.replace('import VOA.Examples.TwoSeriesPoincareZero',
                        '-- Atlas 28 uses the slice without the separate low-degree transfer.')
        out[f]=s.encode()
    # The application via a previously assumed maximal generator is
    # unnecessary in the proof of the unconditional slice theorem.
    f=file('ArakawaBottom')
    s=lib[f].decode()
    out[f]=(s[:s.index('/-!\n')]+
        '-- Atlas 28 retains the charge calculations used by the unconditional argument.\n'+
        between(s,'namespace VOA.TwoSeries.SliceMap','/-! ## §1')+
        between(s,'/-! ## §3','/-- A charge eigenvector has a single graded slice component.')+
        between(s,'/-- The two-series central charge is the Drinfeld','theorem twoSeries_kA_ne_zero')+
        'end\n\nend VOA.TwoSeries.SliceMap\n').encode()
    f=file('ArakawaPositive')
    out[f]=lib[f].replace(b'import VOA.Examples.TwoSeriesArakawaEndpoint',
        b'-- Atlas 28 bypasses the conditional maximal-generator transfer.\n'
        b'import VOA.Examples.TwoSeriesArakawaClosure')
    return out
