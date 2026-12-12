"""Recover the polynomial-only part of both uses of TwoSeriesGenIncl.

All retained declarations are byte-for-byte upstream text. The reduced
root and the polynomial entry share module identities and proofs.
"""
from pathlib import Path
E=Path('VOA/Examples')
def file(s):return E/('TwoSeries'+s+'.lean')
VDM,LEX,ARR,SYM,GEN,INC,POLY=[file(s) for s in (
    'JetPoincareVdm','GenInclLex','JetPoincareArr','ArrangementSym',
    'ArrangementGen','GenIncl','GenInclPolynomial')]
SHORT=[VDM,LEX,GEN,POLY]

def split_arrangement(lib):
    a,s,g,i=(lib[f].decode() for f in (ARR,SYM,GEN,INC))
    def section(text,start,stop):
        head,second=text.split(start)
        mid,tail=second.split(stop,1)
        return start+mid,head+stop+tail
    diagonal,a=section(a,'/-! ### Diagonals -/','/-! ### Coefficients of a collapse')
    sym,s=section(s,'/-- **The narrowed arrangement inclusion**','/-- The narrowed input holds for')
    body,endpoint=section(i,'namespace VOA.TwoSeries.GenIncl\n','namespace VOA.TwoSeries.JetPoincareTwo\n')
    header=i[:i.index('import VOA.')]
    if not all(x.startswith(header) for x in (a,s,g)): raise ValueError('different author or license')
    polynomial=header+"""-- Atlas 28 separates this polynomial proof from the coset application.
import VOA.Examples.TwoSeriesArrangementGen
import VOA.Examples.TwoSeriesGenInclLex

"""+body.rstrip()+"\n"
    gen=header+"""-- Atlas 28 groups the diagonal and inclusion definitions with the generators.
-- Source files are TwoSeriesJetPoincareArr, TwoSeriesArrangementSym and
-- TwoSeriesArrangementGen. The separate example at index two is omitted.
import VOA.Examples.TwoSeriesJetPoincareVdm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace VOA.TwoSeries.JetPoincareArr
open MvPolynomial Finset JetPoincareVdm
noncomputable section
variable {k : ℕ}

"""+diagonal+"""end
end VOA.TwoSeries.JetPoincareArr

namespace VOA.TwoSeries.ArrangementSym
open MvPolynomial Finset JetPoincareVdm JetPoincareArr
noncomputable section

"""+sym+"""end
end VOA.TwoSeries.ArrangementSym

"""+g[g.index('namespace VOA.TwoSeries.ArrangementGen\n'):g.index('/-! ### `n = 2`: the generation')]+"""end

end VOA.TwoSeries.ArrangementGen
"""
    a=a.replace('import VOA.Examples.TwoSeriesJetPoincareTwo\n',
        '-- Atlas 28 moves the diagonal definitions to TwoSeriesArrangementGen.\n'
        'import VOA.Examples.TwoSeriesArrangementGen\nimport VOA.Examples.TwoSeriesJetPoincareTwo\n',1)
    s=s.replace('import VOA.Examples.TwoSeriesJetPoincareTwoEndpoint\n',
        '-- Atlas 28 moves the symmetric inclusion definition and implication to TwoSeriesArrangementGen.\n'
        'import VOA.Examples.TwoSeriesJetPoincareTwoEndpoint\n',1)
    endpoint=endpoint.replace('import VOA.Examples.TwoSeriesArrangementGen\nimport VOA.Examples.TwoSeriesGenInclLex',
        '-- Atlas 28 moves the polynomial proofs to the second import.\n'
        'import VOA.Examples.TwoSeriesArrangementSym\nimport VOA.Examples.TwoSeriesGenInclPolynomial',1)
    if 'import VOA.Examples.TwoSeriesGenInclPolynomial' not in endpoint: raise ValueError(INC)
    return {f:v.encode() for f,v in [(ARR,a),(SYM,s),(GEN,gen),(INC,endpoint),(POLY,polynomial)]}

if __name__=='__main__':
    import argparse
    from restore import OUT,upstream,port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create only the four shared polynomial modules')
    opts=parser.parse_args()
    base=upstream()
    port,_=port_snapshot(base)
    pieces=split_arrangement(port)
    if pieces!=split_arrangement(base): raise ValueError('a port change needs review')
    for n in SHORT:
        p=OUT/n
        data=pieces.get(n,port.get(n))
        if opts.write and not p.exists():
            with p.open('xb') as f:f.write(data)
        if p.read_bytes()!=data:raise ValueError(p)
        print(n.name,len(data.splitlines()),'lines')
