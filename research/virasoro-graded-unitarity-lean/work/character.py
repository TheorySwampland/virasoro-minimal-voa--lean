"""Recover the boundary jet relations and the Gordon spanning bound.

The radical argument in VirasoroSingularGram precedes the determinant
calculation logically. This split lets it share the existing quotient cache.
The downstream determinant argument is still present in the full transfer.
"""
from pathlib import Path
E=Path('VOA/Examples')
def ex(s):return E/(s+'.lean')
GRAM=ex('VirasoroSingularGram')
RAD=ex('VirasoroSingularRadical')
REC=ex('VirasoroBSARecursion')
END=ex('TwoSeriesCharacterEndpoint')
NV=ex('VirasoroBSANonvanishing')
SHORT=[RAD,REC,ex('LeeYangCharacterSorting'),ex('LeeYangCharacterSpanning'),
       ex('TwoSeriesCharacterLeading'),ex('TwoSeriesCharacterSpanning'),
       ex('TwoSeriesCharacterReduction'),END,ex('TwoSeriesCharacterAGCombinatorics')]

def divide(lib):
    data=lib[GRAM].decode()
    p=data.index('namespace VOA.VirDeformModes.NormalOrdering')
    a=data.index('/-- Killing L₁ and L₂')
    b=data.index('/-- Every Virasoro-word descendant')
    r=data[:data.index('import VOA.')]+'''-- Atlas 28 separates the radical proof from the determinant argument.
-- The six statements and their proofs below are verbatim.
import VOA.Examples.VirasoroQuotientForm
import VOA.Examples.LeeYangSingular

'''+data[p:b]+'end VOA.VirDeformModes.NormalOrdering\n'
    g=(data[:a]+data[b:]).replace('import VOA.Examples.VirasoroGramDivisibility',
        '-- Atlas 28 moves the radical lemmas to the following import.\n'
        'import VOA.Examples.VirasoroSingularRadical\nimport VOA.Examples.VirasoroGramDivisibility',1)
    result={RAD:r.encode(),GRAM:g.encode()}
    for f in (REC,END):
        if lib[f].count(b'import VOA.Examples.VirasoroSingularGram')!=1:raise ValueError(f)
        result[f]=lib[f].replace(b'import VOA.Examples.VirasoroSingularGram',
            b'-- Atlas 28 uses only the radical lemmas.\nimport VOA.Examples.VirasoroSingularRadical')
    result[REC]=result[REC].replace(b'import VOA.Examples.VirasoroSingularRadical',
        b'import VOA.Examples.VirasoroSingularRadical\nimport VOA.Examples.VirasoroPartitionBasis')
    span=ex('TwoSeriesCharacterSpanning')
    result[span]=lib[span].replace(b'import VOA.Examples.TwoSeriesCharacterLeading',
        b'-- Atlas 28 restores the direct GetD dependency.\n'
        b'import Mathlib.Data.List.GetD\nimport VOA.Examples.TwoSeriesCharacterLeading')
    result[NV]=lib[NV].replace(b'import VOA.Examples.VirasoroBSARecursion',
        b'-- Atlas 28 imports the determinant lemmas separately.\n'
        b'import VOA.Examples.VirasoroSingularGram\nimport VOA.Examples.VirasoroBSARecursion')
    return result

if __name__=='__main__':
    import argparse
    from restore import OUT,upstream,port_snapshot,source,imports
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create only the shared short character sources')
    args=parser.parse_args()
    base=upstream()
    port,_=port_snapshot(base)
    port.update(divide(port))
    checked=set()
    for f in SHORT:
        p=OUT/f
        for m in imports(port[f].decode()):
            if m.startswith('VOA.') and source(m) not in checked and not (OUT/source(m)).exists():raise ValueError(m)
        if args.write and not p.exists():
            with p.open('xb') as dst:dst.write(port[f])
        if p.read_bytes()!=port[f]:raise ValueError(p)
        print(f.name,len(port[f].splitlines()),'lines')
        checked.add(f)
