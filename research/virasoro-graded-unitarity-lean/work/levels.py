"""Separate boundary arithmetic from the actual singular vector construction."""
from pathlib import Path

EX=Path('VOA/Examples')
FAMILY=EX/'AffineSl2BoundarySingularFamily.lean'
LEVEL=EX/'AffineSl2BoundaryLevel.lean'
SERIES=EX/'TwoSeriesLevels.lean'

def split_levels(lib):
    text=lib[FAMILY].decode()
    a=text.index('/-! ## Boundary arithmetic')
    b=text.index('/-! ### Adamović--Milas parameter conversion',a)
    intro=text[:text.index('import VOA.')]
    data=intro+"""-- Atlas 28 moves the following arithmetic from AffineSl2BoundarySingularFamily.
-- The declarations, proofs and namespace are unchanged.
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VOA.AffineSl2BoundarySingularFamily
noncomputable section

"""+text[a:b]+"end\nend VOA.AffineSl2BoundarySingularFamily\n"
    family=text[:a]+text[b:]
    family=family.replace('import VOA.Examples.AffineSl2BoundaryMaximalIdeal',
        '-- Atlas 28 moves the boundary arithmetic to the following import.\n'
        'import VOA.Examples.AffineSl2BoundaryLevel\nimport VOA.Examples.AffineSl2BoundaryMaximalIdeal',1)
    series=lib[SERIES].decode()
    new=series.replace('import VOA.Examples.AffineSl2BoundarySingularFamily',
        '-- Atlas 28 imports only the unchanged arithmetic declarations from the family.\n'
        'import Mathlib.Tactic.LinearCombination\nimport VOA.Examples.AffineSl2BoundaryLevel',1)
    if new==series or 'import VOA.Examples.AffineSl2BoundaryLevel' not in family:
        raise ValueError('unexpected level source')
    return {LEVEL:data.encode(),SERIES:new.encode(),FAMILY:family.encode()}

if __name__=='__main__':
    import argparse
    from restore import OUT,upstream,port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create just the two arithmetic modules')
    opts=parser.parse_args()
    base=upstream()
    port,_=port_snapshot(base)
    files=split_levels(port)
    if files!=split_levels(base): raise ValueError('a port change needs review')
    for n in (LEVEL,SERIES):
        p=OUT/n
        if opts.write and not p.exists():
            with p.open('xb') as f: f.write(files[n])
        if p.read_bytes()!=files[n]: raise ValueError(p)
        print(n.name,len(files[n].splitlines()),'lines')
