"""Factor the two homogeneous-form declarations out of Li's radical proof.

All extracted declarations retain their names, types and bodies. Check the
three resulting files without importing an independent copy of any symbol.
"""
from pathlib import Path
import argparse

CORE=Path('VOA/Core')
RADICAL=CORE/'InvariantFormRadical.lean'
FORM=CORE/'GradedForm.lean'
UNITARITY=CORE/'GradedUnitarity.lean'

def split(original,ported):
    r=original[RADICAL].decode()
    g=ported[UNITARITY].decode()
    a=r.index('variable (B : InvariantForm W) in\n/-- The **level-')
    b=r.index('/-- **The degree-',a)
    intro=r[:r.index('import VOA.Core.SingularVector')]
    start=r.index('namespace VOA\n')
    stop=r.index('/-! ## Preliminaries',start)
    f=(intro+'-- Atlas 28 split from InvariantFormRadical.lean, retaining the original declarations.\n'
        +'import VOA.Core.BilinearForm\n\n'+r[start:stop]+r[a:b]+'end LiRadical\n\nend VOA\n')
    rad=(r[:a]+r[b:]).replace('import VOA.Core.SingularVector',
        '-- Atlas 28 moved gradedForm and gradedForm_apply to the following import.\n'
        'import VOA.Core.GradedForm\nimport VOA.Core.SingularVector')
    gu=g.replace('import VOA.Core.InvariantFormRadical',
        '-- Atlas 28 imports the two homogeneous form declarations separately.\n'
        'import VOA.Core.GradedForm')
    if gu==g: raise ValueError('expected original import')
    return {FORM:f.encode(),RADICAL:rad.encode(),UNITARITY:gu.encode()}

if __name__=='__main__':
    from restore import OUT, check_files, upstream, port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    check_files()
    base=upstream()
    current,_=port_snapshot(base)
    for n,data in split(base,current).items():
        path=OUT/n
        if opts.write:
            if path.exists() and path.read_bytes() not in (base.get(n),data):
                raise ValueError(f'unexpected existing changes to {n}')
            path.write_bytes(data)
        if path.read_bytes()!=data: raise ValueError(n)
        print('matched',n)
