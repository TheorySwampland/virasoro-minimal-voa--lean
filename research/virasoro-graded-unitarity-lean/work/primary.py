"""Recover the weight-one and quasi-primary arguments needed on a simple affine image."""
from pathlib import Path

SOURCE=Path('VOA/Examples/AffineSl2Rigidity43.lean')
NAME=Path('Atlas28/PrimarySource.lean')

def extract(files):
    text=files[SOURCE].decode()
    start=text.index('/-- **Weight-one adjointness.**')
    end=text.index('/-! ### The canonical invariant form of',start)
    return (text[:text.index('import VOA.Examples.AffineSl2VOAInstance')] + """
-- Atlas 28 selection from """ + str(SOURCE) + """.
-- Reduced imports and a separate namespace. All six bodies are unchanged.
-- Original source at LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
import VOA.Examples.AffineSl2VOAInstance
import VOA.Core.InvariantFormRadical

set_option maxSynthPendingDepth 3
open scoped BigOperators
open Module (End)
open VOA VOA.AffineVOA VOA.AffineLie
open VOA.VertexOperatorAlgebra VOA.AffineVOA.Inst VOA.LiRadical

namespace Atlas28.PrimarySource

""" + text[start:end] + """end Atlas28.PrimarySource

#check @Atlas28.PrimarySource.weightOne_adj
#check @Atlas28.PrimarySource.L1_grading_one
#print axioms Atlas28.PrimarySource.weightOne_adj
#print axioms Atlas28.PrimarySource.L1_grading_one
#print axioms VOA.PBWTheorem.bottom_injective
#print axioms VOA.pbw
#print axioms VOA.AffineVOA.Inst.closed_vacuum_ne_zero
""").encode()

if __name__=='__main__':
    import argparse
    from restore import OUT,DRAFT,upstream
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    src=extract(upstream())
    path=OUT/NAME if (OUT/NAME).exists() else DRAFT/NAME
    if opts.write:
        with path.open('xb') as f: f.write(src)
    if src!=path.read_bytes(): raise ValueError(path)
    print('matched',path.name,len(src.splitlines()),'lines')
