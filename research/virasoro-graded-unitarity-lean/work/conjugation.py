"""Recover the real-level compact conjugation from the upstream universal proof.

Two unmodified upstream imports suffice alongside previously checked modules.
All three proof selections are copied verbatim with a single fresh namespace.
"""
from pathlib import Path

NAME=Path('Atlas28/ConjugationSource.lean')
EX=Path('VOA/Examples')
IMPORTS=[EX/(m+'.lean') for m in ['AffineSl2VacuumEvaluation','AffineSl2CurrentRealization']]

def extract(files):
    def part(stem,start,end):
        f=EX/(stem+'.lean')
        s=files[f].decode()
        a=s.index(start)
        b=s.index(end,a)
        return '-- From '+str(f)+'\n'+s[a:b]
    return ("""/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license as described in VOA/LICENSE.
Authors: Fedor K. Popov

Selection of three parts of LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
The namespace and imports have changed. The abbreviation universal expands
to its original definition. The selected proofs have their original text.
An explicit local simp lemma evaluates the zero distribution.
-/
import VOA.Core.RealStructure
import VOA.Examples.AffineSl2VOAInstance
import VOA.Examples.AffineSl2CurrentRealization

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace Atlas28.ConjugationSource
open VOA VOA.AffineVOA VOA.AffineVOA.Inst VOA.AffineLie
open Module (End)

@[local simp] private theorem zero_dist (k : ℂ) (j : ℤ) :
    (0 : FormalDist (End ℂ (WakModule k))) j = (0 : End ℂ (WakModule k)) := rfl

abbrev universal (k : ℂ) (hk : k + 2 ≠ 0) := affineSl2VOA_closed k hk

"""+part('AffineSl2VermaDual','/-- Chevalley colour reversal exchanges','/-- Actual opposite-mode transpose')+
      part('AffineSl2VacuumChevalley','/-- The finite Chevalley involution','/-- The Chevalley map commutes with the actual degree operator')+
      part('AffineSl2BelowCriticalRealStructure','/-! ## The conjugate vacuum module','/-- The constructed real structure is compact.')+
      """end Atlas28.ConjugationSource

#check @Atlas28.ConjugationSource.compactRealStructure
#check @Atlas28.ConjugationSource.compactRho_J
#print axioms VOA.AffineVOA.VacuumCurrentRealization.eval_J
#print axioms VOA.AffineVOA.AffineCurrentData.toVacuumCurrentRealization
#print axioms Atlas28.ConjugationSource.vacuumChevalley_current
#print axioms Atlas28.ConjugationSource.compactRho_J
#print axioms Atlas28.ConjugationSource.compactRho_compactRho
#print axioms Atlas28.ConjugationSource.compactRealStructure
""").encode()

if __name__=='__main__':
    import argparse
    from restore import OUT,DRAFT,upstream,port_snapshot,imports,source
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create the source files without overwrites')
    opts=parser.parse_args()
    base=upstream()
    port,_=port_snapshot(base)
    data=extract(base)
    if data!=extract(port): raise ValueError('edited source in fork')
    paths={OUT/f:base[f] for f in IMPORTS}
    for f in IMPORTS:
        assert base[f]==port[f]
        for dep in imports(base[f].decode()):
            if dep.startswith('VOA.') and source(dep) not in IMPORTS:
                if (OUT/source(dep)).read_bytes()!=port[source(dep)]: raise ValueError(dep)
    paths[OUT/NAME if (OUT/NAME).exists() else DRAFT/NAME]=data
    for p,d in paths.items():
        if opts.write and not p.exists():
            with p.open('xb') as dst:dst.write(d)
        if p.read_bytes()!=d: raise ValueError(p)
        print(p.name,len(d.splitlines()),'lines')
