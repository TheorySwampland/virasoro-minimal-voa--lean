"""Use the general admissible-level proof. Remove the separate 3 and 5 examples."""
from pathlib import Path
if __package__:from .jet import between
else:from jet import between

def sl(name):return Path('VOA/Examples')/('AffineSl2'+name+'.lean')
LY,H,M,F,B,A=[sl(s) for s in ('SingularLY','HarmonicNorm','BoundaryMaximalIdeal',
      'BoundarySingularFamily','BoundaryRelationBridge','AdmissiblePrimitive')]
def boundary_files(lib):
    ly,h,m,f,b,a=[lib[x].decode() for x in (LY,H,M,F,B,A)]
    d={}
    def start(s):return s[:s.index('/-!')]
    d[LY]=start(ly)+"""-- Atlas 28 retains only general zero-mode charge relations.
"""+between(ly,'open Module (End)','/-! ## §2')+'end VOA.Sl2SingLY\n'
    d[H]=start(h).replace('import VOA.Examples.AffineSl2NotSimple85',
        '-- Atlas 28 retains the arbitrary-level harmonic pairing.\n'
        'import VOA.Examples.AffineSl2Singular')+between(
        h,'namespace VOA.AffineVOA.HarmonicNorm','/-- The diagonal obtained').replace(
        'open VOA.Sl2NotSimple85\nopen VOA.WakLY\n','')+'end\nend VOA.AffineVOA.HarmonicNorm\n'
    d[M]=start(m).replace('import VOA.Examples.AffineSl2BoundaryC2PBWInstances',
        '-- Atlas 28 uses the general PBW bound without the two fixed-level examples.\n'
        'import VOA.Examples.AffineSl2BoundaryC2PBWUpper')+between(
        m,'namespace VOA\n','/-! ## Concrete `p=3`').replace(
        'open VOA.Sl2Sing85\n','').replace('open VOA.Sl2Symbol85\n','')+"""end
end AffineSl2BoundaryMaximalIdeal
end VOA
"""
    d[M]=d[M].replace("← pow_succ'_apply, hrSucc", "← Module.End.mul_apply, ← pow_succ', hrSucc")
    d[F]=f[:f.index('import VOA.Examples.AffineSl2Symbol85')]+"""-- Atlas 28 retains the full general candidate and maximal-generation
-- arguments. The two worked examples and the separate free-field route are omitted.

"""+between(f,'namespace VOA\n','/-! ## Exact scope of the Adam').replace(
        'open Sl2Sing85 Sl2Symbol Sl2Symbol85','open Sl2Symbol')+"""end
end AffineSl2BoundarySingularFamily
end VOA
"""
    d[B]=b[:b.index('/-- The first boundary algebra')].replace(
        'open Sl2Sing85 Sl2Symbol85\n','')+"""-- Atlas 28 omits the separate two fixed-level examples.
"""+b[b.index('/-- Factor the actual simple current-symbol map'):]
    d[A]=a.replace('import VOA.Examples.AffineSl2BoundarySingularFamily',
        '-- Atlas 28 makes the three general Cartan commutations explicit.\n'
        'import VOA.Examples.AffineSl2SingularLY\n'
        'import VOA.Examples.AffineSl2BoundarySingularFamily')
    return {p:s.encode() for p,s in d.items()}
