"""Share the general determinant and pairing lemmas on the affine branch."""
from pathlib import Path
if __package__:from .jet import between
else:from jet import between

def ex(k):return Path('VOA/Examples')/(k+'.lean')
def matrix_files(lib):
    d={}
    for name,old,new in [
        ('AffineSl2GramDegree','VirasoroGramDegree','VirasoroDeterminantBound'),
        ('AffineSl2VermaRootFactors','VirasoroGramDivisibility','VirasoroDeterminantBound'),
        ('TwoSeriesArakawaBottom','VirasoroSingularGram','VirasoroSingularRadical')]:
        f=ex(name)
        s=lib[f].decode()
        q='import VOA.Examples.'+old+'\n'
        if s.count(q)!=1:raise ValueError(name)
        d[f]=s.replace(q,'-- Atlas 28 uses the previously checked general lemmas only.\n'
                        'import VOA.Examples.'+new+'\n')
    f=ex('VirasoroUniversalPairing')
    v=lib[f].decode()
    d[f]=v[:v.index('import VOA.')]+"""-- Atlas 28 keeps the three dual-number vacuum pairing declarations.
-- The Virasoro deformation application is independent of the affine proof.
import VOA.Core.BilinearForm
import VOA.Core.DeformationCentralModes

"""+between(v,'namespace VOA.VirDeformModes.NormalOrdering','/-- A normalized creation word')+"""end VOA.VirDeformModes.NormalOrdering
"""
    f=ex('AffineSl2GeneralPairing')
    t=lib[ex('VirasoroRigidityTangent')].decode()
    a=lib[f].decode()
    i=a.index('/-!')
    d[f]=a[:i]+"""-- Atlas 28 includes Popov's aeval_dual from VirasoroRigidityTangent.
namespace VOA.VirRigidTangent
open Polynomial TrivSqZeroExt

"""+between(t,'/-- Evaluate a polynomial on a scalar','/-- At a simple root,')+"""end VOA.VirRigidTangent

"""+a[i:]
    return {f:s.encode() for f,s in d.items()}
