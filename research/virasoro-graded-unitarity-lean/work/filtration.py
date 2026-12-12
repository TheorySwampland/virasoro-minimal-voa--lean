"""The Li filtration and subalgebras without the modular-invariance branch.

Move the two mode identities and the projection formula verbatim. The
proofs use the module Jacobi identity and the internal direct sum.
"""
from pathlib import Path
if __package__:from .jet import between
else:from jet import between

def mod(name):return Path('VOA/Modularity')/(name+'.lean')
TW,LI,PR,AD=[mod(n) for n in ('Twisted','LiFiltration','BuhlSpanningProof','BuhlSpanningData')]

def filtration_files(lib):
    tw,li,pr,ad,z,a,g=[lib[f].decode() for f in (TW,LI,PR,AD,mod('ZhuRecursionProof'),
                                                  mod('ZhuAssembly'),mod('GrowthBound'))]
    def head(s):return s[:s.index('import VOA.')]
    d={}
    d[TW]=head(tw)+"""-- Atlas 28 keeps the VOASubalgebra construction through toVOA.
import VOA.Modules.FiniteGenerationProof

"""+between(tw,'namespace VOA\n','/-! ## The orbifold')+'end VOA\n'
    d[LI]=head(li)+"""-- Atlas 28 includes the module mode_commutator from ZhuRecursionProof
-- and mode_iterate from ZhuAssembly. Neither needs modular invariance.
import VOA.Modules.ZeroModeMult
import VOA.Modules.FiniteGenerationProof
import Mathlib.Tactic.LinearCombination

"""+between(li,'namespace VOA\n','/-! ## A generic')+"""section
variable {W : VertexOperatorAlgebra 𝒱} {M : Type v} [AddCommGroup M] [Module ℂ M]

"""+between(z,'/-- **The module commutator (Borcherds)','\n/-! ##')+between(
        a,'/-- **The module iterate formula','\nend\n')+'\nend\n\n'+li[li.index('/-! ## A generic'):]
    d[PR]=head(pr)+"""-- Atlas 28 moves internalProjTo_eq_zero_of_ne' from GrowthBound.
-- The fixed-weight projection lemmas are the only ones used downstream.
import VOA.Modularity.OrderedSpan

"""+between(pr,'namespace VOA\n','noncomputable def wProj').split('/-!')[0].split('/--')[0]+between(
        g,'/-- The projection onto `M_β` kills','/-- Graded spanning')+between(
        pr,'noncomputable def wProj','/-! ## The downward induction')+'end VOA\n'
    d[AD]=head(ad)+"""-- Atlas 28 only needs the adjoint vacuum generation argument.
import VOA.Modularity.BuhlSpanningProof

"""+between(ad,'namespace VOA\n','/-! ## The constructor')+between(
        ad,'section Adjoint\n','/-- The adjoint module has conformal weight')+"""end Adjoint
end VOA
"""
    f=Path('VOA/Core/ScreeningKernel.lean')
    s=lib[f].decode()
    d[f]=s[:s.index('end Screening\n\nnamespace VertexOperatorAlgebra')]+"""end Screening

-- Atlas 28 omits the final application to inner automorphisms.
end VOA
"""
    return {p:s.encode() for p,s in d.items()}
