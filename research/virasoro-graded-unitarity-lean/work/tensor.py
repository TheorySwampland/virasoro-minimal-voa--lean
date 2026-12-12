"""Keep the general tensor grading and support proofs used by the BRST complex."""
from pathlib import Path
if __package__:from .jet import between
else:from jet import between

MOR=Path('VOA/Examples/DSMorphismSl2.lean')

def tensor_files(lib):
    s=lib[MOR].decode()
    d=s[:s.index('import VOA.Core.SimpleImage')]+"""-- Atlas 28 retains the tensor, support and parity statements.
-- The morphism to the triplet-lattice example is not used here.
import VOA.Examples.DSReductionSl2

namespace VOA.DSMor
open scoped TensorProduct
open Module (End)

"""+between(s,'section TensorGrading\n','end TensorGrading')+"""end TensorGrading

"""+between(s,'section UnitEmbed\n','/-- The convolution sum collapses')+between(
        s,'/-- **The unit embedding is injective**','/-! ### The Drinfeld–Sokolov instance')+between(
        s,'section Finrank\n','/-- The convolution bigrading of the Drinfeld')+between(
        s,'/-- Everything in a purely even','/-- The weight-preserving half')+'end VOA.DSMor\n'
    return {MOR:d.encode()}
