"""Optional source cuts for the same Solution, following the checked 4.37 port.

All changes are derived in memory. The full baseline and the release snapshot
remain available. Each cut needs validation at its own original call site.
"""
from pathlib import Path
import json

if __package__:
    from .partition import split
    from .levels import split_levels
    from .arrangement import split_arrangement
    from .jet import split_jet,slice_only
    from .character import divide
    from .count import narrow as narrow_count
    from .verma import divide_verma
    from .kac import kac_files
    from .lower import lower_files
    from .socle import socle_files
    from .filtration import filtration_files
    from .boundary import boundary_files
    from .tensor import tensor_files
    from .matrix import matrix_files
    from .squeeze import squeeze_files
    from .compat import local_changes
else:
    from partition import split
    from levels import split_levels
    from arrangement import split_arrangement
    from jet import split_jet,slice_only
    from character import divide
    from count import narrow as narrow_count
    from verma import divide_verma
    from kac import kac_files
    from lower import lower_files
    from socle import socle_files
    from filtration import filtration_files
    from boundary import boundary_files
    from tensor import tensor_files
    from matrix import matrix_files
    from squeeze import squeeze_files
    from compat import local_changes

VOA=Path('VOA')
EXAMPLES=VOA/'Examples'
SELF=EXAMPLES/'VirasoroSelfDual.lean'
ARITH=EXAMPLES/'VirasoroLengthTwoArithmetic.lean'
MAIN=EXAMPLES/'AffineSl2BoundaryMainTheorems.lean'
MAXIMAL=EXAMPLES/'AffineSl2BoundaryMaximalIdeal.lean'
INPUTS=VOA/'Classification/COne/Inputs.lean'

def replace_once(text,old,new):
    if text.count(old)!=1: raise ValueError('unexpected source at '+old)
    return text.replace(old,new,1)

def arithmetic(src):
    return replace_once(src,'import Mathlib\n',"""-- Atlas 28 replaces the Mathlib umbrella with the imports used below.
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
""")

def direct(files):
    table=json.loads(Path(__file__).with_name('direct.json').read_text())
    changed={}
    for name,mods in table.items():
        p=Path(name)
        src=files[p].decode()
        i=src.index('import ')
        extra='-- Atlas 28 adds direct imports after narrowing the Mathlib dependency.\n'
        extra+=''.join('import '+n+'\n' for n in mods)
        changed[p]=(src[:i]+extra+src[i:]).encode()
    return changed

def selfdual(src):
    # Same cut as trim.py, now also checked when restoring a short source tree.
    return (src[:src.index('import VOA.Modules.StronglyRational')] +
        '\n-- Modified for Atlas 28. Only the grading and quasi-primary lemmas are required\n'
        '-- here. The separate SelfDual instance and its StronglyRational import are omitted.\n\n'
        + src[src.index('namespace VOA\n'):src.index('/-- **`L(c,0)` is self-dual')]
        + 'end VirSimple\n\nend VOA\n')

def character(src):
    # Keep the actual coefficient inequalities and the two character identities.
    # The second namespace only packages Poisson structure results.
    part=src[:src.index('namespace VOA.AffineSl2BoundaryClassicalFreeness')]
    return replace_once(part,'import VOA.Examples.AffineSl2BoundaryClassicalFreeness',
        '-- Atlas 28 retains the boundary character namespace and its proofs.\n'
        '-- The separate Poisson equivalence and its import are omitted.\n'
        'import VOA.Examples.AffineSl2BoundaryVacuumCharacter').rstrip()+'\n'

def currents(src):
    src=replace_once(src,'import VOA.Modules.ZhuPolynomialSimplicity',
        '-- Atlas 28 uses a direct least-grade proof for positive current modes.\n'
        'import Atlas28.Bottom')
    a=src.index('/-- Positive energy already supplies')
    b=src.index('theorem exists_positiveCurrentSingular_of_currentStable',a)
    c=src.index('  have hI : QW.IsIdeal Q',b)
    d=src.index('  have hstate :',c)
    e=src.index('  have hz := mode_lowering_vanish N',d)
    f=src.index('/-- Horizontal raising local nilpotence upgrades',e)
    # Keep the *entire* theorem signature, the original quotient abbreviation
    # and the original weight-one proof. Only its derivation changes.
    return (src[:a]+
        '/-- The least occupied grade is killed by every strictly positive current mode. -/\n'+
        src[b:c]+
        '  refine Atlas28.current_bottom QW Q\n'
        '    (singularQuotientCurrentStable_isGraded k hk s Q hcur) hne\n'
        '    (fun a : Fin 3 => (idealGen (W k hk) s).mkQ (currentState k a)) ?_ hcur\n'
        '  intro a\n'+src[d:e]+'  exact hstate\n\n'+src[f:])

def vir_input(src):
    header=src[:src.index('import VOA.Classification.COne.Statement')]
    context=src[src.index('open Complex Finset Module'):src.index('/-! ## Shared vocabulary')]
    series=src[src.index('/-- The graded dimension of a VOA'):src.index('/-! ## Modular data of a VOA')]
    vir=src[src.index('/-- **I-Virasoro.**'):src.index('/-- **I-Tannakian.**')]
    return (header+
        '-- Atlas 28 retains the three Virasoro definitions verbatim.\n'
        '-- No c=1 classification or modular-data assumptions are introduced.\n'
        'import VOA.Core.VertexOperatorAlgebra\n'
        'import VOA.Classification.COne.WeightPositivity\n\n'
        +context+series+vir+'end VOA.Classification.COne\n')

def adapt(original,ported,out):
    files=ported.copy()
    files.update(split(original,ported))
    files.update(direct(ported))
    files.update(split_levels(ported))
    files.update(split_arrangement(ported))
    files.update(split_jet(ported))
    files.update(slice_only(ported))
    files.update(divide(ported))
    files.update(narrow_count(ported))
    files.update(divide_verma(ported))
    files.update(kac_files(ported))
    files.update(lower_files(ported))
    files.update(socle_files(files))
    files.update(filtration_files(ported))
    for path,change in [(SELF,selfdual),(ARITH,arithmetic),(MAIN,character),(MAXIMAL,currents),(INPUTS,vir_input)]:
        files[path]=change(ported[path].decode()).encode()
    files.update(boundary_files(files))
    files.update(tensor_files(ported))
    files.update(matrix_files(files))
    files.update(squeeze_files(files))
    files.update(local_changes(files))
    for file in (out/'VOA').rglob('*.lean'):
        path=file.relative_to(out)
        if files[path]!=file.read_bytes(): raise ValueError(f'short source differs: {path}')
    return files

NOTICE="""
This snapshot uses the Atlas 28 reduced dependency graph. VirasoroSelfDual
and the two homogeneous-form declarations use the short tree described above.
The numeric declarations from AffineSl2BoundarySingularFamily are in
AffineSl2BoundaryLevel and imported by both the family and TwoSeriesLevels.
TwoSeriesArrangementGen contains the two arrangement definitions from
TwoSeriesJetPoincareArr and TwoSeriesArrangementSym and omits the
separate index-two example. TwoSeriesGenInclPolynomial contains the
polynomial proof from TwoSeriesGenIncl under its original namespace.
TwoSeriesJetGrading collects the pure polynomial declarations used by the
Poincaré proof, with their original statements and proofs. The index-two
application and the transfers conditional on the narrower Poincaré
statement are omitted. The uniform slice argument uses the charge part
of TwoSeriesArakawaBottom and the original maximal-ideal proof.
VirasoroSingularRadical holds the six initial radical statements of
VirasoroSingularGram. The slice argument uses only the radical part.
TwoSeriesCharacterAGFormal and TwoSeriesSocleCountIdentity hold the pure
coefficient and word-count arguments moved from the transfer. Their
source declarations and proofs are unchanged.
The strictness argument imports AffineSl2BoundaryVacuumCharacter directly. The
AffineSl2BoundaryMaximalIdeal existence proof uses Atlas28.Bottom in place
of the Zhu-module construction. The latter argument adapts the least-grade
selection in Fedor K. Popov's ZhuPolynomialSimplicity under Apache-2.0.
The Verma and Kac argument uses the original screening proof and the
general Feigin–Fuchs calculation without the classification at c=1.
The separate Lee–Yang applications are omitted. The uniform argument
compares the orders of the two determinant factors at every index.
The current and tensor branches retain the general affine and BRST
identities, removing modularity and lattice applications. The strictness
comparison needs only the coefficient upper bound on the affine character.
"""
