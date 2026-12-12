"""Select the general Kac determinant argument needed by the character bound.

The source constructs roots by the screening functional and uses density
for collisions. The separate small-label and rigidity applications are
not premises of this argument. The complete version stays in the snapshot.
"""
if __package__:
    from .character import ex
    from .jet import between
else:
    from character import ex
    from jet import between

def v(s):return ex('Virasoro'+s)
DET=v('DeterminantBound')
ROOT=v('ScreeningKacRoots')
G,D,V,H=[v(s) for s in ['GramDegree','GramDivisibility','VermaGramDegree','VermaSingularEmbedding']]
PRODUCT,SMALL,COEFF,TRANS,BOOT=[v('Kac'+s) for s in ['Product','SmallLabels','VacuumCoefficient',
                                                       'SingularTransfer','RootBootstrap']]

def kac_files(lib):
    def read(f):return lib[f].decode()
    def header(s):return s[:s.index('import VOA.')]
    def insert(text,imports):
        i=text.index('import ')
        return text[:i]+'-- Atlas 28 makes the following dependencies explicit.\n'+imports+'\n'+text[i:]
    g,d=read(G),read(D)
    degree=between(g,'/-- With separate degree bounds','/-- The matrix of coefficients at each')
    div=between(d,'/-- Each row vanishing','/-- The actual vacuum partition determinant')
    data={DET:header(g)+"""-- Atlas 28 moves general matrix statements from VirasoroGramDegree
-- and VirasoroGramDivisibility. The proofs and names are unchanged.
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace VOA.VirDeformModes.NormalOrdering
open Polynomial

"""+degree+div+"""end VOA.VirDeformModes.NormalOrdering
"""}
    for f,s,t in [(G,g,degree),(D,d,div)]:
        data[f]=insert(s.replace(t,''),'import VOA.Examples.VirasoroDeterminantBound')
    for f,old in [(V,'VirasoroGramDegree'),(H,'VirasoroGramDivisibility')]:
        data[f]=read(f).replace('import VOA.Examples.'+old,
            '-- Atlas 28 requires only the general determinant lemmas.\n'
            'import VOA.Examples.VirasoroDeterminantBound')
    leading=v('VermaGramLeading')
    data[leading]=read(leading).split('/-- The sum of actual Gram nullities')[0]+(
        '-- Atlas 28 omits the separate upper bound on the sum of nullities.\n'+
        'end VOA.InverseDS.VirasoroVerma\n')
    # Only the scalar Kac weight is used in the all-label determinant.
    p=read(PRODUCT)
    weight=between(read(v('FusionLabelRoots')),'/-- The standard two-label highest-weight expression',
                   '/-- A gauge exponent')
    p=p.replace('import VOA.Examples.VirasoroFusionLabelRoots',
            '-- Atlas 28 retains the Kac weight definition from VirasoroFusionLabelRoots.\n'
            'import VOA.Examples.VirasoroVermaBSA')
    data[PRODUCT]=p.replace('open scoped Classical\n','open scoped Classical\n\n'+weight,1)
    s=read(SMALL)
    ns='namespace VOA.InverseDS.VirasoroVerma\n'
    end='end VOA.InverseDS.VirasoroVerma\n'
    data[SMALL]=header(s)+"""-- Atlas 28 retains the two continuity lemmas for all levels.
-- The independent small-label application and its fusion states are omitted.
import VOA.Examples.VirasoroKacProduct
import VOA.Examples.VirasoroWardClosedKernel

"""+ns+"""open VirModule
open scoped Classical

"""+between(s,'/-- The evaluated expected product','/-- Through level eight')+end
    s=read(COEFF)
    data[COEFF]=header(s)+"""-- Atlas 28 keeps the specialization of the full determinant.
import VOA.Examples.VirasoroKacSmallLabels

"""+ns+"""open VirModule Polynomial
open scoped Classical

"""+between(s,'/-- A full Kac identity on nonreal','/-- Once the ordinary Kac')+end
    s=read(TRANS)
    data[TRANS]=header(s)+"""-- Atlas 28 omits the applications to minimal-model rigidity.
import VOA.Examples.VirasoroKacVacuumCoefficient

"""+ns+"""open VirModule
open scoped Classical

"""+between(s,'/-- Actual nonzero singular states','/-- For ordered coprime minimal labels')+end
    s=read(BOOT)
    data[BOOT]=header(s)+"""-- Atlas 28 keeps the bootstrap from roots to states, omitting
-- the independent application to minimal-model rigidity.
import VOA.Examples.VirasoroKacLaurent

"""+ns+"""open VirModule
open scoped Classical
"""+between(s,'set_option maxHeartbeats','/-- Infinitely many distinct nonzero sample roots')+end
    for f in (v('ScreeningLaurent'),v('ScreeningNewton')):
        data[f]=read(f).replace('import Mathlib.Tactic\n',"""-- Atlas 28 lists the direct dependencies of the finite screening argument.
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
""")
    return {n:s.encode() for n,s in data.items()}

def new_modules(lib,pre):
    from restore import source, imports
    todo=[]
    active=set()
    def collect(p):
        if p in pre or p in todo:return
        if p in active:raise ValueError(p)
        active.add(p)
        for x in imports(lib[p].decode()):
            if x.startswith('VOA.'):collect(source(x))
        active.remove(p)
        todo.append(p)
    collect(ROOT)
    return todo

if __name__=='__main__':
    import argparse
    from restore import OUT,ROOT as UNIT,source,upstream,port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create the selected Kac module sources')
    args=parser.parse_args()
    orig=upstream()
    port,_=port_snapshot(orig)
    port.update(kac_files(port))
    pre={f.relative_to(OUT) for f in (OUT/'VOA').rglob('*.lean') if f.stem in
         {k.split('.')[-1] for k in (UNIT/'work/virasoro.txt').read_text().splitlines()}}
    pre.update({source(n) for n in (UNIT/'work/window.txt').read_text().splitlines()[:39]})
    pre.update({f.relative_to(OUT) for f in (OUT/'VOA').rglob('*.lean')
                if f.stem in ['GradedForm','TwoSeriesLevels','AffineSl2BoundaryLevel']})
    todo=new_modules(port,pre)
    if len(todo)!=50:raise ValueError(todo)
    for f in todo:
        p=OUT/f
        if args.write and not p.exists():
            with p.open('xb') as dst:dst.write(port[f])
        if p.read_bytes()!=port[f]: raise ValueError(p)
    print('Kac',len(todo),'sources',sum(len(port[f].splitlines()) for f in todo),'lines')
