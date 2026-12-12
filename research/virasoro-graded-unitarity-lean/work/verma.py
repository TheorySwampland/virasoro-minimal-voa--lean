"""Recover the general Virasoro Verma carrier and its PBW basis.

Take the universal construction before the special normal form, the
arbitrary-momentum Fock family before the special Lee-Yang charge, and the
central data required by the fixed-charge evaluation. All theorem bodies
come directly from the original or the pinned 4.37 port.
"""
if __package__:
    from .character import ex
    from .jet import between
else:
    from character import ex
    from jet import between

V=ex('InverseDSVirasoroVerma')
B=ex('InverseDSLeeYangFockVirasoro')
L=ex('LatticeBackgroundChargeA')
D=ex('VirasoroDeformationModes')
U=ex('VirasoroVacuumEvaluation')
W=ex('InverseDSLeeYangWardClosure')
SHORT=[V,B,U]+[ex('VirasoroVerma'+s) for s in ['Nonvanishing','TensorFock','MomentumPolynomial','Basis']]

def divide_verma(lib):
    d,u,l,b,v,w=(lib[p].decode() for p in (D,U,L,B,V,W))
    def head(s):return s[:s.index('import VOA.')]
    modes=between(w,'/-! ## Virasoro modes of a representation','/-! ## The induced action')
    # The general statements live in this namespace already. The full
    # inverse-DS branch of the source distribution is never imported.
    vm=head(v)+"""-- Atlas 28 keeps the general Verma module and sorted spanning.
-- virMode and virMode_comm are from InverseDSLeeYangWardClosure.
import VOA.Examples.VirasoroAdmissibleCombinatorics

namespace VOA.InverseDS.LeeYangWardClosure
attribute [local instance 100] LieRing.ofAssociativeRing
open Module (End)
noncomputable section
universe u
variable {Source : Type u} [AddCommGroup Source] [Module ℂ Source]

"""+modes+"""end
end VOA.InverseDS.LeeYangWardClosure

"""+between(v,'set_option linter.style.longLine false','/-! ## The exact Lee--Yang normal-form target')+'end\n'+v[v.index('end VirasoroVerma\n'):]
    core=between(l,'section Core\n','variable (L : IntegralLattice)')
    fock=head(b)+head(l)+"""-- Atlas 28 extracts Popov's abstract core from LatticeBackgroundChargeA.
-- The charged oscillator and Virasoro proofs are Rastelli's. LeeYangFock
-- expands the abbreviation LatExp.B to the same rank-one polynomial space.
-- The special choice of momentum is omitted.
import VOA.Examples.HeisenbergNVOA

namespace VOA.LatGen.BgA
open Module (End)
"""+core+"""end VOA.LatGen.BgA

namespace VOA.InverseDS.LeeYangFockExponential
noncomputable abbrev LeeYangFock := HeisenbergN.FockN 1
end VOA.InverseDS.LeeYangFockExponential

"""+between(b,'set_option linter.style.longLine false','/-- At the selected background').replace(
        'open LatExp\nopen LeeYangWardClosure\n','')+"""end
end LeeYangFockVirasoro
end InverseDS
end VOA
"""
    lattice=l.replace(core,'').replace('import VOA.Examples.LatticeGenVirasoro',
         '-- Atlas 28 moves the abstract background-charge calculation to the first import.\n'
         'import VOA.Examples.InverseDSLeeYangFockVirasoro\nimport VOA.Examples.LatticeGenVirasoro')
    central=between(d,'/-- Virasoro modes with an operator-valued center.', '/-- The mode data are constructed')
    deformation=d.replace(central,'').replace('import VOA.Core.DeformationCentralModes',
        '-- Atlas 28 moves the central data structure into the evaluation module.\n'
        'import VOA.Examples.VirasoroVacuumEvaluation\nimport VOA.Core.DeformationCentralModes')
    evaluation=u.replace('import VOA.Examples.VirasoroDeformationModes',
        '-- Atlas 28 imports the representation directly and moves CentralVirasoroData here.\n'
        'import VOA.Examples.VirasoroPartitionBasis').replace('open Module (End)\n','open Module (End)\n\n'+central,1)
    return {f:s.encode() for f,s in [(V,vm),(B,fock),(L,lattice),(U,evaluation),(D,deformation)]}

if __name__=='__main__':
    import argparse
    from restore import OUT,upstream,port_snapshot,imports,source
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create only the seven shared Verma sources')
    args=parser.parse_args()
    base=upstream()
    port,changes=port_snapshot(base)
    if divide_verma(base)!=divide_verma(port):raise ValueError('review a port change in the selection')
    port.update(divide_verma(port))
    for f in SHORT:
        p=OUT/f
        for m in imports(port[f].decode()):
            if m.startswith('VOA.') and not (OUT/source(m)).exists():raise ValueError(m)
        if args.write and not p.exists():
            with p.open('xb') as dst:dst.write(port[f])
        if p.read_bytes()!=port[f]:raise ValueError(p)
        print(f.name,len(port[f].splitlines()),'lines')
