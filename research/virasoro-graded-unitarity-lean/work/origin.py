"""Inventory the sources behind each successfully checked VOA module.

The classification uses bytes, including notices and imports. A port row is
the 4.37 body with the documented path restoration. A regrouped row has no
source file of the same name in the release. A local edit can also include
changes from the port. The source lists include declarations moved from
another file, independently of the import graph.
"""
from collections import Counter
from pathlib import Path
import csv,re
from restore import ROOT,SRC,OUT,check_files,upstream,port_snapshot,source,digest
from narrow import adapt

ORIGIN={
    'GradedForm':'Core/InvariantFormRadical',
    'AffineSl2BoundaryLevel':'AffineSl2BoundarySingularFamily',
    'TwoSeriesCharacterAGFormal':'TwoSeriesCharacterAGIdentity TwoSeriesCharacterKacCount',
    'TwoSeriesGenInclPolynomial':'TwoSeriesGenIncl',
    'TwoSeriesJetGrading':'TwoSeriesMembershipLine TwoSeriesMembershipEndpoint TwoSeriesInclLow TwoSeriesLiftDegN TwoSeriesHighJet TwoSeriesHighDegSucc',
    'TwoSeriesSocleCountIdentity':'TwoSeriesInvariantsSocle TwoSeriesSocleCountGordon',
    'VirasoroDeterminantBound':'VirasoroGramDegree VirasoroGramDivisibility',
    'VirasoroSingularRadical':'VirasoroSingularGram',
    'TwoSeriesArrangementGen':'TwoSeriesJetPoincareArr TwoSeriesArrangementSym',
    'InverseDSVirasoroVerma':'InverseDSLeeYangWardClosure',
    'InverseDSLeeYangFockVirasoro':'LatticeBackgroundChargeA',
    'VirasoroVacuumEvaluation':'VirasoroDeformationModes',
    'VirasoroVermaBSAAllLevels':'VirasoroVacuumExactSequence',
    'LiFiltration':'Modularity/ZhuRecursionProof Modularity/ZhuAssembly',
    'BuhlSpanningProof':'Modularity/GrowthBound',
    'AffineSl2GeneralPairing':'VirasoroRigidityTangent',
}

def refs(f,original):
    base=[f] if f in original else []
    for n in ORIGIN.get(f.stem,'').split():
        base.append(Path('VOA')/((n if '/' in n else 'Examples/'+n)+'.lean'))
    if not base or any(t not in original for t in base):raise ValueError(f)
    return base

def main():
    check_files()
    original=upstream()
    port,delta=port_snapshot(original)
    library=adapt(original,port,OUT)
    area=ROOT/'work/verification'
    data=[]
    for x in csv.DictReader((area/'scope.tsv').open(),delimiter='\t'):
        if not x['module'].startswith('VOA.'):continue
        f=source(x['module'])
        if digest(library[f])!=x['sha256']:raise ValueError(f)
        if f not in original:kind='regrouped'
        elif original[f]==library[f]:kind='release'
        elif port[f]==library[f]:kind='port'
        else:kind='edited'
        files=refs(f,original)
        authors=set()
        for v in files:
            for match in re.findall(r'^Authors?: (.+)$',original[v].decode(),re.M):
                authors.add(match.strip())
        data.append([str(f),kind,x['source_lines'],int(any(g in delta for g in files)),
                     '|'.join(map(str,files)),'|'.join(sorted(authors)),x['sha256']])
    summary=Counter(x[1] for x in data)
    totals=Counter()
    for x in data:totals[x[1]]+=int(x[2])
    print('verified files',dict(summary),'lines',dict(totals))
    with (area/'origin.tsv').open('w') as dst:
        w=csv.writer(dst,delimiter='\t',lineterminator='\n')
        w.writerow(['source','kind','lines','has_port_delta','original_sources','author_header','sha256'])
        w.writerows(data)

if __name__=='__main__':main()
