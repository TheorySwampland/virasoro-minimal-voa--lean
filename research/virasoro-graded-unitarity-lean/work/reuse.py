"""Classify identical files and their direct dependency cones. No compilation."""
import argparse
import csv
import json
from pathlib import Path
from restore import ROOT,OUT,imports,project,source,digest

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='save the comparison of the two upstream source trees')
    parser.add_argument('--narrow',action='store_true',help='compare with the reduced solution')
    opts=parser.parse_args()
    tree=project('solution',port=True,narrow=opts.narrow)
    print('upstream lines',sum(len(d.splitlines()) for f,d in tree.items() if f.parts[0]=='VOA'))
    short=(ROOT/'work/virasoro.txt').read_text().splitlines()+['VOA.Core.GradedForm']
    local={source(n):(OUT/source(n)).read_bytes() for n in short}
    pkgs=json.loads((OUT/'.lake/package-overrides.json').read_text())['packages']
    paths=[Path(p['dir'])/'.lake/build/lib/lean' for p in pkgs]
    seen=set()
    rows=[]
    same=set()
    changed=set()
    outside=set()
    for path,data in tree.items():
        deps=[]
        for n in imports(data.decode()):
            if n.startswith(('VOA.','Atlas28.','ResearchAtlas.')):
                dep=source(n)
                if dep not in tree: raise ValueError(f'{path}: missing {n}')
                deps.append(dep)
            if n=='Mathlib' or n.startswith('Mathlib.'): seen.add(n)
        if path not in local: continue
        if local[path]!=data:
            status='changed'
            same_bytes=0
            changed.add(path)
        elif any(d not in same for d in deps):
            status='dependency'
            same_bytes=1
        else:
            same.add(path)
            status='same'
            same_bytes=1
        first=next((str(d) for d in deps if d not in same),'')
        rows.append([str(path),same_bytes,status,first,digest(local[path]),digest(data)])
    for path,data in sorted(local.items()):
        if path not in tree:
            outside.add(path)
            rows.append([str(path),0,'short-only','',digest(data),'-'])
    missing=[n for n in sorted(seen) if not any(
        (p/source(n).with_suffix('.olean')).is_file() for p in paths)]
    print('local sources',len(local),'shared paths',len(local)-len(outside),
          'different files',len(changed),'identical with identical dependencies',len(same))
    print('changed:',*sorted(str(p) for p in changed))
    print('absent from full:',*sorted(str(p) for p in outside))
    print('distinct direct mathlib imports',len(seen),'without cached object',len(missing),missing[:5])
    print('current objects at compatible paths',sum((OUT/'.lake/build/lib/lean'/p.with_suffix('.olean')).is_file() for p in same))
    if opts.record:
        name='reuse-narrow.tsv' if opts.narrow else 'reuse.tsv'
        with (ROOT/'work/verification'/name).open('w') as f:
            w=csv.writer(f,delimiter='\t',lineterminator='\n')
            w.writerow(['source','same_file','cone','first_different_import','short_sha256','full_sha256'])
            w.writerows(rows)

if __name__=='__main__': main()
