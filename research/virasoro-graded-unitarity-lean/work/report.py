"""Freeze the scope of actual successful single-module checks in this checkout.

Does not invoke Lean, Lake, the comparator or the network. Each row is
about a local build, without a claim about a complete rebuild elsewhere.
"""
import csv
import hashlib
import re
from datetime import datetime, timezone
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'output'
OBJ=OUT/'.lake/build/lib/lean'
CACHE=ROOT/'work/cache'
DEST=ROOT/'work/verification'

def sha(file): return hashlib.sha256(file.read_bytes()).hexdigest()

def collect():
    with (CACHE/'build.tsv').open() as f: history=list(csv.DictReader(f,delimiter='\t'))
    latest={r['module']:r for r in history}
    signed={}
    for l in (CACHE/'success.tsv').read_text().splitlines():
        utc,file,digest,log_digest=l.split('\t')
        if file.startswith(('draft/','output/')):
            signed[file.split('/',1)[1]]=(utc,digest,log_digest)
    initial={'ResearchAtlas.Atlas0028VirasoroGradedUnitarity.Definition':('definition.log',2.8),
             'VOA.Foundations.Virasoro':('first.log',4.0)}
    for obj in sorted(OBJ.rglob('*.olean')):
        rel=obj.relative_to(OBJ).with_suffix('.lean')
        src=OUT/rel
        name='.'.join(rel.with_suffix('').parts)
        if not src.exists(): raise ValueError(f'unmatched cache entry: {obj}')
        if obj.stat().st_mtime_ns < src.stat().st_mtime_ns: raise ValueError(f'stale: {name}')
        if name in initial:
            log,time_s=initial[name]
            text=(CACHE/log).read_text()
            if 'Built '+name not in text or 'Build completed successfully' not in text:
                raise ValueError(log)
            utc=datetime.fromtimestamp(obj.stat().st_mtime,tz=timezone.utc).isoformat(timespec='seconds')
            kind='lake'
        else:
            row=latest[name]
            if row['status']!='0': raise ValueError(row)
            logfile=CACHE/'log'/(src.stem+'.log')
            utc,time_s=row['utc'],row['real_s']
            text=logfile.read_text()
            if str(rel) in signed:
                if (utc,sha(src),sha(logfile))!=signed[str(rel)]: raise ValueError('digest mismatch '+name)
                kind='lean+hash'
            else: kind='lean'
        if 'sorryAx' in text or re.search(r': error(\(|:)',text): raise ValueError(name)
        yield [name,len(src.read_bytes().splitlines()),sha(src),kind,utc,time_s,text.count('warning:')]

def main():
    entries=list(collect())
    for prefix in ('Atlas28.','VOA.'):
        selected=[e for e in entries if e[0].startswith(prefix)]
        reuse=[e for e in selected if e[0] in ('Atlas28.CorrectedSource','Atlas28.PrimarySource','Atlas28.ConjugationSource')]
        if reuse:
            print('including',len(reuse),'extracted sources with',sum(e[1] for e in reuse),'lines')
            print('local net lines',sum(e[1] for e in selected)-sum(e[1] for e in reuse))
        print(prefix,len(selected),'modules',sum(e[1] for e in selected),'lines',
            round(sum(float(e[-2]) for e in selected),2),'successful check seconds')
    with (DEST/'scope.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['module','source_lines','sha256','check','utc','seconds','warnings'])
        w.writerows(entries)
    (DEST/'build.tsv').write_bytes((CACHE/'build.tsv').read_bytes())

if __name__=='__main__': main()
