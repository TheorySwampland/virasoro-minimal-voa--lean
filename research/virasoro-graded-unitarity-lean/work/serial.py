"""Run one Lean compiler invocation per lock acquisition. Use from this unit only."""
from pathlib import Path
from datetime import datetime, timezone
import json, re, sys, os, time, subprocess

unit = Path(__file__).resolve().parents[1]
out = unit/'output'
logs = unit/'work/cache/log'
logs.mkdir(exist_ok=True,parents=True)
lib = out/'.lake/build/lib/lean'
lock = '/Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock'
pkgs=json.loads((out/'.lake/package-overrides.json').read_text())['packages']
os.environ['LEAN_PATH']=os.pathsep.join([str(lib)]+[str(Path(x['dir'])/'.lake/build/lib/lean') for x in pkgs])
metrics = logs.parent/'build.tsv'
if not metrics.exists(): metrics.write_text('utc\tmodule\tstatus\tqueued_and_run_s\treal_s\tuser_s\tsys_s\tmax_rss_bytes\tpeak_footprint_bytes\n')

def compile_one(name):
    src = Path(*name.split('.')).with_suffix('.lean') if not name.endswith('.lean') else Path(name)
    obj = lib/src.with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    if not (out/src).is_file(): raise RuntimeError(src)
    logfile=logs/(src.stem+'.log')
    options=['-DrelaxedAutoImplicit=false']
    if name.startswith('VOA.'): options+=['-DmaxSynthPendingDepth=3','-Dlinter.deprecated=false']
    else: options+=['-DautoImplicit=false']
    cmd=['/usr/bin/lockf','-k',lock,'/usr/bin/nice','-n','12','/usr/bin/env','LEAN_NUM_THREADS=1','/usr/bin/time','-l',
         'lean','-j1',*options,'-o',str(obj),str(src)]
    print('queued',name,flush=True)
    start=time.monotonic()
    with logfile.open('w') as f:
        rc=subprocess.run(cmd, cwd=out, stdout=f, stderr=subprocess.STDOUT).returncode
    text = logfile.read_text()
    def metric(expr):
        m=re.search(expr,text)
        return m.group(1) if m else '?'
    row=[datetime.now(timezone.utc).isoformat(timespec='seconds'),name,str(rc),f'{time.monotonic()-start:.2f}']
    row += [metric(r'([0-9.]+) '+tag) for tag in ('real ','user ','sys\n',' maximum resident set size',' peak memory footprint')]
    with metrics.open('a') as f: print(*row,sep='\t',file=f)
    print(*row,flush=True)
    if rc:
        print('\n'.join(x for x in text.splitlines() if 'error' in x)[:1500],flush=True)
    return rc

names=sys.argv[1:]
if names[0]=='--range':
    first,last=map(int,names[1:3])
    names=(unit/'work/cache/order.txt').read_text().splitlines()[first-1:last]
status = 0
for name in names:
    if compile_one(name):
        status = 1
        if name.startswith('VOA.'): break
    if (logs.parent/'pause').exists(): break
sys.exit(status)
