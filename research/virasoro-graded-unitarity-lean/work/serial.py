"""Check one local source in the shared queue. No nested lock or dependency builds."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

unit = Path(__file__).resolve().parents[1]
out = unit / 'output'
scratch = unit / 'work/cache'
logs = scratch / 'log'
logs.mkdir(exist_ok=True, parents=True)
lib = Path('.lake/build/lib/lean')
lock = '/Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock'
metrics = scratch / 'build.tsv'
if not metrics.exists():
    metrics.write_text('utc\tmodule\tstatus\tqueued_and_run_s\treal_s\tuser_s\tsys_s\tmax_rss_bytes\tpeak_footprint_bytes\n')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', help='a module, or Audit for work/Audit.lean')
    parser.add_argument('--draft', action='store_true', help='read a module from draft/')
    opts = parser.parse_args()
    name = opts.name
    if not re.fullmatch(r'[\w]+(?:\.[\w]+)*',name) or name.endswith('.Challenge'):
        raise ValueError(name)
    audit = name == 'Audit'
    folder = unit/'draft' if opts.draft else unit/'work' if audit else out
    src = folder / Path(*name.split('.')).with_suffix('.lean')
    if not src.is_file(): raise FileNotFoundError(src)
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    pkgs = json.loads((out/'.lake/package-overrides.json').read_text())['packages']
    dirs = ([unit/'draft'/lib] if opts.draft else []) + [out/lib] + [Path(p['dir'])/lib for p in pkgs]
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str,dirs))
    logfile = logs / (src.stem + '.log')
    if logfile.exists() and logfile.stat().st_size:
        logfile.rename(logs / f'{src.stem}-{time.time_ns()}.log')
    options = ['-DrelaxedAutoImplicit=false']
    if name.startswith('VOA.'):
        options += ['-DmaxSynthPendingDepth=3', '-Dlinter.deprecated=false']
    else:
        options += ['-DautoImplicit=false']
    if not audit:
        obj = folder / lib / src.relative_to(folder).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        options += ['-o',str(obj)]
    cmd = ['/usr/bin/lockf','-k',lock,'/usr/bin/nice','-n','12','/usr/bin/env','LEAN_NUM_THREADS=1',
           '/usr/bin/time','-l','lean','-j1','-R',str(folder),*options,str(src)]
    print('queued',name,flush=True)
    start = time.monotonic()
    with logfile.open('w') as f:
        rc = subprocess.run(cmd, cwd=out, stdout=f, stderr=subprocess.STDOUT).returncode
    text = logfile.read_text()
    def metric(expr):
        m = re.search(expr,text)
        return m.group(1) if m else '?'
    row = [datetime.now(timezone.utc).isoformat(timespec='seconds'),name,str(rc),f'{time.monotonic()-start:.2f}']
    row += [metric(r'([0-9.]+) '+tag) for tag in ('real ','user ','sys\n',' maximum resident set size',' peak memory footprint')]
    with metrics.open('a') as f: print(*row,sep='\t',file=f)
    print(*row,flush=True)
    if digest != hashlib.sha256(src.read_bytes()).hexdigest():
        raise ValueError('source changed during check')
    if rc:
        print('\n'.join(x for x in text.splitlines() if 'error' in x)[:2500],flush=True)
    elif audit:
        check_audit(text,src)
    return rc

def check_audit(text,src):
    expected = re.findall(r'^#print axioms ([\w.]+)$',src.read_text(),re.M)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    accepted = {'propext','Quot.sound','Classical.choice'}
    used = {name:{x.strip() for x in items.split(',')} for name,items in reports}
    for name in expected:
        if name in used:
            if not used[name].issubset(accepted): raise ValueError((name,used[name]))
        elif f"'{name}' does not depend on any axioms" not in text:
            raise ValueError(f'no axiom report for {name}')
    print('checked',len(expected),'axiom reports')

if __name__=='__main__': raise SystemExit(main())
