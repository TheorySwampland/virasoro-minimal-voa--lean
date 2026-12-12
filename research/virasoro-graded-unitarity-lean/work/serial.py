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

def draft_path():
    # Lean resolves each entire package in the first matching directory.
    # Make verified modules visible to a draft without ever putting draft
    # objects on the verified search path.
    overlay = unit/'draft'/lib/'Atlas28'
    overlay.mkdir(parents=True, exist_ok=True)
    for obj in (out/lib/'Atlas28').iterdir():
        if not obj.is_file() or not obj.name.endswith(('.olean','.olean.server',
                                                       '.olean.private','.ir','.ir.sig')):
            continue
        if not (out/'Atlas28'/(obj.name.split('.')[0]+'.lean')).is_file():
            raise ValueError(f'no verified source for {obj}')
        link = overlay/obj.name
        if link.is_symlink() and link.resolve() == obj: continue
        if link.exists(): raise ValueError(f'object path already in use: {link}')
        link.symlink_to(os.path.relpath(obj, overlay))
    return unit/'draft'/lib

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', help='a module, or Audit for work/Audit.lean')
    parser.add_argument('--draft', action='store_true', help='read a module from draft/')
    parser.add_argument('--final', action='store_true', help='check output/Audit.lean against output objects')
    opts = parser.parse_args()
    if opts.final and (opts.draft or opts.name != 'Audit'):
        parser.error('--final accepts only Audit from output/')
    name = opts.name
    if not re.fullmatch(r'[\w]+(?:\.[\w]+)*',name) or name.endswith('.Challenge'):
        raise ValueError(name)
    audit = name == 'Audit'
    folder = unit/'draft' if opts.draft else unit/'work' if audit and not opts.final else out
    src = folder / Path(*name.split('.')).with_suffix('.lean')
    if not src.is_file(): raise FileNotFoundError(src)
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    pkgs = json.loads((out/'.lake/package-overrides.json').read_text())['packages']
    dirs = ([draft_path()] if opts.draft else []) + [out/lib] + [Path(p['dir'])/lib for p in pkgs]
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
        if obj.is_symlink(): raise ValueError(f'cannot overwrite {obj}')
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
    elif audit or re.search(r'^#print axioms ',src.read_text(),re.M):
        check_audit(text,src)
    if not rc:
        with (scratch/'success.tsv').open('a') as f:
            print(row[0],src.relative_to(unit),digest,hashlib.sha256(logfile.read_bytes()).hexdigest(),
                  sep='\t',file=f)
    return rc

def check_audit(text,src):
    expected = re.findall(r'^#print axioms ([\w.]+)$',src.read_text(),re.M)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    accepted = {'propext','Quot.sound','Classical.choice'}
    # With pp.universes, Lean prints the same two polymorphic constants
    # with the binder .{u}. Only normalize the observed, exact spellings.
    spelling={'Quot.sound.{u}':'Quot.sound','Classical.choice.{u}':'Classical.choice'}
    used = {name:{spelling.get(x.strip(),x.strip()) for x in items.split(',')}
            for name,items in reports}
    for name in expected:
        if name in used:
            if not used[name].issubset(accepted): raise ValueError((name,used[name]))
        elif f"'{name}' does not depend on any axioms" not in text:
            raise ValueError(f'no axiom report for {name}')
    print('checked',len(expected),'axiom reports')

if __name__=='__main__': raise SystemExit(main())
