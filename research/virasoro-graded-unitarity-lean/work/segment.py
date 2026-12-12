"""Run one finite segment of the small, approved Virasoro closure only.

No scheduling, retries or waiting loops. Stop before each command if the
shared queue is occupied. The lock is acquired and released independently
by serial.py around each actual Lean command.
"""
import argparse
import re
import subprocess
import sys
import time
from pathlib import Path
import imports
from serial import unit, out, lib, lock

root='VOA.Examples.VirasoroLengthTwoLayerPositive'
approved=set((unit/'work/virasoro.txt').read_text().splitlines())|{'VOA.Core.GradedForm'}

current=(unit/'work/current.txt').read_text().splitlines()
if len(current)!=26 or set(current)&approved: raise ValueError('check additional scope')

def occupied():
    # Check only processes taking the shared lock. There is still a small
    # race, so the real compile always takes the lock itself.
    pattern=r'^(/usr/bin/)?lockf -k '+re.escape(lock)+' '
    r=subprocess.run(['/usr/bin/pgrep','-f',pattern],stdout=subprocess.DEVNULL)
    if r.returncode not in (0,1): raise RuntimeError('cannot inspect queue')
    return r.returncode==0

def remaining(affine=False):
    imports.source=out
    if affine and remaining(): raise ValueError('finish the short window first')
    seeds=[root]+(current if affine else [])
    order=imports.topo(seeds)
    if set(order)!=set(seeds[1:])|approved: raise ValueError('unexpected dependency closure')
    todo=[]
    stale=set()
    for m in order:
        src=out/imports.file(m)
        obj=out/lib/imports.file(m).with_suffix('.olean')
        deps=[n for n in imports.imports(m) if n.startswith('VOA.')]
        if (not obj.is_file() or src.stat().st_mtime_ns>obj.stat().st_mtime_ns or
            any(n in stale or (out/lib/imports.file(n).with_suffix('.olean')).stat().st_mtime_ns>
                obj.stat().st_mtime_ns for n in deps)):
            stale.add(m)
            todo.append(m)
    return todo

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int,help='number of modules to try, zero for status only')
    parser.add_argument('--seconds',type=int,default=35,help='stop between jobs after this many seconds')
    parser.add_argument('--current',action='store_true',help='allow the separate 26 modules after the 115')
    args=parser.parse_args()
    if not 0<=args.limit<=8 or not 1<=args.seconds<=90: parser.error('invalid segment size')
    todo=remaining(args.current)
    print('remaining',len(todo),'next',*todo[:3],flush=True)
    start=time.monotonic()
    for i,name in enumerate(todo[:args.limit]):
        if time.monotonic()-start>=args.seconds: break
        if occupied():
            print('leaving the queue to another job',flush=True)
            break
        r=subprocess.run([sys.executable,str(unit/'work/serial.py'),name],cwd=unit)
        if r.returncode: raise SystemExit(r.returncode)
        print('remaining',len(todo)-i-1,flush=True)
