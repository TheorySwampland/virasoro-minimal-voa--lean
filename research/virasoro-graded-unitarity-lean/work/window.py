"""Single manually requested segment of the coordinated transfer window.

The static name list and release time bound the number of distinct upstream
modules. No waiting loop or automatic retry. The actual command for each
module takes the low-priority shared lock in serial.py, then releases it.
"""
from pathlib import Path
import argparse
import subprocess
import sys
import time
from segment import occupied
from serial import out,lib,unit,metrics
from restore import source,imports

OPENED='2026-12-12T06:55:00'
CLOSED='2026-12-12T07:54:00'
LIMIT=110
ROSTER=unit/'work/window.txt'

def checked(name):
    path=source(name)
    file=out/path
    obj=out/lib/path.with_suffix('.olean')
    if not file.is_file():raise ValueError('no source for '+name)
    return obj.exists() and obj.stat().st_mtime_ns >= file.stat().st_mtime_ns

def attempted():
    return {t[1] for row in metrics.read_text().splitlines()[1:]
            if (t:=row.split('\t'))[0]>=OPENED and t[0]<CLOSED and t[1].startswith('VOA.')}

def pending():
    names=ROSTER.read_text().splitlines()
    if len(names)>LIMIT or len(set(names))!=len(names):raise ValueError('transfer window size')
    if not attempted()<=set(names):raise ValueError('reconcile metrics and window')
    todo=[]
    seen=set()
    for n in names:
        if not n.startswith('VOA.'):raise ValueError(n)
        for d in imports((out/source(n)).read_text()):
            if d.startswith(('VOA.','Atlas28.')) and d not in seen and not checked(d):
                raise ValueError('missing prerequisite '+d+' of '+n)
        if not checked(n):todo.append(n)
        seen.add(n)
    print('roster',len(names),'already attempted',len(attempted()),'remaining in roster',
          len(todo),'first pending',*todo[:3],flush=True)
    return todo

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('count',type=int,choices=range(0,6),help='max modules for this manual segment')
    parser.add_argument('--seconds',type=int,default=25,help='stop between modules after this many seconds')
    opts=parser.parse_args()
    if not 1<=opts.seconds<=60:parser.error('invalid time bound')
    todo=pending()
    start=time.monotonic()
    for m in todo[:opts.count]:
        if time.monotonic()-start>=opts.seconds:break
        flag=subprocess.run(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'],
                            capture_output=True,text=True)
        if flag.returncode==0 and flag.stdout.strip() not in ('0','1'):
            print('pausing under memory pressure',flush=True)
            break
        if occupied():
            print('leaving the queue free',flush=True)
            break
        if len(attempted()|{m})>LIMIT:raise ValueError('window exhausted')
        r=subprocess.run([sys.executable,str(unit/'work/serial.py'),m],cwd=unit)
        if r.returncode:raise SystemExit(r.returncode)
