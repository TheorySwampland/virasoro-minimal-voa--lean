"""One manually requested segment on the actual affine/coset dependency graph.

A target must be a transitive dependency of the restored original solution.
The caller picks a particular target and an upper limit for this invocation.
No parallel build, automatic retry, job scheduling or full library rebuild.
"""
import argparse
from pathlib import Path
import subprocess
import sys
import time
from segment import occupied
from serial import unit,out,lib
from restore import imports,project,source

def module(f):
    return '.'.join(f.with_suffix('').parts)

def target(name):
    return name if name.startswith('VOA.') else 'VOA.Examples.'+name

def plan(tree,roots):
    visited=set()
    def visit(f):
        if f in visited:return
        if f not in tree:raise ValueError('not in the solution graph '+str(f))
        visited.add(f)
        for d in imports(tree[f].decode()):
            if d.startswith(('VOA.','Atlas28.','ResearchAtlas.')): visit(source(d))
    for t in roots:visit(source(target(t)))
    todo=[]
    for f in tree:
        if f not in visited:continue
        src=out/f
        obj=out/lib/f.with_suffix('.olean')
        if obj.is_file():
            if not src.exists() or src.read_bytes()!=tree[f] or obj.stat().st_mtime_ns<src.stat().st_mtime_ns:
                raise ValueError('review cached source '+str(f))
        else:
            if f.parts[0]!='VOA':raise ValueError('verify local prerequisite '+str(f))
            todo.append(f)
    print('closure',len(visited),'remaining',len(todo),'lines',sum(len(tree[f].splitlines()) for f in todo),
          'first',*(module(f) for f in todo[:4]),flush=True)
    return todo

def available():
    flag=subprocess.run(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'],
                        capture_output=True,text=True)
    if flag.returncode or flag.stdout.strip() not in ('0','1'):
        print('pause for memory pressure',flag.stdout.strip(),flush=True)
        return False
    if occupied():
        print('leaving the queue free',flush=True)
        return False
    return True

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('count',type=int,choices=range(0,16))
    parser.add_argument('roots',nargs='+')
    parser.add_argument('--seconds',type=int,default=45)
    args=parser.parse_args()
    if not 1<=args.seconds<=60:parser.error('invalid time bound')
    tree=project('solution',port=True,narrow=True)
    todo=plan(tree,args.roots)
    start=time.monotonic()
    for f in todo[:args.count]:
        if time.monotonic()-start>=args.seconds or not available():break
        for d in imports(tree[f].decode()):
            if d.startswith(('VOA.','Atlas28.','ResearchAtlas.')):
                if not (out/lib/source(d).with_suffix('.olean')).is_file():
                    raise ValueError('missing '+d)
        p=out/f
        if not p.exists():
            p.parent.mkdir(exist_ok=True,parents=True)
            with p.open('xb') as stream:stream.write(tree[f])
        if p.read_bytes()!=tree[f]:raise ValueError(p)
        r=subprocess.run([sys.executable,str(unit/'work/serial.py'),module(f)],cwd=unit)
        if r.returncode:return r.returncode
    return 0

if __name__=='__main__':raise SystemExit(main())
