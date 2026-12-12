"""Run one official comparator step from pinned local exports, without lake build.

The challenge module lives in an isolated directory. Only the challenge
compiler and exporter can see it. The exporter is the toolchain binary with
exactly the targets of Lake.CLI.Check.compareIt. No stream is edited.
"""
import argparse
from datetime import datetime,timezone
import hashlib,json,os,re,shutil,subprocess,time
from pathlib import Path
from serial import unit,out,scratch,lib,lock
from restore import SRC,TARGET,check_files,project,source,digest
from forward import available

arena=scratch/'judge'
isolated=arena/'statement'
config=unit/'work/comparator.json'
toolchain='leanprover/lean4:v4.37.0-rc1'
home=Path(os.getenv('ELAN_HOME',Path.home()/'.elan'))/'toolchains'/toolchain.replace('/', '--').replace(':','---')
lakecheck=home/'src/lean/lake/Lake/CLI/Check.lean'
prefix=['/usr/bin/lockf','-k',lock,'/usr/bin/nice','-n','12','/usr/bin/env','LEAN_NUM_THREADS=1']
solution='Solution'
challenge=TARGET+'Challenge'
theorem=TARGET+'graded_unitary'

def exporter_args():
    cfg=json.loads(config.read_text())
    if cfg!={'challenge_module':challenge,'solution_module':solution,
             'theorem_names':[theorem],'definition_names':[],
             'permitted_axioms':['propext','Quot.sound','Classical.choice']}:
        raise ValueError('unexpected comparator config')
    if (out/'lean-toolchain').read_text().strip()!=toolchain:raise ValueError('toolchain')
    text=lakecheck.read_text()
    if 'withRunExporter kind (#[module.toString, "--"] ++ decls.map' not in text:
        raise ValueError('check exporter syntax')
    def lean_names(a,b):
        chunk=text[text.index(a):text.index(b,text.index(a))]
        return re.findall(r'``([A-Za-z][.\w]*)',re.sub(r'--[^\n]*','',chunk))
    extra=lean_names('additional := additional ++ #[','def verifyMatch')
    primitive=lean_names('def primitiveTargets','def builtinTargets')
    if extra!=['Quot','Quot.mk','Quot.lift','Quot.ind'] or primitive[:2]!=['Nat.add','Nat.sub'] or primitive[-1]!='outParam':
        raise ValueError('unexpected kernel primitives')
    return [*extra,theorem,*cfg['permitted_axioms'],*primitive]

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def verify_solution():
    from report import collect
    tree=project('solution',port=True,narrow=True)
    checked={source(row[0]):row[2] for row in collect()}
    for f,data in tree.items():
        if checked.get(f)!=digest(data):raise ValueError('not checked '+str(f))
    return digest(b''.join(str(f).encode()+b'\0'+data+b'\0' for f,data in tree.items()))

def execute(phase,args,paths,dest,stamp):
    if not available():return 75
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join(map(str,paths))
    env['LEAN_ABORT_ON_PANIC']='1'
    env['PATH']=str(home/'bin')+os.pathsep+env['PATH']
    cmd=prefix+['/usr/bin/time','-l']+[str(x) for x in args]
    err=arena/(phase+'.log')
    start=time.monotonic()
    with dest.open('wb') as f,err.open('wb') as g:
        rc=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=g).returncode
    row={'utc':datetime.now(timezone.utc).isoformat(timespec='seconds'),
         'phase':phase,'command':cmd,'exit':rc,'duration':round(time.monotonic()-start,2),
         'source_sha256':stamp,'output_bytes':dest.stat().st_size,'output_sha256':sha(dest),
         'lake_check_sha256':sha(lakecheck),'tool_sha256':sha(Path(args[0]))}
    with (arena/'record.jsonl').open('a') as f:print(json.dumps(row),file=f)
    print(phase,rc,row['duration'],row['output_bytes'],row['output_sha256'],flush=True)
    if rc:print(err.read_text()[:900])
    return rc

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('step',choices=['plan','statement','challenge','solution','compare'])
    phase=parser.parse_args().step
    check_files()
    args=exporter_args()
    print('pinned export targets',len(args),'toolchain',toolchain,flush=True)
    if phase=='plan':
        print(*args)
        return 0
    pkgs=json.loads((out/'.lake/package-overrides.json').read_text())['packages']
    deps=[Path(p['dir'])/lib for p in pkgs]
    if (out/lib/source(challenge).with_suffix('.olean')).exists():
        raise ValueError('challenge compiled in solution path')
    arena.mkdir(exist_ok=True,parents=True)
    statement=SRC/'comparator/Challenge.lean'
    defin=source(TARGET+'Definition')
    stmt_digest=digest(statement.read_bytes()+(SRC/'comparator/Definition.lean').read_bytes())
    stmt=isolated/source(challenge)
    goal_obj=stmt.with_suffix('.olean')
    if phase=='statement':
        stmt.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(statement,stmt)
        shutil.copyfile(out/defin,isolated/defin)
        for p in (out/lib/defin.parent).glob('Definition.*'):
            if p.name.endswith(('.olean','.olean.server','.olean.private','.ir','.ir.sig')):
                shutil.copyfile(p,stmt.parent/p.name)
        cmd=[home/'bin/lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
             '-R',isolated,'-o',goal_obj,stmt]
        return execute(phase,cmd,[isolated,*deps],arena/'statement.stdout',stmt_digest)
    if stmt.read_bytes()!=statement.read_bytes() or (isolated/defin).read_bytes()!=(out/defin).read_bytes():
        raise ValueError('challenge source differs')
    if not goal_obj.exists() or goal_obj.stat().st_mtime_ns<stmt.stat().st_mtime_ns:
        raise ValueError('compile isolated statement')
    challenge_export=arena/'challenge.export'
    solution_export=arena/'solution.export'
    if phase=='challenge':
        return execute(phase,[home/'bin/leanexport',challenge,'--',*args],
                       [isolated,*deps],challenge_export,stmt_digest)
    proof_digest=verify_solution()
    if phase=='solution':
        return execute(phase,[home/'bin/leanexport',solution,'--',*args],
                       [out/lib,*deps],solution_export,proof_digest)
    rows=[json.loads(l) for l in (arena/'record.jsonl').read_text().splitlines()]
    for key,path,s in [('solution',solution_export,proof_digest),('challenge',challenge_export,stmt_digest)]:
        r=next(r for r in reversed(rows) if r['phase']==key)
        if r['exit'] or r['output_sha256']!=sha(path) or r['source_sha256']!=s:
            raise ValueError('re-export '+key)
    cmd=[home/'bin/lake','comparator','--config',config,
         '--challenge-from-export',challenge_export,'--solution-from-export',solution_export,
         '--inadvisably-no-sandbox','--json']
    return execute(phase,cmd,[out/lib,*deps],arena/'result.json',proof_digest)

if __name__=='__main__':raise SystemExit(main())
