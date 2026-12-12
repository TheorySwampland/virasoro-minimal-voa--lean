"""Materialize one Atlas 28 source tree inside the unit. Never builds it."""
from pathlib import Path
from hashlib import sha256
import argparse, json, re, shutil, tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'output'
DRAFT = ROOT / 'draft'
SRC = ROOT / 'input'
TARGET = 'ResearchAtlas.Atlas0028VirasoroGradedUnitarity.'
RELEASE = SRC/'leanvoa'
def source(name):
    return Path(*name.split('.')).with_suffix('.lean')
def digest(data):
    return sha256(data).hexdigest()

def entry_file(name):
    matches=[p for p in [OUT/name,DRAFT/name] if p.is_file()]
    if len(matches)!=1:raise ValueError((name,matches))
    return matches[0]

def check_files():
    for line in (SRC/'SHA256').read_text().splitlines():
        h,n = line.split('  ',1)
        if digest((SRC/n).read_bytes()) != h: raise ValueError(f'changed input {n}')
    for name in ('lean-toolchain',):
        if (SRC/'comparator'/name).read_bytes() != (OUT/name).read_bytes():
            raise ValueError(name)
    original = (SRC/'comparator/Definition.lean').read_bytes()
    if (OUT/source(TARGET+'Definition')).read_bytes()!=original:
        raise ValueError('Definition.lean differs from the locked input')
    def manifest(path):
        return {x['name']: x['rev'] for x in json.loads(path.read_text())['packages']}
    cmp=manifest(SRC/'comparator/lake-manifest.json')
    cmp.pop('constructive_qft_comparator')
    if manifest(OUT/'lake-manifest.json')!=cmp: raise ValueError('changed mathlib closure')
    # A lexical check only. Comparator remains the authority on types and axioms.
    def signature(file):
        text=file.read_text()
        return text[text.index('theorem graded_unitary '):text.index(':= by',text.index('theorem graded_unitary '))]
    if signature(entry_file('Solution.lean'))!=signature(SRC/'comparator/Challenge.lean'):
        raise ValueError('final declaration text changed')
    return cmp

def upstream():
    hashes={}
    for line in (RELEASE/'upstream.sha256').read_text().splitlines():
        h,n=line.split('  ',1)
        if '..' in Path(n).parts or not n.startswith('VOA/') or not n.endswith('.lean'):
            raise ValueError(n)
        hashes[Path(n)]=h
    data={}
    with tarfile.open(RELEASE/'supplement.tar.gz','r:gz') as a:
        for m in a:
            n=Path(m.name)
            if not m.isfile() or n not in hashes or n in data: raise ValueError(m.name)
            data[n]=a.extractfile(m).read()
    for n,h in hashes.items():
        if n.parent==Path('VOA/Examples') and (RELEASE/n.name).is_file():
            data[n]=(RELEASE/n.name).read_bytes()
        if n not in data: data[n]=(OUT/n).read_bytes()
        if digest(data[n])!=h: raise ValueError(f'upstream digest mismatch for {n}')
    return data

TOKEN=re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
BLOCK=re.compile(r'/-|-/')

def without_comment(text):
    # In a block comment, -- is plain text. In a line comment, /- is
    # plain text. Process the two syntaxes in source order, skipping strings.
    out=[]
    pos=depth=0
    while True:
        token=(BLOCK if depth else TOKEN).search(text,pos)
        if not token:
            if depth: raise ValueError('unterminated block in source scan')
            out.append(text[pos:])
            return ''.join(out)
        if depth==0: out.append(text[pos:token.start()])
        if token[0]=='/-': depth+=1
        if token[0]=='-/': depth-=1
        out.append(' ' if depth else '\n')
        pos=token.end()

def imports(text):
    return re.findall(r'^\s*(?:(?:public|meta)\s+)*import (?:all )?([\w.]+)',
                      without_comment(text),flags=re.MULTILINE)

def port_snapshot(lib):
    """Check the 4.37 fork by reconstructing its files in memory.

    Only return edited sources at their original module names. Matching the
    Git blob of the fork is a provenance check, not a Lean check.
    """
    from hashlib import sha1
    port=SRC/'port'
    edits={Path(k):v for k,v in json.loads((port/'change.json').read_text()).items()}
    target={}
    for row in (port/'source.tsv').read_text().splitlines():
        old,new,blob=row.split('\t')
        target[Path(old)]=(Path(new),blob)
    if set(target)!=set(lib) or not edits.keys()<=target.keys(): raise ValueError('port scope')
    def module(path): return '.'.join(path.with_suffix('').parts)
    rename={module(k):module(v) for k,(v,_) in target.items()}
    if len(set(rename.values()))!=len(lib): raise ValueError('ambiguous port path')
    def redirect(raw):
        # Keep the three documentation examples in AffineSimpleQuotient unchanged.
        head,sep,tail=raw.partition(b'\n```')
        return re.sub(r'^(\s*(?:(?:public|meta)\s+)*import (?:all )?)(VOA\.[\w.]+)',
                      lambda m:m[1]+rename.get(m[2],m[2]),head.decode(),
                      flags=re.MULTILINE).encode()+sep+tail
    result={}
    for path,(upstream_path,ref) in target.items():
        data=lib[path]
        if path in edits:
            lines=data.decode().splitlines(True)
            for start,old,new in reversed(edits[path]):
                i=start-1
                j=i+len(old.splitlines(True))
                if i<0 or i>len(lines) or ''.join(lines[i:j])!=old:
                    raise ValueError(f'port mismatch at {path}:{start}')
                lines[i:j]=new.splitlines(True)
            data=''.join(lines).encode()
            if re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by)\b',
                         without_comment(data.decode())):
                raise ValueError(f'inspect port source {path}')
        blob=redirect(data)
        if sha1(b'blob %d\0'%len(blob)+blob).hexdigest()!=ref:
            raise ValueError(f'fork blob mismatch at {upstream_path}')
        if path in edits:
            data=(f'-- Adapted for Atlas 28 from jcguu95/Lean_VOA at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.\n'
                  f'-- Original module paths restored from {upstream_path}. See VOA/NOTICE.md.\n').encode()+data
        result[path]=data
    print('matched fork Git blobs',len(lib),'source changes excluding import moves',len(edits))
    return result,edits

def audit_source(files):
    """Make an independent signature and axiom inspection for this source tree."""
    checks={}
    for path,data in files.items():
        if path.parts[0]!='Atlas28': continue
        for cmd in data.decode().splitlines():
            if re.fullmatch(r'#(?:check @|print (?:axioms )?)(?:Atlas28|VOA)\.[\w.]+',cmd):
                checks[cmd]=None
    old=(ROOT/'work/Audit.lean').read_text()
    if all(source(n) in files for n in imports(old)):
        for cmd in old.splitlines():
            if cmd.startswith(('#check @','#print ')): checks[cmd]=None
    if not checks: raise ValueError('no checks for this tree')
    return 'import Atlas28\n\nset_option pp.universes true\n\n'+'\n'.join(checks)+'\n'

def write_readme(dest,stage,roots,total,port):
    commit='faedf8eb9e3fe275d3ac09e645aac694e496e965'
    src=f'https://github.com/Fedor-Popov/Lean_VOA/tree/{commit}'
    notice=dest/'VOA/NOTICE.md'
    notice.write_text(notice.read_text().replace('../../input/leanvoa/',src))
    docs=[
        '# Atlas 28 source snapshot','',
        'This source tree is for the '+stage+' stage. Its entry is '+
          ', '.join('`'+r+'`' for r in roots)+'. It contains '+str(total)+' LeanVOA modules.',
        '',
        'The [toolchain](lean-toolchain) and [dependency lock](lake-manifest.json) match the '+
        'Atlas 28 comparator input at `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`. '+
        'The target definition is unmodified. The main upstream source is [LeanVOA]('+src+
        ') by Fedor K. Popov and Leonardo Rastelli, under [Apache-2.0](VOA/LICENSE).',
        '']
    if port:
        docs.extend(['Compatibility edits follow the [4.37 fork](VOA/PORT.md) while retaining the '+
                     'comparator pin for mathlib.',''])
    docs.extend(['Where local resource rules permit, use `lake build` for this entry and '+
        '`lake env lean -j1 Audit.lean` to inspect types and transitive axioms. '+
        'For a serial build the [module list](order.txt) places dependencies before dependents. '+
        'The upstream source snapshot and the audit commands do not certify that these commands have run.',''])
    if stage=='solution':
        docs.extend(['This is a candidate for the full problem. Challenge and Solution belong to '+
                     'separate elaborations. Their comparison requires '+
                     '`lake comparator --config comparator.json --json`. No Comparator result is claimed here.',''])
    else:
        docs.extend(['This is an independent component of the proof. The all-parameter Atlas theorem is outside this entry.',''])
    (dest/'README.md').write_text('\n'.join(docs))

def project(stage, directory=None, overrides=None, port=False, narrow=False):
    pins=check_files()
    lib=upstream()
    count=len(lib)
    shared=stage in ("link","arrangement","jet","gordon","count","factor","coset","transport","determinant","dimension")
    if shared or stage in ('current','conjugation','zero','creation'):
        # These stages have exactly the module variants of the reduced
        # transfer. They do not depend on its special boundary ideal proof.
        port=True
    if narrow and (not port or stage!='solution'):
        raise ValueError('narrow requires solution --port')
    if port:
        if not shared and stage not in ('two','solution','zero','creation','current','conjugation'): raise ValueError('port requires an upstream stage')
        original=lib
        lib,edits=port_snapshot(original)
        if narrow or shared:
            if __package__: from .narrow import adapt,NOTICE
            else: from narrow import adapt,NOTICE
            lib=adapt(original,lib,OUT)
        if stage in ('zero','creation','current','conjugation'):
            if __package__: from .partition import split
            else: from partition import split
            lib.update(split(original,lib))
        if stage in ('current','conjugation','link','count','factor','coset','transport','dimension','solution'):
            if __package__: from .current_word import NAME,extract
            else: from current_word import NAME,extract
            selection=extract(lib)
    if stage in ('connection','model','through','virasoro','comparison','residual','top','six','separation','compact'):
        if __package__: from .partition import split
        else: from partition import split
        ported,changes=port_snapshot(lib)
        factored=split(lib,ported)
        if stage in ('through','virasoro','comparison','residual','top','six','separation'):
            for m in (ROOT/'work/virasoro.txt').read_text().splitlines():
                f=source(m)
                if f in changes and f not in factored:
                    if (OUT/f).read_bytes()!=ported[f]: raise ValueError(f'changed port source {f}')
                    lib[f]=ported[f]
        for n,data in factored.items():
            if (OUT/n).read_bytes()!=data: raise ValueError(f'changed core partition {n}')
            lib[n]=data
    if stage in ('two','through','virasoro','comparison','residual','top','six'):
        if __package__: from .narrow import selfdual,SELF
        else: from narrow import selfdual,SELF
        lib[SELF]=selfdual(lib[SELF].decode()).encode()
        if lib[SELF]!=(OUT/SELF).read_bytes(): raise ValueError(SELF)
    if stage in ('through','virasoro','comparison','residual','top','six'):
        if __package__: from .narrow import ARITH,arithmetic,direct
        else: from narrow import ARITH,arithmetic,direct
        lib[ARITH]=arithmetic(lib[ARITH].decode()).encode()
        if lib[ARITH]!=(OUT/ARITH).read_bytes(): raise ValueError(ARITH)
        for n,data in direct(lib).items():
            if data!=(OUT/n).read_bytes(): raise ValueError(n)
            lib[n]=data
    roots={'checked':['Atlas28'],'compact':['Atlas28.Compact'],'bottom':['Atlas28.Bottom'],'separation':['Atlas28.Separation'], 'two':['Atlas28.ThroughTwo'],'through':['Atlas28.ThroughTwo'],
           'virasoro':['Atlas28.Virasoro'],'comparison':['Atlas28.Comparison'],'residual':['Atlas28.Residual'],
           'top':['Atlas28.SixScalar'],'six':['Atlas28.Six'],
           'exhaustive':['Atlas28.Descent'],'connection':['Atlas28.Boundary'],'model':['Atlas28.Realization'],
           'affine':['Atlas28.Affine','Atlas28.Symbol','Atlas28.SugawaraSum'],
           'zero':['Atlas28.Wakimoto'],'creation':['Atlas28.Creation','Atlas28.PrimarySource'],'current':['Atlas28.Rank'], 'conjugation':['Atlas28.Conjugation'], 'link':['Atlas28.Link'], 'arrangement':['Atlas28.Arrangement'], 'jet':['Atlas28.Poincare'], 'gordon':['Atlas28.Gordon'], 'count':['Atlas28.Count'], 'factor':['Atlas28.Factor'], 'coset':['Atlas28.Coset'], 'transport':['Atlas28.Transport'], 'determinant':['Atlas28.Determinant'], 'dimension':['Atlas28.ExactCount'],
           'solution':['Solution']}[stage]
    files={}
    active=set()
    def visit(name):
        if not name.startswith(('Atlas28','ResearchAtlas.','VOA.','Solution')): return
        f=source(name)
        if f in files: return
        if f in active: raise ValueError('cycle at '+name)
        if name.endswith('.Challenge'): raise ValueError('Challenge is imported')
        active.add(f)
        if name.startswith('VOA.'): data=lib[f]
        else:
            options=[d/f for d in (OUT,DRAFT) if (d/f).exists()]
            if len(options)!=1: raise ValueError((name,options))
            data=options[0].read_bytes()
            # In the full upstream topology the same declarations belong
            # to GenIncl. Only the module line differs in this one file.
            if stage=='solution' and not narrow and name=='Atlas28.Arrangement':
                data=data.replace(b'import VOA.Examples.TwoSeriesGenInclPolynomial\n',
                    b'import VOA.Examples.TwoSeriesGenIncl\n')
            if stage=='checked' and DRAFT in options[0].parents: raise ValueError('draft in checked tree')
        text=data.decode()
        for dep in imports(text): visit(dep)
        active.remove(f)
        files[f]=data
    for n in roots: visit(n)
    if stage=='creation':
        if __package__: from .primary import NAME as primary_name,extract as primary
        else: from primary import NAME as primary_name,extract as primary
        if files[primary_name]!=primary(lib): raise ValueError('changed primary source')
    if stage in ('current','conjugation','link','count','factor','coset','transport','dimension','solution'):
        if not port:
            if __package__: from .current_word import NAME,extract
            else: from current_word import NAME,extract
            selection=extract(lib)
        if __package__: from .primary import NAME as primary_name,extract as primary
        else: from primary import NAME as primary_name,extract as primary
        if files[primary_name]!=primary(lib): raise ValueError('changed primary source')
        if files[NAME]!=selection: raise ValueError('changed corrected-word source')
    if source('Atlas28.ConjugationSource') in files:
        if __package__: from .conjugation import NAME as real_name,extract as real_source
        else: from conjugation import NAME as real_name,extract as real_source
        if files[real_name]!=real_source(lib): raise ValueError('changed conjugation source')
    if any(re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by)\b',
                     without_comment(x.decode())) for x in files.values()):
        raise ValueError('inspect proof source')
    total=sum(f.parts[0]=='VOA' for f in files)
    print(stage,'local',len(files)-total,'LeanVOA',total,'upstream digest checks',count)
    if port: print('ported in this closure',len(edits.keys()&files.keys()))
    if directory is None: return files
    dest=(ROOT/'work/cache'/directory).resolve()
    if not dest.is_relative_to((ROOT/'work/cache').resolve()): raise ValueError('outside unit')
    dest.mkdir(parents=True,exist_ok=False)
    for f,data in files.items():
        (dest/f).parent.mkdir(parents=True,exist_ok=True)
        (dest/f).write_bytes(data)
    for n in ('lakefile.toml','lake-manifest.json','lean-toolchain'):
        shutil.copyfile(OUT/n,dest/n)
    # A promoted full solution may also be the checkout's default library.
    # Restore a single independent library entry for smaller stages.
    lake=dest/'lakefile.toml'
    cfg=lake.read_text().split('\n[[lean_lib]]\nname = "Solution"')[0]
    cfg=cfg.replace('defaultTargets = ["Solution"]','defaultTargets = ["Atlas28"]')
    cfg=cfg.replace('allowNonModules = true\nweakLeanArgs = ["-DmaxHeartbeats=2000000"]\n','')
    lake.write_text(cfg.rstrip()+'\n')
    (dest/'VOA').mkdir(exist_ok=True)
    for n in ('LICENSE','NOTICE.md'):
        shutil.copyfile(OUT/'VOA'/n,dest/'VOA'/n)
    if port or stage in ('connection','model','through','virasoro','comparison','residual','top','six','separation','compact'):
        shutil.copyfile(SRC/'port/NOTICE.md',dest/'VOA/PORT.md')
        with (dest/'VOA/NOTICE.md').open('a') as notice:
            notice.write('\nCompatibility edits and provenance are listed in [PORT.md](PORT.md).\n')
        config=dest/'lakefile.toml'
        config.write_text(config.read_text().replace('name = "VOA"\n',
            'name = "VOA"\nallowNonModules = true\nweakLeanArgs = ["-DmaxHeartbeats=2000000"]\n'))
    if stage != 'checked':
        target='Solution' if stage=='solution' else 'Atlas28'
        if target=='Atlas28':
            (dest/'Atlas28.lean').write_text(''.join('import '+n+'\n' for n in roots))
        else:
            (dest/source(TARGET+'Challenge')).write_bytes((SRC/'comparator/Challenge.lean').read_bytes())
            shutil.copyfile(ROOT/'work/comparator.json',dest/'comparator.json')
            shutil.copyfile(entry_file('Audit.lean'),dest/'Audit.lean')
            lakefile=dest/'lakefile.toml'
            lakefile.write_text(lakefile.read_text().replace('defaultTargets = ["Atlas28"]',
                'defaultTargets = ["Solution"]')+'\n[[lean_lib]]\nname = "Solution"\nleanOptions.autoImplicit = false\nleanOptions.relaxedAutoImplicit = false\n')
    if narrow:
        with (dest/'VOA/NOTICE.md').open('a') as f: f.write(NOTICE)
    if stage!='solution':
        (dest/'Audit.lean').write_text(audit_source(files))
    write_readme(dest,stage,roots,total,port or stage in ('connection','model','through','virasoro','comparison','residual','top','six','separation','compact'))
    if overrides:
        # The user may supply a verified local cache. Its package names must match.
        spec=json.loads(Path(overrides).read_text())
        if set(pins)!={pkg['name'] for pkg in spec['packages']}: raise ValueError('override names')
        for p in spec['packages']:
            d=Path(p['dir'])
            if p['type']!='path' or not d.is_absolute() or not d.is_dir(): raise ValueError(d)
            import subprocess
            revision=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
            if revision!=pins[p['name']]: raise ValueError('override revision mismatch '+str(d))
        (dest/'.lake').mkdir()
        shutil.copyfile(overrides,dest/'.lake/package-overrides.json')
    order=['.'.join(f.with_suffix('').parts) for f in files]
    if stage not in ('checked','solution'): order.append('Atlas28')
    (dest/'order.txt').write_text('\n'.join(order)+'\n')
    if narrow:
        if __package__: from .review import include
        else: from review import include
        include(ROOT,dest,files)
    return files

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',choices=['checked','affine','exhaustive','connection','model','two','through','virasoro','comparison','residual','top','six','bottom','separation','compact','zero','creation','current','conjugation','link','arrangement','jet','gordon','count','factor','coset','transport','determinant','dimension','solution'])
    parser.add_argument('--directory',help='new directory name under work/cache')
    parser.add_argument('--overrides',type=Path,help='optional existing package-overrides.json')
    parser.add_argument('--port',action='store_true',help='apply the checked source diff from the Lean 4.37 fork')
    parser.add_argument('--narrow',action='store_true',help='reduce solution --port at the character, current and COne imports')
    args=parser.parse_args()
    project(args.stage,args.directory,args.overrides,args.port,args.narrow)
