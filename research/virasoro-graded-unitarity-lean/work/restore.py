"""Materialize one Atlas 28 source tree inside the unit. Never builds it."""
from pathlib import Path
from hashlib import sha256
import argparse, io, json, re, shutil, tarfile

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
    if signature(DRAFT/'Solution.lean')!=signature(SRC/'comparator/Challenge.lean'):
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
        if n not in data: data[n]=(OUT/n).read_bytes()
        if digest(data[n])!=h: raise ValueError(f'upstream digest mismatch for {n}')
    return data

def without_comment(text):
    text=re.sub(r'--[^\n]*','',text)
    # Recognize nested blocks before checking commands.
    while '/-' in text:
        v=re.sub(r'/-((?!/-|-/).)*-/', '',text,flags=re.DOTALL)
        if v==text: break
        text=v
    return text

def imports(text):
    return re.findall(r'^\s*(?:(?:public|meta)\s+)*import (?:all )?([\w.]+)',
                      without_comment(text),flags=re.MULTILINE)

def project(stage, directory=None, overrides=None):
    pins=check_files()
    lib=upstream()
    if stage == 'two':
        # Only here is the self-duality import pruned. Use the original for
        # all other upstream users, in particular the full transfer.
        path=Path('VOA/Examples/VirasoroSelfDual.lean')
        lib[path]=(OUT/path).read_bytes()
    roots={'checked':['Atlas28'], 'two':['Atlas28.ThroughTwo'],
           'affine':['Atlas28.Affine','Atlas28.Height','Atlas28.SugawaraSum'],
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
            if stage=='checked' and DRAFT in options[0].parents: raise ValueError('draft in checked tree')
        text=data.decode()
        for dep in imports(text): visit(dep)
        active.remove(f)
        files[f]=data
    for n in roots: visit(n)
    if any(re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by)\b',
                     without_comment(x.decode())) for f,x in files.items() if f.parts[0]!='VOA'):
        raise ValueError('inspect local proof source')
    total=sum(f.parts[0]=='VOA' for f in files)
    print(stage,'local',len(files)-total,'LeanVOA',total,'upstream digest checks',len(lib))
    if directory is None: return files
    dest=(ROOT/'work/cache'/directory).resolve()
    if not dest.is_relative_to((ROOT/'work/cache').resolve()): raise ValueError('outside unit')
    dest.mkdir(parents=True,exist_ok=False)
    for f,data in files.items():
        (dest/f).parent.mkdir(parents=True,exist_ok=True)
        (dest/f).write_bytes(data)
    for n in ('lakefile.toml','lake-manifest.json','lean-toolchain'):
        shutil.copyfile(OUT/n,dest/n)
    (dest/'VOA').mkdir(exist_ok=True)
    for n in ('LICENSE','NOTICE.md'):
        shutil.copyfile(OUT/'VOA'/n,dest/'VOA'/n)
    if stage != 'checked':
        target='Solution' if stage=='solution' else 'Atlas28'
        if target=='Atlas28':
            (dest/'Atlas28.lean').write_text(''.join('import '+n+'\n' for n in roots))
        else:
            (dest/source(TARGET+'Challenge')).write_bytes((SRC/'comparator/Challenge.lean').read_bytes())
            shutil.copyfile(ROOT/'work/comparator.json',dest/'comparator.json')
            shutil.copyfile(DRAFT/'Audit.lean',dest/'Audit.lean')
            lakefile=dest/'lakefile.toml'
            lakefile.write_text(lakefile.read_text().replace('defaultTargets = ["Atlas28"]',
                'defaultTargets = ["Solution"]')+'\n[[lean_lib]]\nname = "Solution"\n')
    else:
        shutil.copyfile(ROOT/'work/Audit.lean',dest/'Audit.lean')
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
    (dest/'order.txt').write_text(''.join('.'.join(f.with_suffix('').parts)+'\n' for f in files))
    return files

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',choices=['checked','affine','two','solution'])
    parser.add_argument('--directory',help='new directory name under work/cache')
    parser.add_argument('--overrides',type=Path,help='optional existing package-overrides.json')
    args=parser.parse_args()
    project(args.stage,args.directory,args.overrides)
