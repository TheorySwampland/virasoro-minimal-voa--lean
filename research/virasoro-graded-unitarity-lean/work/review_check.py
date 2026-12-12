"""Check the contents of the Atlas 28 review directory with Python 3.10+.

This checks stored records and source integrity. It never runs a Lean kernel.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import csv
import json
import re
import sys

NAME = 'ResearchAtlas.Atlas0028VirasoroGradedUnitarity.'
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}
CHALLENGE = 'ba4f25578c174ab59a7bbd449163c93d2863d046eea1471c235d2966e6466d43'
DEFINITION = '0ef24f0930a6dd029356e55b560e7004b88a43349894a25759685fcf2fab459c'
OUTPUT = '04e955dbf2647c966fcffa0817bfe6c56dd81c152e46bb02dcbcaa620b91ed1b'
PROOF = 'ea608908aae7c1759efb1a814cfc9447109a3a0c2583844cad9bae3fec0c216d'
LEAN = 'leanprover/lean4:v4.37.0-rc1'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'

def check(ok, message):
    if not ok:
        raise ValueError(message)

def module(name):
    return name.replace('.', '/') + '.lean'

def verify(root):
    def read(name):
        return (root / name).read_bytes()
    def sha(name):
        return sha256(read(name)).hexdigest()
    def report(name):
        return json.loads(read(name))
    def rows(name):
        with (root / name).open(encoding='utf-8', newline='') as f:
            return list(csv.DictReader(f, delimiter='\t'))

    seen = set()
    for line in read('SHA256SUMS').decode().splitlines():
        h, p = line.split('  ', 1)
        check(not Path(p).is_absolute() and '..' not in Path(p).parts and
              (root/p).resolve().is_relative_to(root.resolve()), 'invalid path in manifest')
        check(p not in seen and sha(p) == h, p)
        seen.add(p)

    pinned = {
        'Audit.lean': '8048c0f45318de4e15494bd81fa4f76eb5d4c641ab6caacb0d4b935204ea725c',
        'evidence/Final.txt': 'e751c928c6850fa3bb1aedcd1a1021445ba4347efe65377015156327c1ec56be',
        'lake-manifest.json': '8affb3d45ad574c7a8b5c3b69c4f6757da40939cfd5ad510034007dbb4df79b4',
        'lakefile.toml': '469e66eec16acddec072873bea5527d0cf716afd3e4f21b223da17b5e17d6a7b',
    }
    for p, h in pinned.items():
        check(p in seen and sha(p) == h, 'record differs '+p)
    check(read('lean-toolchain').decode().strip() == LEAN, 'Lean release')
    pins = {dep['name']: dep['rev'] for dep in report('lake-manifest.json')['packages']}
    check(pins.get('mathlib') == MATHLIB, 'mathlib release')
    ref = module(NAME + 'Challenge')
    definition = module(NAME + 'Definition')
    check(sha(ref) == CHALLENGE and sha(definition) == DEFINITION, 'frozen problem')
    def statement(path):
        text = read(path).decode()
        start = text.index('theorem graded_unitary ')
        return text[start:text.index(':= by', start)]
    check(statement(ref) == statement('Solution.lean'), 'declared statement')
    order = read('order.txt').decode().splitlines()
    check(len(order) == len(set(order)) and order[-1] == 'Solution', 'module order')
    check(NAME+'Challenge' not in order and NAME+'Definition' in order, 'challenge separation')
    check({p for p in seen if p.endswith('.lean')} ==
          {module(name) for name in order} | {'Audit.lean', ref}, 'unexpected Lean file')
    scope = {row['module']: row for row in rows('evidence/scope.tsv')}
    check(set(order) == set(scope), 'scope')
    origin = {row['source']: row for row in rows('evidence/origin.tsv')}
    check(set(origin) == {module(m) for m in order if m.startswith('VOA.')}, 'inventory')
    tree = sha256()
    for name in order:
        p = module(name)
        data = read(p)
        check(p in seen and sha256(data).hexdigest() == scope[name]['sha256'], p)
        check(len(data.splitlines()) == int(scope[name]['source_lines']), 'line count '+p)
        if p in origin:
            check(origin[p]['sha256'] == scope[name]['sha256'], 'provenance '+p)
        tree.update(p.encode() + b'\0' + data + b'\0')
    check(tree.hexdigest() == PROOF, 'solution source tree')

    cfg = report('comparator.json')
    run = report('evidence/run.json')
    check(run['toolchain'] == LEAN, 'recorded toolchain')
    check(run['input'] == {'Challenge.lean': CHALLENGE, 'Definition.lean': DEFINITION}, 'input files')
    check(cfg == run['comparator_config'] and cfg['theorem_names'] == [NAME+'graded_unitary']
          and cfg['definition_names'] == [] and set(cfg['permitted_axioms']) == AXIOMS
          and cfg['solution_module'] == 'Solution' and cfg['challenge_module'] == NAME+'Challenge',
          'comparison target')
    check([s['phase'] for s in run['steps']] == ['statement', 'challenge', 'solution', 'compare'],
          'recorded stages')
    for step in run['steps']:
        expected = (sha256(read(ref) + read(definition)).hexdigest()
                    if step['phase'] in ('statement', 'challenge') else PROOF)
        check(step['exit'] == 0 and step['source_sha256'] == expected, step['phase'])
    check(sha('evidence/comparator.json') == OUTPUT == run['steps'][-1]['output_sha256'],
          'original report checksum')
    raw = report('evidence/comparator.json')
    body = raw['report']
    check(raw['judgement'] == 'accepted' and raw['sandboxed'] is False, 'recorded outcome')
    check(body['config'] == cfg, 'recorded comparison target')
    for key in ('compare_statements', 'check_axioms'):
        check(body[key]['judgement'] == 'success', key)
    check(set(body['kernel_reports']) == {'Lean default'}
          and body['kernel_reports']['Lean default']['judgement'] == 'success', 'kernel')
    for key in ('resolve_dependencies','build_challenge','build_solution','export_challenge','export_solution'):
        check(body[key]['judgement'] == 'skipped', key)
    final = read('evidence/Final.txt').decode()
    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", final)
    axioms = {key: {s.strip() for s in v.split(',')} for key, v in matches}
    check(axioms.get(NAME+'graded_unitary') == AXIOMS, 'transitive axioms')
    check(len(axioms) == 27 and all(a <= AXIOMS for a in axioms.values()), 'audit scope')
    print('Verified file hashes', len(seen), 'solution modules', len(scope))
    print('LeanVOA', len(origin), dict(Counter(row['kind'] for row in origin.values())))
    print('Recorded judgement', raw['judgement'], 'by Lean default, sandboxed', raw['sandboxed'])
    print('This integrity check did not execute Lean.')

if __name__ == '__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
