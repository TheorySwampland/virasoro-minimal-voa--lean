"""Cross-check the delivered sources and records without Lean or a build cache.

The lexical scan is informational. Only an actual Lean invocation or kernel
replay checks proofs. This program does not recreate a missing judgement.
"""
from collections import Counter
import csv
import json
from pathlib import Path
import re
from restore import ROOT, OUT, SRC, TARGET, check_files, project, source, digest, without_comment

records = ROOT / 'work/verification'

def table(name):
    with (records/name).open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))

def json_file(name):
    return json.loads((records/name).read_text())

def main():
    check_files()
    tree = project('solution', port=True, narrow=True)
    issues = []
    for p, data in tree.items():
        code = without_comment(data.decode())
        tokens = set(re.findall(r'\b(?:axiom|sorry|admit|native_decide|unsafe|implemented_by|extern|sorryAx|ofReduceBool|ofReduceNat)\b', code))
        if tokens:
            issues.append((str(p), sorted(tokens)))
    print('source scan', issues)
    scope = {source(row['module']): row for row in table('scope.tsv')}
    origin = {Path(row['source']): row for row in table('origin.tsv')}
    if set(origin) != {p for p in scope if p.parts[0] == 'VOA'}:
        raise ValueError('mismatched provenance inventory')
    for p, row in scope.items():
        data = (OUT/p).read_bytes()
        if digest(data) != row['sha256'] or len(data.splitlines()) != int(row['source_lines']):
            raise ValueError('source differs from recorded check '+str(p))
        if p in origin and digest(data) != origin[p]['sha256']:
            raise ValueError('source differs from provenance record '+str(p))
        if p in tree and data != tree[p]:
            raise ValueError('restored source differs '+str(p))
    pending = [p for p in tree if p not in scope]
    print('solution files', len(tree), 'outside recorded scope', len(pending))
    print('LeanVOA files in solution', dict(Counter(origin[p]['kind'] for p in tree if p in origin)))
    report = json_file('judge.json')
    if report['comparator_config'] != json.loads((ROOT/'work/comparator.json').read_text()):
        raise ValueError('comparison configuration differs')
    if report['toolchain'] != (OUT/'lean-toolchain').read_text().strip():
        raise ValueError('toolchain differs')
    inputs = [(SRC/'comparator'/p).read_bytes() for p in ('Challenge.lean','Definition.lean')]
    if [report['input'][k] for k in ('Challenge.lean','Definition.lean')] != list(map(digest, inputs)):
        raise ValueError('comparison source differs')
    proof = digest(b''.join(str(f).encode()+b'\0'+data+b'\0' for f, data in tree.items()))
    stamp = digest(b''.join(inputs))
    last = {r['phase']: r for r in report['steps']}
    for phase, row in last.items():
        if row['source_sha256'] != (stamp if phase in ('statement','challenge') else proof):
            raise ValueError('source digest differs for '+phase)
    print('last exit codes', {k: r['exit'] for k,r in last.items()})
    if 'compare' not in last:
        print('no recorded comparison')
        return
    if pending or set(last) != {'statement','challenge','solution','compare'}:
        raise ValueError('incomplete evidence')
    if digest((records/'comparator.json').read_bytes()) != last['compare']['output_sha256']:
        raise ValueError('comparison result differs')
    theorem = TARGET+'graded_unitary'
    final = (records/'Final.txt').read_text()
    match = re.search("'"+re.escape(theorem)+r"' depends on axioms:\s*\[([^\]]*)\]",final)
    if not match:
        raise ValueError('no recorded axiom report')
    axioms = [a.strip() for a in match[1].split(',')]
    print('recorded transitive axioms', axioms)
    expected = {'propext','Quot.sound','Classical.choice'}
    cfg = report['comparator_config']
    if set(axioms) != expected or set(cfg['permitted_axioms']) != expected:
        raise ValueError('different axiom set')
    if cfg['theorem_names'] != [theorem] or cfg['definition_names']:
        raise ValueError('different challenge targets')
    raw = json_file('comparator.json')
    body = raw['report']
    if body['config'] != cfg:
        raise ValueError('configuration mismatch')
    checks = {key: body[key]['judgement'] for key in ('compare_statements','check_axioms')}
    checks.update({key: v['judgement'] for key, v in body['kernel_reports'].items()})
    if raw['judgement'] == 'accepted':
        if any(row['exit'] != 0 for row in last.values()):
            raise ValueError('failed recorded stage')
        if 'Lean default' not in checks or set(checks.values()) != {'success'}:
            raise ValueError('inconsistent comparator report')
    print('recorded comparator judgement', raw['judgement'], 'sandboxed', raw['sandboxed'], checks)

if __name__ == '__main__':
    main()
