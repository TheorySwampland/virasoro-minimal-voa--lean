"""Inventory of the LeanVOA dependency closure used by Atlas 28."""
from pathlib import Path
from functools import cache
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
source = ROOT / 'work/cache/leanvoa'
math = Path.home() / '.local/share/lean/mathlib/v4.37.0-rc1'
def file(s):
    return Path(*s.split('.')).with_suffix('.lean')

@cache
def code(s):
    return (source / file(s)).read_text()

@cache
def stripped(s):
    # Nested Lean block comments, followed by line comments.
    text = code(s)
    while '/-' in text:
        t = re.sub(r'/-((?!/-|-/).)*-/', '', text, flags=re.DOTALL)
        if text == t:
            break
        text = t
    return re.sub(r'--.*', '', text)

@cache
def imports(s):
    return re.findall(r'^\s*(?:(?:public|meta)\s+)*import (?:all )?([\w.]+)', stripped(s), flags=re.MULTILINE)

def topo(seeds):
    seen = {}
    def rec(s):
        if s in seen: return
        for i in imports(s):
            if i.startswith('VOA.'): rec(i)
        seen[s]=True
    for s in seeds: rec(s)
    return list(seen)

def summary(seeds):
    t=topo(seeds)
    missing={i for s in t for i in imports(s) if i.startswith('Mathlib') and not (math/file(i)).exists()}
    warnings=[s for s in t if re.search(r'\b(sorry|admit|axiom|native_decide)\b',stripped(s))]
    print('modules', len(t), 'lines', sum(len(code(i).splitlines()) for i in t), 'unresolved Mathlib', sorted(missing), 'check', warnings[:12])
    print('first', t[:4], 'last', t[-1])
    return t

if __name__ == '__main__':
    seeds = ['VOA.Examples.' + s for s in sys.argv[1:]]
    for s in seeds: summary([s])
    if len(seeds)>1: summary(seeds)
