"""Check the 26 additional upstream modules used by the small affine entry.

No compilation or network access. Only --install writes the new sources,
with no overwrites, after success on the short Virasoro set.
"""
import argparse
from restore import ROOT,OUT,source,project,digest
from segment import approved,current,remaining

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--install',action='store_true')
    opts=parser.parse_args()
    short={source(n) for n in approved}
    expected={source(n) for n in current}
    if len(short)!=115 or len(expected)!=26 or short&expected:
        raise ValueError('check manifest')
    files=project('current')
    voa={p:d for p,d in files.items() if p.parts[0]=='VOA'}
    if set(voa)-short!=expected: raise ValueError('changed upstream graph')
    for path,data in voa.items():
        dst=OUT/path
        if dst.exists() or path in short:
            if dst.read_bytes()!=data: raise ValueError(path)
    if opts.install:
        if remaining(): raise ValueError('finish the Virasoro window first')
        for path,data in voa.items():
            if path in short or (OUT/path).exists(): continue
            (OUT/path).parent.mkdir(parents=True,exist_ok=True)
            with (OUT/path).open('xb') as f: f.write(data)
    print('common',len(set(voa)&short),'additional',len(expected),
          'source lines',sum(len(voa[p].splitlines()) for p in expected),
          'installed',sum((OUT/p).exists() for p in expected))

if __name__=='__main__': main()
