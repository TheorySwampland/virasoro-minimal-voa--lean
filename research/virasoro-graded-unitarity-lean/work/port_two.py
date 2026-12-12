"""Apply only the maintained fork edits that affect the short Virasoro tree."""
from pathlib import Path
from restore import ROOT,OUT,check_files,upstream,port_snapshot,source
from partition import UNITARITY
import argparse

scope={source(m) for m in (ROOT/'work/virasoro.txt').read_text().splitlines()}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    check_files()
    base=upstream()
    port,edits=port_snapshot(base)
    for n in sorted(scope & edits.keys()):
        if n==UNITARITY: continue  # checked with the partition script
        path=OUT/n
        if opts.write:
            if path.read_bytes() not in (base[n],port[n]):
                raise ValueError(f'unexpected changes in {n}')
            path.write_bytes(port[n])
        if path.read_bytes()!=port[n]: raise ValueError(n)
        print('matched',n)
