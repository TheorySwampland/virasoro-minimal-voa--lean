"""Package an already restored Atlas 28 review tree without build caches.

The archive includes exactly the review manifest and the files it hashes.
No export stream, package override, lock file or machine metadata is copied.
"""
import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile
from review_check import verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', help='a restored solution directory under work/cache')
    args = parser.parse_args()
    base = (Path(__file__).resolve().parent / 'cache').resolve()
    src = (base / args.directory).resolve()
    if not src.is_dir() or src.parent != base:
        parser.error('choose a restored directory immediately under work/cache')
    verify(src)
    paths = [line.split('  ',1)[1] for line in
             (src/'SHA256SUMS').read_text().splitlines()] + ['SHA256SUMS']
    paths.sort()
    for path in paths:
        p = src/path
        if p.is_symlink() or not p.is_file() or '.lake' in p.parts:
            raise ValueError(p)
    dest = base / (src.name+'.tar.gz')
    with dest.open('xb') as f, gzip.GzipFile(filename='', mode='wb', fileobj=f, mtime=0) as z:
        with tarfile.open(fileobj=z, mode='w', format=tarfile.PAX_FORMAT) as tar:
            for path in paths:
                b = (src/path).read_bytes()
                member = tarfile.TarInfo('atlas28/'+path)
                member.size = len(b)
                member.mode = 0o644
                tar.addfile(member, io.BytesIO(b))
    with tarfile.open(dest) as tar:
        if tar.getnames() != ['atlas28/'+p for p in paths]:
            raise ValueError('unexpected archive member')
        for m, path in zip(tar, paths):
            if not m.isfile() or tar.extractfile(m).read() != (src/path).read_bytes():
                raise ValueError('archive differs from source '+path)
    print(dest.name, dest.stat().st_size, 'bytes', len(paths), 'files',
          hashlib.sha256(dest.read_bytes()).hexdigest())

if __name__ == '__main__':
    main()
