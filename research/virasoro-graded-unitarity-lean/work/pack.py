"""Make the small, source-only supplement to the vendored LeanVOA slice."""
import io
import gzip
import tarfile
from hashlib import sha256
from imports import ROOT, source, file, topo

dest = ROOT / 'input/leanvoa'
modules = topo(['VOA.Examples.TwoSeriesGenIncl', 'VOA.Examples.VirasoroLengthTwoLayerPositive'])
# Upstream SHA-256 applies to the complete, unmodified files. Where a file is
# already present unchanged in the bridge snapshot there is no second copy.
def raw(m):
    return (source / file(m)).read_bytes()
def difference(m):
    existing = ROOT / 'output' / file(m)
    return not existing.exists() or raw(m) != existing.read_bytes()
supplement = [m for m in modules if difference(m)]
with gzip.GzipFile(str(dest/'supplement.tar.gz'), mode='wb', mtime=0, compresslevel=6) as gz:
    with tarfile.open(fileobj=gz, mode='w', format=tarfile.USTAR_FORMAT) as a:
        for name in sorted(supplement):
            data=raw(name)
            header=tarfile.TarInfo(str(file(name)))
            header.size=len(data)
            a.addfile(header, io.BytesIO(data))
(dest/'upstream.sha256').write_text(''.join(
    f'{sha256(raw(m)).hexdigest()}  {file(m)}\n' for m in modules))
print(len(modules), 'modules, of which',len(supplement),'in supplemental source archive')
