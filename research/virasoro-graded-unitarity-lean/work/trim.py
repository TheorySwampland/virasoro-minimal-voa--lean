"""Compute a minimal import modification for the finite Virasoro endpoint."""
import imports as graph
from imports import ROOT,file
import shutil

out=ROOT/'output'
start='VOA.Examples.VirasoroLengthTwoLayerPositive'
base=graph.topo([start])
original=graph.source
name='VOA.Examples.VirasoroSelfDual'
src = graph.code(name)
line=src.index('/-- **\x60L(c,0)\x60 is self-dual')
trimmed=src[:src.index('import VOA.Modules.StronglyRational')] + """
-- Modified for Atlas 28. Only the grading and quasi-primary lemmas are required
-- here. The separate SelfDual instance and its StronglyRational import are omitted.

""" + src[src.index('namespace VOA\n'):line] + "end VirSimple\n\nend VOA\n"
(out/file(name)).write_text(trimmed)
graph.source=out
for f in (graph.code,graph.stripped,graph.imports): f.cache_clear()
kept=graph.summary([start])
extras=sorted(set(base)-set(kept))
for n in extras:
    path = out/file(n)
    if path.exists() and path.read_bytes()==(original/file(n)).read_bytes():
        dest=ROOT/'work/cache/unused'/file(n)
        dest.parent.mkdir(exist_ok=True,parents=True)
        if not dest.exists(): shutil.move(path,dest)
print('Outside dependency cone:',len(extras))
(ROOT/'work/cache/order.txt').write_text('\n'.join(kept)+'\n')
(ROOT/'work/virasoro.txt').write_text('\n'.join(kept)+'\n')
