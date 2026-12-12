"""Attach a path-independent copy of the recorded evidence to the exact proof.

Only the narrow solution at the recorded digest can carry the supplied result.
The comparison JSON and all included Lean sources are copied byte for byte.
"""
import csv
from hashlib import sha256
import json
from pathlib import Path
import shutil

if __package__:
    from .review_check import PROOF, verify
else:
    from review_check import PROOF, verify

README = r"""# Atlas 28 · Virasoro graded unitarity

## 定理

[Solution](Solution.lean) 证明 Atlas #28 的原声明
`ResearchAtlas.Atlas0028VirasoroGradedUnitarity.graded_unitary`。固定题面版本为
`72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。对每个奇数 $q\ge 5$ 和所有自然数权 $h$、长度 $p$，简单商在每个滤过步上非退化，在正交于全部严格前步的非零向量上有符号 $(-1)^p$。
[原定义](ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Definition.lean) 保留全部有序字、同权径向根、固定实字的共轭和第二槽反线性。
[题面](ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Challenge.lean) 含原占位，只供比较器独立编译，解答不导入此模块。

[正式报告](evidence/comparator.json) 给出 `accepted`。声明比较、公理检查及默认 Lean 内核重放均成功。此次验收分别编译、导出题面和解答，使用已有 mathlib 缓存，未启用沙箱，未从零构建整树或运行其他内核。
[最终输出](evidence/Final.txt) 列出主定理及关键引理的类型和传递公理。

## Statement and proof

For every odd $q\ge 5$, in every weight and at every filtration step, the plane pairing detects the full homogeneous radial radical on that step. Its real diagonal has sign $(-1)^p$ on nonzero classes orthogonal to all strictly earlier words. The [quotient theorem](Atlas28/Actual.lean) and the [original word statement](Solution.lean) have both been checked.

| Part | Lean proof |
| --- | --- |
| Uniform jet argument and model spectrum | [Poincare](Atlas28/Poincare.lean), [Membership](Atlas28/Membership.lean) |
| Slice detection and strict embedding on the actual affine quotient | [Spectrum](Atlas28/Spectrum.lean), [rank and gap](Atlas28/Rank.lean) |
| Projected square, lowest weight and induction | [Square](Atlas28/Square.lean), [Lowest](Atlas28/Lowest.lean), [Projected](Atlas28/Projected.lean), [Affine](Atlas28/Affine.lean) |
| Current action and real structure | [SimpleAffine](Atlas28/SimpleAffine.lean), [AffineStep](Atlas28/AffineStep.lean), [Conjugation](Atlas28/Conjugation.lean) |
| Coset transfer and parameter identification | [Coset](Atlas28/Coset.lean), [Transport](Atlas28/Transport.lean), [Link](Atlas28/Link.lean) |
| Word evaluation, quotient, plane form | [Moment](Atlas28/Moment.lean), [State](Atlas28/State.lean), [Descent](Atlas28/Descent.lean), [Plane](Atlas28/Plane.lean), [Virasoro](Atlas28/Virasoro.lean) |

## Evidence

The [original Comparator report](evidence/comparator.json) records `accepted`. Statement comparison, the axiom check and replay by the default Lean kernel succeeded. The [audit](evidence/Final.txt) gives the final type and the transitive axioms `propext`, `Classical.choice` and `Quot.sound`. The macOS run used the two precomputed, independent exports. Dependency resolution, builds and exports are therefore marked `skipped` **inside** the Comparator report. The run used incrementally compiled objects and did not use a sandbox, an extra kernel or a clean rebuild.

The [step record](evidence/run.json) gives the export targets, sizes, digests and exit codes. Machine-specific command paths are omitted. [scope.tsv](evidence/scope.tsv) lists the 912 files in the solution import graph. The isolated challenge and [Audit](Audit.lean) are supplied separately. No build cache or generated export stream is required from the authors.

## Reproduction

In an independent environment with the [pinned Lean toolchain](lean-toolchain) and the [locked dependencies](lake-manifest.json), the following commands check the manifest, build the solution, inspect the type and run the Comparator. The first command uses only the Python standard library. A fresh build can be substantial.

```sh
uv run --no-project python verify.py
lake build Solution
lake env lean -j1 Audit.lean
lake comparator --config comparator.json --json
```

The last command uses Lake's normal local sandbox settings. The recorded comparison used `--challenge-from-export` and `--solution-from-export` with the two original streams and `--inadvisably-no-sandbox` on macOS. The file [order.txt](order.txt) gives the dependency order for serial builds. If a local override file is used to share prebuilt dependencies, keep it outside any copy intended for review.

## Attribution

The 866 selected LeanVOA files descend from [Fedor K. Popov and Leonardo Rastelli's LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965), with compatibility work from [jcguu95 and contributors](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1). See the [Apache-2.0 license](VOA/LICENSE), [adaptation notice](VOA/NOTICE.md), [port record](VOA/PORT.md) and [per-file provenance](evidence/origin.tsv). The latter records unchanged release files, ported files, edited proofs and regrouped declarations. This private review copy grants no new public distribution permission for the original proof or the problem statement.
"""

def include(root, dest, tree):
    proof=sha256()
    for f,data in tree.items():
        proof.update(f.as_posix().encode()+b'\0'+data+b'\0')
    if proof.hexdigest()!=PROOF:
        print('different source tree, omitting historical evidence')
        return
    src=root/'work/verification'
    ev=dest/'evidence'
    ev.mkdir()
    for name in ('comparator.json','Final.txt','Actual.txt','Spectrum.txt','Membership.txt',
                 'Transport.txt','Factor.txt','Coset.txt','Rank.txt','AffineStep.txt',
                 'SimpleAffine.txt','Virasoro.txt','Conjugation.txt','Link.txt'):
        shutil.copyfile(src/name,ev/name)
    shutil.copyfile(root/'work/review_check.py',dest/'verify.py')
    report=json.loads((src/'judge.json').read_bytes())
    for r in report['steps']:
        r.pop('arguments')
    (ev/'run.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    names={f.as_posix() for f in tree}
    names.update('.'.join(f.with_suffix('').parts) for f in tree)
    for name in ('scope.tsv','origin.tsv'):
        with (src/name).open(newline='') as inp,(ev/name).open('w',newline='') as out:
            rows=csv.reader(inp,delimiter='\t')
            w=csv.writer(out,delimiter='\t',lineterminator='\n')
            w.writerow(next(rows))
            w.writerows(row for row in rows if row[0] in names)
    (dest/'README.md').write_text(README)
    # The fork notice also describes the unabridged topology. Clarify which
    # topology is present without changing any Lean source or license.
    with (dest/'VOA/PORT.md').open('a') as port:
        port.write('\nThis review tree uses the reduced all-index proof. It retains the grading and quasi-primary portions of VirasoroSelfDual only.\n')
    hashes=[]
    for p in sorted(dest.rglob('*')):
        if not p.is_file() or '.lake' in p.parts:continue
        hashes.append(sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(dest).as_posix())
    (dest/'SHA256SUMS').write_text('\n'.join(hashes)+'\n')
    verify(dest)
