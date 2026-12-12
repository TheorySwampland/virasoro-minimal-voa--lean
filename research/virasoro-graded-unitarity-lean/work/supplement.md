# 双语随稿核验说明

## 当前结果

[全参数证明](../output/Solution.lean)与[固定比较器报告](verification/comparator.json)已在本仓 `08155a7ecef45207a471db47d4ee79a17296b27b` 一并保存。原题取 Atlas #28 版本 `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。正式验收针对定理 1.1 的附录 A 原字表述。附录 B 的备选论证、论文其他推论和文字解释均须单独评估。

| 对应处 | 实际 Lean 证据 |
| --- | --- |
| 定理 1.1、(A.1)–(A.2) | [原题两条量词](theorem.md)及[Lean 实录](verification/Final.txt)。不设权或长度上界。 |
| 定理 2.1 | [Transport](verification/Transport.txt) 使用上游 `twoSeries_gradedUnitary_of_socleSpectrum`。完整谱的横截性和秩界用于陪集转移。 |
| 定理 2.2 | [Actual](verification/Actual.txt) 中的 `affine_input` 已无条件证明实际仿射简单商的分级幺正性。 |
| 引理 3.2、(3.2)–(3.5) | [Membership](verification/Membership.txt)、[Spectrum](verification/Spectrum.txt)、[Rank](verification/Rank.txt) 和 [Height](verification/Height.txt) 组合。先构造完整谱，再由非零奇异类推出秩为正，取得同度同电荷的标号。 |
| 第 4、5 节 | [平方和](verification/Audit.txt#L132)、[最低权](verification/Audit.txt#L172)、[定号](verification/Projected.txt)、[归纳](verification/Affine.txt) 由[实际商上的流作用](verification/SimpleAffine.txt)及[仿射接口](verification/AffineStep.txt)实例化。 |
| 第 6 节、(6.1) | [平面配对](../output/Atlas28/Plane.lean)与[真实商同构](../output/Atlas28/Virasoro.lean)保留第二槽共轭和 $(j!)^{-2}$。`on_quotient` 给出逐步非退化与严格前步正交层上的定号。 |

### 中文可用表述

附录 A 的两项字测试已在 Lean 4.37.0-rc1 中对每个奇数 $Q\ge5$ 和所有自然数 $h,p$ 证明。锁定版 Comparator 接受了原声明。声明比较、公理检查和默认 Lean 内核重放均成功。传递公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。题面与解答分别编译和导出，比较使用两份独立导出。在 macOS 上复用了增量构建对象，未启用沙箱，未执行额外内核检查或从零重建整树。

### English wording

Both word tests in Appendix A have been proved in Lean 4.37.0-rc1 for every odd $Q\ge5$ and all nonnegative weights $h$ and filtration indices $p$. The pinned Comparator accepted the original statement. Statement comparison, the axiom check and replay by the default Lean kernel succeeded. The only transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The challenge and solution were compiled and exported separately. The macOS comparison used these independent exports and incrementally built objects. It ran without a sandbox, an additional kernel or a clean rebuild.

## 历史随稿与当前证明

核对的旧随稿为 `sidecar/virasoro-graded-unitarity` 在 `ad2387f78159ac905891be2493cb170ab4fac8df` 的副本。旧包的 13 个证明文件来自 `6b65e3ba4cb15aa0ccd45e5a068aba60a43ddb6e`。它直接证明 $p\le1$ 的全部权或 $h\le3$ 的全部步，并包含需实例化的抽象引理。旧包的 48 项历史公理查询和本次终检的 27 项选查对象不同，两份清单有重叠，不宜相加。原题全称判定依据为本次 `accepted` 的原始 JSON。

13 件旧证明源码在本单元均逐字保留。12 件进入完整解答，另一个 [OneMoment](../output/Atlas28/OneMoment.lean) 留作独立核对。新解答通过实际仿射商、奇异谱、陪集转移和有序字实现将条件全部消去。恢复包包含 866 个实际使用的 LeanVOA 模块。采用 [Popov 与 Rastelli 的原版](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965)和 [jcguu95 等人的兼容分叉](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1)，保留 [Apache-2.0](../output/VOA/LICENSE)、作者声明、改动说明和文件来源表。

旧稿中需要区分历史记录与新结论的地方是 `README.md`、`lean/README.md`、`mapping.md`、`comparison.md`、`tex/problem.tex` 第 63–64 行、`tex/word.tex` 第 54–55 行与 `tex/significance.tex` 第 60–61 行。这里只记录该副本的定位，没有修改旧稿。

## 私有审阅包

在单元根目录执行以下命令即可从已提交源码恢复。`--directory` 采用尚未存在的名字，示例取 `review-copy`。

```sh
uv run --no-project python work/restore.py solution --port --narrow --directory review-copy
uv run --no-project python work/cache/review-copy/verify.py
uv run --no-project python work/archive.py review-copy
```

独立工程位于 `work/cache/review-copy`。压缩包位于 `work/cache/review-copy.tar.gz`，内部顶层名为 `atlas28`。验证脚本只需 Python 标准库。构建和重跑比较器还需要锁定的 Lean、mathlib 及传递依赖。缓存覆盖、编译对象、导出流和私有工作目录均不进入压缩包。包内 `comparator.json` 是配置，`evidence/comparator.json` 才是未经改动的验收结果。未处理原始时间与路径的中间文件只保存在本地工作缓存。

2026-12-12 UTC 用本单元提交 `e4e9903` 的纯源码副本离线恢复，得到的归档与本端 `work/cache/atlas28.tar.gz` 逐字节一致。该归档的 SHA-256 为 `74eef6a9ba81ba51502da24e2d8acc4b460a256852b0ccc1b373f29860c99257`。不同压缩库可能生成不同的压缩字节。核对内部文件可使用包中的 `verify.py`。
