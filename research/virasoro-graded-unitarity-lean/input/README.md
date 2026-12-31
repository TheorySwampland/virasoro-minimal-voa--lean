# 输入与证据

* [Lean 原题](comparator/Challenge.lean)与[定义](comparator/Definition.lean)取自 [research-atlas-comparator](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b) 的 `lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/`，连同[文字说明](comparator/statement.md)、[原题来源](comparator/entry.md)、原工具链及 Lake 文件一并保留，其中的链接与仓库地址已按现址更新。原题文件只用于核对。输出项目只取 `Definition.lean`。
* [Atlas 文本](atlas/problem.md)与 [20261211-filtered-sign](atlas/attempt/20261211-filtered-sign/ATTEMPT.md) 来自 [research-atlas-cache@3b2c24f](https://github.com/TheorySwampland/research-atlas-cache/tree/3b2c24f57bdceb0c8ec527e645aa81baaaf49221/problem/0028-virasoro-graded-unitarity)。其中的数学论证作为待形式化的候选。旧探索单元没有可直接导入的同题 Lean 模块。
* [接口审查](review/virasoro-update.md)及[证明审查](review/virasoro-proof.md)是 2026-12-12 从 `research-task/task/research-swarm/lean/review/` 读取的独立快照，按 [SHA-256](SHA256) 固定。原材料中的链接已按现址更新。
* Fedor K. Popov 与 Leonardo Rastelli 的 [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965)，[原版说明](leanvoa/README.md)、[Apache-2.0 许可](leanvoa/LICENSE)、[依赖](leanvoa/lake-manifest.json)和[论文 v5](https://arxiv.org/abs/2611.06616v5)。保留原文件版权与作者。其全参数转移需要简单仿射商分级幺正性。原工程 Lean 4.35.0-rc3 和 mathlib `b63f6e8a68d220e3b3bc4f3792bb53650d375f24`，本单元按 Comparator 锁定 Lean 4.37.0-rc1 和 mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。
* 2026-12-12 核对公开默认分支和本机 `review/upstream.md`、`screen/upstream.md` 的检索记录。[OpenAI](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/RepresentationTheory/VertexAlgebra/MinimalComparator.lean#L676-L686) 的最小顶点代数结论已有幺正性输入。[Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 与 [Google DeepMind](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 的项目和题录检索未发现该全题证明。查重范围限当时可见的题录、声明、路径和关联论文，不据此断言不存在其他结果。

## 离线恢复

[LeanVOA 源码清单](leanvoa/upstream.sha256)按依赖顺序列出 1,302 个原文件及 SHA-256。短入口保留 103 个未改原件。另存两个只改导入的文件的原件 [Arithmetic](leanvoa/VirasoroLengthTwoArithmetic.lean) 和 [Towers](leanvoa/VirasoroLengthTwoTowers.lean)。[补充源码](leanvoa/supplement.tar.gz)只含余下 1,197 个原版 Lean 文件，包括删节前的 `VirasoroSelfDual.lean`、拆分前的 `InvariantFormRadical.lean`、`GradedUnitarity.lean` 及另六个移植前的原版模块。三处合用可以离线恢复原依赖闭包，仍需所选工具链和 mathlib 缓存。归档不含可执行文件、编译产物、私有路径或无关的 MoonshineCFSG 工程。

上游原始提交的 [GitHub 归档](https://codeload.github.com/Fedor-Popov/Lean_VOA/tar.gz/faedf8eb9e3fe275d3ac09e645aac694e496e965)在本次下载中的 SHA-256 为 `dd36f0f9d5490b5d870da0b08ef930cb82c6675e41e2f808361c84513f07f129`。单个模块以源码清单核验。原作者和许可见 [LICENSE](leanvoa/LICENSE) 与各源码文件头。

## Lean 4.37 兼容改动

2026-12-12 UTC 另核对 [jcguu95/Lean_VOA@72b113f9](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1)。该分叉沿用原作者的 [Apache-2.0 许可证](leanvoa/LICENSE)，许可文件逐字相同。见[改动归属](port/NOTICE.md)、[分叉说明](port/README.md)、[分叉构建文件](port/lakefile.lean)、[依赖锁](port/lake-manifest.json)及[上游自报审计](port/geometric-verification.json)。作者报告针对 `ff3aef63` 的受维护入口，使用同版 Lean，但 mathlib 和 batteries 均与 #28 锁定版不同。不能据此推定 #28 通过了逐项公理检查或 Comparator。

分叉将原文件迁到 `VOA.Maintained`，原路径多为转发模块。[源码对应表](port/source.tsv)按行列出原路径、迁移后路径、分叉的 Git blob ID。[源码改动](port/change.json)仅保存原模块名下的差分，每组依次是原文件的起始行号、改前文本及改后文本。1,302 个文件中，除导入改名外仅 101 个有正文改动，共 154 处。可从未改动的原始输入复原全部分叉文件并逐个对照 Git blob，验证脚本见[恢复说明](../work/README.md)。不需要引入该分叉的 TauCeti 和 Moonshine 几何工程。

长度二路径涉及的 7 个正文变化是 `GradedUnitarity`、`InvariantFormCanonicalPStep`、`VirasoroFockConjugation`、`VirasoroGrading`、`VirasoroLengthTwoLayerPositive`、`VirasoroLengthTwoSpanning`、`VirasoroSpanning`。内容包括新正交 API、幂作用展开、空集合包含、实例参数和生成集合的非可计算性标记。全题路径涉及 100 个改动文件。原转移定理 `twoSeries_gradedUnitary_of_affine_final` 仍以仿射分级幺正性为前提。
