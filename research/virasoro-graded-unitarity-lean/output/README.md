# Atlas 28 全参数 Lean 证明

默认入口 [Solution.lean](Solution.lean) 证明 `ResearchAtlas.Atlas0028VirasoroGradedUnitarity.graded_unitary`。对每个奇数 $q\ge 5$、所有自然数权 $h$ 和滤过步 $p$，原题的两个平面测试均成立。[同权商版本](../work/verification/Actual.txt) 也已单独证明。请见[完整定理及用语](../work/theorem.md)、[实际类型与公理](../work/verification/Final.txt)和[核验记录](../work/STATE.md)。

[原定义](ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Definition.lean) 与 72201c4 逐字一致。本目录没有含占位的题面模块。[Audit.lean](Audit.lean) 只导入解答，核查最终定理与关键中间引理。[Atlas28.lean](Atlas28.lean) 是早期抽象组件的单独入口，只依赖 mathlib 和题面定义。其中关于草稿的注释保留了该阶段的状态，具体简单商的应用现已在 [Actual](Atlas28/Actual.lean) 通过。

恢复最小交付工程请在单元根目录运行 `uv run --no-project python work/restore.py solution --port --narrow --directory reproduce`。该命令仅写入新的 `work/cache/reproduce`。独立环境中可在生成目录内运行 `lake build Solution`、`lake env lean -j1 Audit.lean` 和 `lake comparator --config comparator.json --json`。本机遵守[队列约定](../ENTRY.md)，复用缓存和双导出验证的步骤见[恢复说明](../work/README.md)。

[Comparator](../work/verification/comparator.json) 对原题给出 **`accepted`**。声明比较、公理检查及默认 Lean 内核验证均成功。使用缓存增量编译和[两份独立导出](../work/verification/judge.json)，本机未启用沙箱或进行完整清洁重建。

## 核查入口

| 模块 | 结论与检验 |
| --- | --- |
| [Actual](Atlas28/Actual.lean) | [无条件仿射分级幺正性、Virasoro 分级幺正性与商上两项结论](../work/verification/Actual.txt)。原代表元版本见 [Solution](Solution.lean)。 |
| [Spectrum](Atlas28/Spectrum.lean) | [实际奇异谱](../work/verification/Spectrum.txt)，切片检测、严格性、模型谱以及向实际简单商的回拉。 |
| [Membership](Atlas28/Membership.lean) | [模型中的秩界与横截性](../work/verification/Membership.txt)。所有正次数统一使用全参数射流引理。 |
| [Transport](Atlas28/Transport.lean) | [由完整奇异谱得到原题](../work/verification/Transport.txt)。同一谱的秩界给出仿射正性，横截性与秩界共同给出陪集转移。 |
| [Coset](Atlas28/Coset.lean) | [陪集转移两端的定义相等](../work/verification/Coset.txt)，包括紧实结构、两套滤过和辅助因子的无条件分级幺正性。 |
| [Factor](Atlas28/Factor.lean) | [陪集的第一因子](../work/verification/Factor.txt)。全部整数流模与原仿射商的流模按定义相等，实结构相容。 |
| [Link](Atlas28/Link.lean) | [从两项上游输入到原结论](../work/verification/Link.txt)，固定 `twoSeriesLevels (t+1)`，包含指标一。两个输入分别是奇异秩界和陪集转移。 |
| [ExactCount](Atlas28/ExactCount.lean) | [精确的滤过维数](../work/verification/ExactCount.txt)，所有奇数 $q\ge5$ 及全部 $h,p$，在题面同权径向根所定义的商上。 |
| [Determinant](Atlas28/Determinant.lean) | [原题中心荷的 Kac 行列式](../work/verification/Determinant.txt)，所有正参数、任意复最高权和所有相对层数。 |
| [Count](Atlas28/Count.lean) | [商维数与奇异标号](../work/verification/Count.txt)给出每步以及全商的维数上界。逐权总维数下界与逐步等式等价。 |
| [Gordon](Atlas28/Gordon.lean) | [统一长度界](../work/verification/Gordon.txt)给出所有奇数 $q=2n+3\ge5$ 在 $nh<p(p+n)$ 及更精细的分段界下的原题结论。 |
| [Poincare](Atlas28/Poincare.lean) | [射流理想的 Poincaré 引理](../work/verification/Poincare.txt)对所有正指标和任意截断、次数、权成立。 |
| [Arrangement](Atlas28/Arrangement.lean) | [全指标排列理想包含](../work/verification/Arrangement.txt)包含零变量，不限制多项式次数和截断。 |
| [Six](Atlas28/Six.lean) | [权至七的原结论](../work/verification/Six.txt)覆盖所有奇数 $q\ge5$、任意步，含行列式为零的两个边界值。 |
| [Residual](Atlas28/Residual.lean) | [全题的实准初级判据](../work/verification/Residual.txt)排除重复步与奇数顶层，给出与原题的双向等价。 |
| [Top](Atlas28/Top.lean) | [局部平面转移与顶层公式](../work/verification/Top.txt)适用于每个正长度。 |
| [Conjugation](Atlas28/Conjugation.lean) | [商上的实结构与唯一性](../work/verification/Conjugation.txt)适用于每个实非临界等级。在正边界指标，只需奇异秩界便得到仿射分级幺正性。 |
| [Rank](Atlas28/Rank.lean) | [分次商与秩界](../work/verification/Rank.txt)从实际奇异子空间的秩上界推出严格高度不等式。 |
| [AffineStep](Atlas28/AffineStep.lean) | [实际仿射商的定号](../work/verification/AffineStep.txt)列明等级、共轭、奇异符号三个输入。[SimpleAffine](Atlas28/SimpleAffine.lean) 通过 [九项公理检查](../work/verification/SimpleAffine.txt)。 |
| [ThroughTwo](Atlas28/ThroughTwo.lean) | [两条原结论及商上版本](../work/verification/ThroughTwo.txt)已在全部奇数 $q\ge5$、所有权的 $p\le2$ 或 $\lfloor h/2\rfloor<p$ 上通过，特别包括 $h\le5$ 的所有步。使用 115 个上游文件。 |
| [Comparison](Atlas28/Comparison.lean) | [双向比较](../work/verification/Comparison.txt)证明 LeanVOA 的全参数 `VirGradedUnitary` 恰等价于所有权和滤过步的两项原题结论。 |
| [Quasi](Atlas28/Quasi.lean) | [准初级判据](../work/verification/Quasi.txt)证明对每个长度上界只需定号被 $L_1$ 消去的径向层向量。 |
| [Virasoro](Atlas28/Virasoro.lean) | [实际商到原题](../work/verification/Virasoro.txt)在所有权和步上成立。这里用到的 `VirGradedUnitary` 已由 [virasoro_input](../work/verification/Actual.txt) 给出。 |
| [OneMoment](Atlas28/OneMoment.lean) | [原题两项测试](../work/verification/OneMoment.txt)已覆盖全部 $q\ge5$ 的 $p\le1$ 和 $h\le3$ 两个范围的并集。 |
| [Exhaustive](Atlas28/Exhaustive.lean) | [任意参数的零测试等价](../work/verification/Exhaustive.txt)。$p\ge\lfloor h/2\rfloor$ 时给出原题第一条，$p>\lfloor h/2\rfloor$ 时给出两条。该独立入口另用 LeanVOA 的 14 个原文件。 |
| [Descent](Atlas28/Descent.lean) | [商与实结构](../work/verification/Descent.txt)证明原题的两个代表元测试与相应商上命题等价，平面型在整个同权商上非退化。 |
| [Bridge](Atlas28/Bridge.lean) | [联合审计](../work/verification/Audit.txt)给出 `RealVacuum.of_radial` 的全部参数，含表示、真空、双线性型、共轭与径向分层符号。 |
| [Connection](Atlas28/Connection.lean) | [上游分级幺正性的两个连接](../work/verification/Connection.txt)逐项列出所需的输入。独立入口使用 11 个上游模块。 |
| [Boundary](Atlas28/Boundary.lean) | [字步比较与商](../work/verification/Boundary.txt)涵盖任意顺序、齐次根、奇参数指标和中心荷。 |
| [Symbol](Atlas28/Symbol.lean) | [分次商非零奇异符号](../work/verification/Symbol.txt)从代表元和秩上界推出严格间隙。 |
| [Realization](Atlas28/Realization.lean) | [同权商的线性同构](../work/verification/Realization.txt)逐一核对词向量、两个滤过步、实结构、两种型及当前流与转移定理的合成条件。 |
| [Bottom](Atlas28/Bottom.lean) | [最低权与正流核](../work/verification/Bottom.txt)直接在非零分次流稳定子空间中选出被正流消去的非零向量。 |
| [Separation](Atlas28/Separation.lean) | [逐权分离和正流核](../work/verification/Separation.txt)直接使用简单商上规范化的完全不变型。 |
| [Compact](Atlas28/Compact.lean) | [双线性型对称、共轭相容与对合](../work/verification/Compact.txt)只用负流生成、流的伴随、真空和实结构对流的作用。 |
| [Projected](Atlas28/Projected.lean) | [单层定号](../work/verification/Projected.txt)从投影流代数、低权符号与两个特殊分支的条件得到正性。 |
| [Affine](Atlas28/Affine.lean) | [逐权归纳](../work/verification/Affine.txt)列出 `CurrentData` 的所有字段，证明每个整数权上的每步分离性与每层符号。 |
| [Height](Atlas28/Height.lean) | [秩界推论](../work/verification/Height.txt)把奇异空间的秩上界转成非零向量的整自旋和严格 Casimir 界。 |
| [SugawaraSum](Atlas28/SugawaraSum.lean) | [零模计算](../work/verification/SugawaraSum.txt)在任意齐次提升上保留全部正模、水平 Casimir 和零模系数，沿交织映射下降。 |

## 依赖和归属

[工具链](lean-toolchain)固定 Lean 4.37.0-rc1，[Lake 锁文件](lake-manifest.json)固定 mathlib 31ce06ea 和传递依赖。独立重建、选择共享缓存和单队列约束见[恢复说明](../work/README.md)。纯 mathlib 部分的默认入口不需要编译下方保留的整个上游目录。

[VOA](VOA/) 保存所需的 LeanVOA 源码选集。原作 Fedor K. Popov、Leonardo Rastelli，使用 [Apache-2.0](VOA/LICENSE)，逐文件作者和改动见原文件头、[归属说明](VOA/NOTICE.md)与[输入快照](../input/README.md)。抽象组件借用的定义和引理逐个在文件头注明。为了保留所有输入，单元还含完整转移的原版源码差额及另一个版本的兼容改动。

[中英文论证对照](../work/transition.md)和[英文证明说明](../work/argument.md)区分原题、上游转移定理和本地新增引理。
