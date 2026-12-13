# 接续状态

[原题完整声明](theorem.md)已在锁定版 Lean 编译通过。[解答](../output/Solution.lean)对每个奇数 $q\ge5$ 和所有自然数 $h,p$ 成立。[终检](verification/Final.txt)中原题的传递公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。**[Comparator 原始判定](verification/comparator.json)为 `accepted`。** 采用锁定工具链的独立双导出和默认内核，未启用沙箱，无整树重编。

## 当前入口

* [Actual](verification/Actual.txt) 给出无条件仿射、Virasoro 分级幺正性和完整同权商版本。[Solution](../output/Solution.lean) 直接调用 [Link.from_rank](../output/Atlas28/Link.lean) 及已证明的两个输入，所有字量词、两种长度条件和第二槽共轭均保留。
* [Spectrum](verification/Spectrum.txt) 通过切片检测、严格模型、[统一射流引理](verification/Poincare.txt)和[模型谱](verification/Membership.txt)构造完整奇异谱。只取秩界即得 [SimpleAffine.of_rank](verification/Rank.txt) 的输入，横截性和秩界共同服务于[陪集转移](verification/Transport.txt)。[第一因子](verification/Factor.txt) 与[两端同一性](verification/Coset.txt)核对实际作用、双线性型、修正滤过和实结构。
* [中英文原稿对应](transition.md)、[英文论证](argument.md)、[上游索引](source.md)、[逐文件归属](verification/origin.tsv)、[实际编译范围](verification/scope.tsv)、[逐次用时](verification/build.tsv)及[恢复说明](README.md)均可独立查阅。原题工程的入口为 `solution --port --narrow`。下面各阶段按当时的实际状态保留，较早的范围与待办只对应当时的节点。

## 2026-12-12 UTC

* 03:22 开始。核对题面、原稿、审查及网上源码。首批使用本机固定 mathlib 路径覆盖，未找到现成 LeanVOA olean。原题定义单独由 Lake 编译成功，2.8 秒，2,029 个任务只新构建 1 个。
* `TwoSeriesGenIncl` 的原始源码闭包为 1,300 模块、370,050 行。并入 `VirasoroLengthTwoLayerPositive`、`VirasoroUniversalPairing`、`VirasoroFiltrationTranslation` 及 `AffineSl2BelowCriticalNoWall` 为 1,302 模块、370,972 行。静态扫描未见缺失的 mathlib 导入，不能据此确认可编译或公理依赖。
* 先核对长度二入口。原始 166 模块、63,547 行。将 `VirasoroSelfDual` 限于 `virasoroSimple_grading_one`、`virasoroSimple_qp` 两条原引理，去掉无关的 `StronglyRational` 依赖，得到[114 个模块](virasoro.txt)、43,967 行。完整转移需重新评估其他模块对原自对偶定理的引用。
* 03:27 首个上游模块 `Virasoro` 在 4.37.0-rc1 编译通过。Lake 3,323 个任务仅新构建该项。Lean 耗时 4.0 秒，含 Lake 10.37 秒，最大驻留 1,594,015,744 字节，弃用提示涉及旧导入、`Module.End.mul_apply`、`if_pos` 等。第二个模块直接 Lean 用时 3.45 秒，连排队 42.71 秒，最大驻留 1,530,773,504 字节。后续按模块释放锁，明细暂记在 `work/cache/build.tsv`。共享账号的消耗不可按本端用量统计。

## 任务

* 由 `vacuumMoment` 递归推出对任意模字的配对。线性延拓至 `State` 并核对实结构、简单商和同权 `NullAt`。
* 从逐层径向符号推出平面型结论。先接 LeanVOA 已证明的 $p\le2$，再接全参数转移。
* 逐项建立仿射平方和、最低权、奇异向量高度、分层归纳与实际简单商的对应，消除转移的仿射前提。
* 逐项核对类型与公理，完整解答就绪后才对锁定题面运行 Comparator。大型入口按协调窗口安排。

## 03:52 UTC 接续

* `7c18eb2`、`a6d415c`、`7aecda7`、`a542529` 中的 Moment、State、Square、Plane、Shift、WordFinite、Bridge、Lowest 已分别编译。见[对应表](transition.md)。其中 `RealVacuum.of_radial` 已给原题两个结论的条件转接，保留表示和径向符号输入。并未证明全参数径向符号。
* 本轮已编译原版 LeanVOA 的三个基础模块。114 个模块的局部入口尚未建完。03:50:42 按协调端指令改为 `research-task/.state/lock/lean.lock` 单队列、低优先级，一次仅允许必要短验收。此前 `SquareProjection` 的旧队列项在确认未启动 Lean 后撤回，未停止任何已运行的编译。暂缓上游整套构建和 Comparator 重放。草稿保留未来接合点。
* `draft/Atlas28` 保存尚未核验的上游实例化。当前没有通过 Comparator 的解答。切勿把上游 `hA` 或本单元 `CurrentData` 当作免费输入。

## 04:18 UTC 接续

* `Atlas28.OneMoment` 单模块在 4.37.0-rc1 通过，见[实际类型与传递公理](verification/OneMoment.txt)。对所有 $q\ge5$，已无条件覆盖 $p\le1$ 的任意权和 $h\le3$ 的任意步。四条公理查询都只返回 `propext`、`Classical.choice`、`Quot.sound`。03:52 后的两次试编均因列表或分支化简未尽而失败，错误恢复时的占位不计入结果。04:17:46 成功轮实际 3.45 秒，含排队 182.63 秒，最大驻留 856,145,920 字节。至此已逐项通过的本端 9 个证明模块共 1,893 行，另有原定义和 3 个上游基础模块。
* [英文证明路线](argument.md)和[中文对应表](transition.md)列明每个关键引理的用途。归档在本机离线核对原文件 SHA-256，1,302 个模块全部一致。原题独立解答依赖其中 1,300 个，长度二独立入口另需 2 个。当前没有执行原题验收，未启动大批次。

## 04:22 UTC 接续

* [联合审计](verification/Audit.txt)实际运行于 04:21:21 UTC，[审计源](Audit.lean)直接导入已生成的 9 个证明模块所需的 4 个顶层模块。Lean 退出状态 0，输出 14 条签名、6 个定义或结构与 29 条传递公理列表。29 条列表逐项只有 `propext`、`Classical.choice`、`Quot.sound`。初版解析器漏识别显式宇宙参数 `.{u}`，修正后对原输出重检，并以含额外公理的字符串验证拒绝路径。没有重编。实际 7.82 秒，含排队 200.59 秒，最大驻留 1,883,209,728 字节。
* [增量记录](verification/build.tsv)自首个 Lake 构建之后开始，`status` 是 Lean 所在外部命令的退出码。时间单位为秒，`queued_and_run_s` 包含排队，`real_s` 只含实际调用，内存单位为字节。`SquareProjection` 行的 -15 是排队中撤回。失败轮次仅供追踪。没有将共享的账号消耗计入本任务。
* 找到 [jcguu95 的 4.37 分叉](../input/port/NOTICE.md)。已执行 `work/restore.py two --port` 和 `work/restore.py solution --port` 的纯源码恢复，均成功匹配 1,302 个原文件 SHA-256 及 1,302 个分叉 Git blob。两个入口分别需要 7/114 与 100/1300 个正文差分。分叉的 mathlib 为 `9a422c5b`，本端仍锁 `31ce06ea`。未替换已有 olean，未启动这两套移植树的构建。

## 04:23 UTC 接续

[Projected](../output/Atlas28/Projected.lean) 已由单模块 Lean 核验通过，1,075 行，实际 13.03 秒，含排队 107.19 秒，最大驻留 1,268,563,968 字节。见[实际类型和五条公理报告](verification/Projected.txt)。旧 `if_*` 名称和三个未用的有限性实例产生警告，未造成证明错误。结果为投影后单层正性，要求 `ProjectedCurrent` 中的投影、分离性、低权符号、奇异符号和零模像等条件。本轮没有假设实际仿射商已满足这些条件，未主张原题通过。

## 04:31 UTC 接续

[Affine](../output/Atlas28/Affine.lean) 在两处类型修正后通过，974 行，实际 11.64 秒，含排队 253.24 秒，最大驻留 1,219,657,728 字节。第二次编译无警告。[打印记录](verification/Affine.txt)列出 `CurrentData.all_weights` 的类型、`CurrentData` 的所有字段、`SignedAt` 与 `SeparatedAt` 的定义，以及五条公理查询，均仅用标准三项。

已验证的本端 11 个模块合计 3,942 行。抽象归纳不以任何未知权上的符号为输入。由限制根的正流像先得每步分离，再造投影并调用单层定号。另由修正字的生成性推出零模像包含。结论对所有整数权、所有自然数步成立。要成为 #28 的无条件仿射输入，仍需验证 [Actual.data](../output/Atlas28/Actual.lean) 的全部字段和同一文件末端的双线性层转接。它们依赖未启动的大入口。

## 04:37 UTC 接续

* [Height](../output/Atlas28/Height.lean) 在 04:33:45 通过，161 行，2.16 秒，含排队 57.05 秒。由 [gap_of_rank_bound](verification/Height.txt) 将任意有限维槽中的奇异空间秩界推至严格间隙和电荷。五条传递公理报告均符合允许项。复用上游 `SocleIndex`、`socleDegree` 的具体表示，模型秩界仍须由实际切片和排列理想输入获得。
* [SugawaraSum](../output/Atlas28/SugawaraSum.lean) 在 04:35:22 通过，190 行，2.81 秒，含排队 86.32 秒。已将完整的[正模和沿商映射下降](verification/SugawaraSum.txt)独立核验，含任意高截断和水平项系数。四条传递公理报告均符合允许项。同一处 `<;>` 有两条风格提示。
* 已通过的 13 个本地证明模块合计 4,293 行。当前大型转移和整套重放继续暂停。另单独处理平面测试的无定号等价问题。其所需的 Fock 真空表示入口 `VirasoroNonvanishing` 只有 14 个模块，共 4,644 行，其中已有 3 项缓存。该闭包没有分叉的正文差分，直接使用原始 LeanVOA。04:36:33 单项 `FormalCalculus` 通过，1.87 秒。

## 04:43 UTC 接续

* [Mobius](../output/Atlas28/Mobius.lean) 和 [Tests](../output/Atlas28/Tests.lean) 已由 4.37.0-rc1 按模块验收。[第一份记录](verification/Mobius.txt)为算子在各步上的双射，3.28 秒。[第二份记录](verification/Tests.txt)为每步测试等价和穷尽步的根判据，4.96 秒。八条传递公理查询均符合允许项。后者含一条 `Finsupp.support_single_ne_zero` 的旧名提示。两者的实际类型仍显式需要真空表示。
* [Cyclic](../output/Atlas28/Cyclic.lean) 和 [Exhaustive](../output/Atlas28/Exhaustive.lean) 拟从小入口的线性 dilaton 模式给出该真空表示。没有用 Fock 模替换原题简单商。目标是从原始递归直接得到每步两套零测试的等价和穷尽步上的结论。14 个基础模块中，至本条已完成 7 个。现有数据见[运行记录](verification/build.tsv)。

## 04:50 UTC 接续

* [Cyclic.to_vacuum](verification/Cyclic.txt) 04:43:58 已通过，225 行，2.97 秒，含排队 36.06 秒。由任意非零 Virasoro 真空作用构造循环子空间与对偶真空，两者的求值配对足以计算给定递归。只采用该表示的矩阵元等式。未假设该表示简单或幺正。
* 为在小范围内验收上游接口，[分次型拆分](partition.py)将 `gradedForm` 和 `gradedForm_apply` 原文移入单独文件，`GradedUnitarity` 除改用该导入外仅采用分叉的一处 API 更新。原版的 `InvariantFormRadical`、`GradedUnitarity` 已纳入补充归档，现为 1,191 个原文件和输出树内 111 个未改原文件。全部 1,302 个 SHA-256 和分叉 Git blob 已重核。独立 [Connection](../output/Atlas28/Connection.lean) 的静态闭包从 49 个上游模块降至 11 个，包括此前验过的 6 个。

## 04:52 UTC 接续

* 04:50:33 已通过 Fock 入口全部 14 个原版模块。04:51:20 [Exhaustive](../output/Atlas28/Exhaustive.lean) 已无条件证明每步和严格前步的两套测试等价。原题第一条覆盖 $p\ge\lfloor h/2\rfloor$，两条覆盖 $p>\lfloor h/2\rfloor$，均无需奇数或表示假设。[Lean 输出](verification/Exhaustive.txt)含四个实际类型与九条公理列表，包括上游 `Lld_virasoro`、`Lld_vacuum`、`exists_lam`。仅三项标准公理。本轮 7.54 秒，含排队 37.03 秒，最大驻留 1,914,650,624 字节。
* 本地已逐项编译 17 个证明模块，共 4,997 行，不计原定义、第三方、检查脚本与汇总入口。合并单字结论，两个命题共同尚待覆盖的是 $2\le p\le\lfloor h/2\rfloor$。其中当步非退化仅待 $2\le p<\lfloor h/2\rfloor$，签名需含最后一步。全题路线仍用未截断的转移。没有运行 Comparator。

## 04:58 UTC 接续

* 已核验 [Connection](../output/Atlas28/Connection.lean)，283 行。04:56:51 本轮无警告，6.81 秒，含排队 41.94 秒，最大驻留 1,944,584,192 字节。[打印结果](verification/Connection.txt)列出齐次商核、紧实结构下的流归纳输入、`CurrentData → GradedUnitary` 及 `GradedUnitary →` 原题两项结论的全参数形式。九条传递公理报告均只含标准三项。两箭头各有其余结构前提，见具体打印。核心上游 11 个模块已通过，和 Fock 入口合并计 19 个，其中有 1 个新拆分模块。
* 默认 [Atlas28](../output/Atlas28.lean) 汇总入口 04:57:52 编译通过，实际 2.39 秒。逐项通过的 18 个本地证明模块 5,280 行。另有两个独立入口 `Atlas28.Exhaustive`、`Atlas28.Connection` 使用精简的上游依赖。未进行整套清洁构建。
* 全题接续稿在 [Actual](../output/Atlas28/Actual.lean)、[Joint](../draft/Atlas28/Joint.lean) 与 [Virasoro](../output/Atlas28/Virasoro.lean) 改为调用已核查的连接引理。所有入口的静态依赖重算成功，完整转移仍需 1,300 个上游原文件。实际商的实例及末端解答均未验收。

## 05:08 UTC 接续

* 05:01:05 [Boundary](../output/Atlas28/Boundary.lean) 通过。189 行，5.12 秒。[检查](verification/Boundary.txt)包括对任意 VOA 及线性商映射的降序字像等式、识别简单商的同权根判据、奇参数下标与中心荷。只要求被比较的提升字映至目标字，未用 PBW 独立性。05:03:48 [Symbol](../output/Atlas28/Symbol.lean) 通过。101 行，0.96 秒。[检查](verification/Symbol.txt)给出代表元的非零符号、最低权与任意电荷下由秩得严格间隙。两者共七条公理查询，均仅允许三项。
* 本地已验收的证明源码现为 20 个模块、5,570 行，另有未验收稿。汇总入口新增 `Symbol` 后待复核。实际转接稿已改用上述引理。05:05 UTC 只获批此前净余的 96 个短入口上游模块分段运行。完整 1,300 项仍暂缓。
* 当前长度二独立入口共 115 个上游文件，原 114 个加 `GradedForm`。直接采用分叉其余六个兼容改动，现有原版 105 文件与补充归档 1,197 文件合计仍为 1,302 个原文件。脚本 `work/restore.py through` 已按输出树进行恢复，另留 `two` 原结构供比较。运行 [segment.py](segment.py) 时逐项取得并释放共享锁，检测到竞争便结束该段，不在段末等锁。

## 05:18 UTC 接续

* [Descent](../output/Atlas28/Descent.lean) 的 383 行证明独立通过，实际 4.00 秒，含排队 4.01 秒，最大驻留 1,971,142,656 字节。见 [原题与商上陈述的双向比较](verification/Descent.txt)。两种型同时下降，核使用全部同权径向字，反线性对合固定实字，商上的平面型在整个权空间分离。12 条传递公理实查均仅允许三项。没有把商上的分步正性等价式算作其证明。
* 本地 21 个证明模块共 5,953 行，含 `Symbol` 的默认入口已重核。长度二上游已验 42/115，含批准窗口内新增 23 项。恢复及记录脚本见[说明](README.md)，[范围表](verification/scope.tsv)与[运行记录](verification/build.tsv)分列当前成功与历次尝试。

## 05:28 UTC 接续

* [Realization](../output/Atlas28/Realization.lean) 在 05:26:55 通过，204 行，11.06 秒，含排队 11.09 秒，峰值驻留 1,940,783,104 字节。见[同构、实结构、合成的完整类型](verification/Realization.txt)和十条公理报告。已验收 22 个本地证明模块，6,157 行。
* 恢复入口增加 `model`，19 个上游模块配合本地核验两端连接。每个恢复树附审计命令和独立 README。已实际恢复 `model`，此前七种树也已检查模块顺序与题面隔离。另见[109 个上游声明位置](source.md)。尚未执行 Comparator 或 1,300 项移植。

## 05:40 UTC 接续

* [Bottom](../output/Atlas28/Bottom.lean) 的最低权和正流公核两条引理已通过，64 行，1.45 秒，驻留峰值 1,524,498,432 字节。[实际类型和两次公理检查](verification/Bottom.txt)均保留。独立恢复 `bottom` 使用 24 个原模块。此处仅要求分次性与流稳定，实际仿射商已有所需前提，调用尚待编译。
* [缩减候选](narrow.py) 通过原始文件和分叉 Git blob 核对，已在空目录恢复 `solution --port --narrow`，完整基线也保留。兼容基线为 1,300 个上游文件，缩减候选为 1,095 个。后者的 113 个共同文件与短入口的文件内容及传递依赖相同。两者直接导入的 248、228 个 mathlib 模块在锁定缓存中均有对应 olean。详见[逐文件对比](README.md#全题的缩减候选)。缩减候选有 982 项在短入口之外，仍受全题调度约束。
* 已逐项验收本地 23 个证明模块、6,221 行，以及 86 个上游模块、33,625 行。后者最近成功轮次合计 336.08 秒，含最初一项 Lake 报时。短入口尚余 29 项，未进入全题构建。

## 06:01 UTC 接续

* [Separation](../output/Atlas28/Separation.lean) 在 05:47:08 编译通过，6.44 秒，60 行。见[简单目标分离与正流核](verification/Separation.txt)，两条本地和两条上游定理只用允许的三项公理。[Compact](../output/Atlas28/Compact.lean) 在 05:53:38 编译通过，4.90 秒，115 行。[三项实际结论](verification/Compact.txt)由流真空生成与伴随推出，其中对合与共轭公式还需实结构的流作用。已编译本地证明 25 个模块，6,396 行。
* `VirasoroLengthTwoArithmetic` 原版直接导入 `Mathlib`，本机实耗 28.67 秒、最大驻留 3,368,566,784 字节。保持声明与证明不变换为八个具体导入，实耗 3.30 秒、1,394,868,224 字节。两次负载不同。后续 `VirasoroLengthTwoTowers` 首次提示缺少正交族线性无关引理，补导 `Mathlib.LinearAlgebra.BilinearForm.Orthogonal` 后通过。两件原版文件另存 [input](../input/README.md)。缩减候选为 1,095 项、308,991 行，直接依赖的 231 个 mathlib 模块均有本机对象。兼容原结构可复用候选数更新为 93。
* 短入口已编译 105/115，当前成功轮次合计 452.54 秒。05:59 UTC 协调端同意在 96 项净余全部完成后接续额外 26 项。通过 [prepare_current.py](prepare_current.py) 静态校验，完整仿射小入口 80 个上游模块，54 个复用，新增 26 个、12,260 行。未开始该批次。上游移植的 [20 条声明](README.md) 共 297 行含文件头与检查命令，另计。实际商上的 [of_gap](../output/Atlas28/AffineStep.lean) 和边界的 [affine_input](../output/Atlas28/Actual.lean) 是待验源码。大规模转移和 Comparator 仍未启动。

## 06:10 UTC 接续

* 06:04:17 [Virasoro](verification/Virasoro.txt) 的实际字与商映射、滤过步、严格前步、实结构、平面型和条件转移全部通过，138 行，2.98 秒，十项公理查询均只含允许三项。单独恢复 `virasoro` 需要 99 个上游模块。
* 06:07:46 完成 115/115，短入口上游共 44,015 行。05:06:15 至 06:07:46 的净增 96 项共 98 次命令，实跑 470.99 秒，计入排队 475.47 秒。驻留峰值 3,368,566,784 字节，最高内存占用指标 643,465,960 字节，均出现在改导入前的算术模块。全 115 项按各自最后一次成功计 527.81 秒。由原始归档恢复 `through` 的 115 个上游源码文件均逐字吻合。该项是单模块验收及源码比较，未执行整套清洁重建。
* 06:10:03 [ThroughTwo](verification/ThroughTwo.txt) 通过，64 行，4.33 秒，驻留峰值 1,941,585,920 字节。含上游长度二结论的五条公理查询全为 `propext`、`Classical.choice`、`Quot.sound`。已验 27 个本地模块，6,598 行。全题仍待接，不以这些局部定理替代。

## 06:17 UTC 接续

* [Quasi](verification/Quasi.txt) 在 06:11:59 通过，202 行，4.97 秒。[Comparison](verification/Comparison.txt) 在 06:16:33 通过，135 行，2.18 秒。两者共八次传递公理检查，均仅允许三项。后者使用真实的 `VirGradedUnitary` 和原始递归两项测试，证明双向等价。已实际恢复 `comparison`，上游 100 个模块。未以等价式代替符号。已验本地 29 个证明模块、6,935 行。
* 仿射额外 26 项已编译前 8 项，包括 PBW、`AffineLie`、流模及重构。仅 `AffineLie` 采用兼容分叉改动。前 8 项合计实际 50.06 秒。缩减全题恢复树中 139 个上游文件与两段源码一致，接续完 26 项后静态余量 956 项。未编译该余量。上游索引更新到 [153 个声明](source.md)，可用 [bind.py](bind.py) 对原版文件逐一定位。

## 06:37 UTC 接续

* 06:10:35 至 06:33:50 按许可逐模块完成额外 26 项。直接复用 54 个已验上游文件，额外源码 12,260 行，26 次均首轮成功，实跑合计 126.40 秒，队列加运行 126.98 秒，最大驻留 1,794,932,736 字节，最高内存占用指标 382,608,704 字节。保持 `research-task/.state/lock/lean.lock`、低优先级、单线程，遇到竞争先让出。仅 `AffineLie` 取用分叉改动。[PBW、公核与真空](verification/PrimarySource.txt)及[修正字](verification/CorrectedSource.txt)的七条公理查询只有三项标准公理。上游保留了两个弃用名和一个多余的化简参数提示。
* [Wakimoto](verification/Wakimoto.txt) 和 [Creation](verification/Creation.txt) 的 124 行证明实耗分别 5.97、3.75 秒。由 [Corrected](verification/Corrected.txt) 得到三个水平生成元的零模像，适用于任意交织像。06:34:47 在 [实际简单商](verification/SimpleAffine.txt) 上验收这几项和真空生成性，4.09 秒，九次公理检查。06:36:06 [仿射步](verification/AffineStep.txt) 通过，3.00 秒，三次公理检查。首轮归纳曾多带前提，现已清掉该局部假设并重验。三份打印中均只有标准三项。新增数学不依赖任何未验论文结果。
* [奇权](verification/OddTop.txt)、[实层](verification/RealLayer.txt)、[实际剩余符号](verification/Residual.txt)和[逐权转移](verification/Top.txt)都已通过。`Model.through_odd_of_even` 从任意正长度 $p$ 的权 $2p$ 径向符号得到该步所有 $h\le 2p+1$ 的两条原结论。没有把越过该权的情况归入已证明范围。
* 另做直接影响权六结论的一项独立核验。原版 `VirasoroGram56` 的两项依赖均有缓存，单文件 816 行，16.51 秒，驻留峰值 2,041,069,568 字节。[标量证书](verification/SixScalar.txt) 和 [权至七](verification/Six.txt) 的公理列表均只含三项标准公理。06:37:15 后者重验通过，7.02 秒，首轮类型类推断未找到商模，用显式齐次映射修正。
* 本地目录已验 42 个 Lean 模块，共 8,489 行，其中两份上游声明抽取文件 299 行，净计 40 个本地模块、8,190 行。另有 142 个 VOA 模块、57,091 行。统计不含单独原定义、汇总入口、恢复代码、草稿和未构建的源码。各树均未全量重放。共享账号的额度变化未计成本任务用量。

## 06:50 UTC 接续

* 06:41:44 [Rank](verification/Rank.txt) 的六条公理报告合格，148 行，实耗 2.69 秒。只在 $r=p+1$ 调用 `rank_le`。保留两个实例写法的风格提示。当前 [Spectrum](../output/Atlas28/Spectrum.lean) 中真正取得该不等式的调用尚未编译。
* 原版真空泛性质和流实现两项共 426 行，直接依赖均已有对象，分别实跑 2.40、3.41 秒。[上游抽取](verification/ConjugationSource.txt) 首轮缺少零分布化简，增加局部等式后 06:45:48 通过，7.46 秒。06:49:33 [商上的紧共轭和唯一性](verification/Conjugation.txt) 通过，130 行，3.25 秒，最大驻留 1,954,480,128 字节。两件共十一项公理查询只含三项标准公理。
* 已从固化源码和分叉重建 `conjugation` 的源码树，其中 82 个上游模块。总计本地已验 45 个模块、9,297 行，扣除三件抽取的 829 行得 42 个本地模块、8,468 行。另有 144 个上游模块、57,517 行。缩减转移的静态净余 953 个上游文件，未构建。

## 07:03 UTC 接续

* 将 `AffineSl2BoundarySingularFamily` 的算术部分原样移出。首项替换已弃用的 mathlib 导入后实耗 5.29 秒，`TwoSeriesLevels` 的原证明实耗 21.74 秒。06:56:16 [Link](verification/Link.txt) 编译通过，113 行，2.85 秒，十条公理报告只有标准三项。参数采用真正的 `twoSeriesLevels`。原本要先验收 100 个额外上游文件才会到达该参数文件。
* 06:55 UTC 另获准全称转移所需的至多 100 个上游模块，逐个错峰。07:00:05 完成首四个多项式模块，净增 1,365 行，实耗 14.61 秒。按直接上游版本核对两个公开仓的 HEAD，仍为 `faedf8eb` 和 `72b113f9`。在四项中，Vandermonde 文件取原版，词典序文件取兼容分叉，两份抽取保留原声明和证明。07:02:03 [Arrangement](verification/Arrangement.txt) 通过，51 行，1.42 秒，六条公理报告均符合三项限制。
* 目前已验 47 个本地模块、9,461 行，扣除 829 行上游声明后净计 44 件、8,632 行。已验 150 个上游模块、59,181 行。缩减转移 1,097 个上游文件，剩余 949 个，尚未获准整树构建。本轮已分别恢复 `link` 和 `arrangement`。尚需证明 `Link.Rank` 和 `Link.Transfer`，接续见 [Actual](../output/Atlas28/Actual.lean)。

## 07:09 UTC 接续

* [射流 Poincaré 引理](verification/Poincare.txt) 于 07:08:32 通过，7.43 秒，五条公理报告均只含三项标准公理。新增上游五个文件 1,283 行，末次成功轮次合计 27.43 秒。首次极化应用缺少 `sum_div`，补直接导入 `Mathlib.Algebra.BigOperators.Field` 后通过。共享窗口已用 9/100 个不同的上游模块。两组上游合计 2,648 行，末次成功实跑 42.04 秒，计一次失败为 48.30 秒。
* 已从输入重建 `jet`，上游九项，独立核验使用的 [实参和结论](../output/Atlas28/Poincare.lean) 保留整个商和所有参数。完整基线和兼容基线仍为上游 1,300 项。缩减候选改为直接复用完整奇异谱，静态上游 1,091 项，尚余 938 项。全题没有完成编译或 Comparator 验收。已验 48 个本地文件、9,499 行，扣除三件声明抽取得 45 件、8,670 行。另有 155 个上游模块、60,464 行。

## 07:17 UTC 接续

* [Gordon](verification/Gordon.txt) 于 07:16:34 在原题锁定版一次通过，156 行，实耗 2.31 秒，驻留峰值 1,976,369,152 字节。包括奇异向量入根、全参数射流关系和张成定理的九项公理查询，均只含标准三项。覆盖范围见页首。
* [窗口](window.txt) 第二组九个上游模块共 2,450 行。十一轮实际命令合计 58.40 秒，含队列 58.59 秒，最大驻留 2,018,705,408 字节。先后恢复 `VirasoroPartitionBasis` 和 `Mathlib.Data.List.GetD` 两个直接导入后全部通过。当前已用 18/100 个不同的上游模块，均在缩减版全题闭包内。静态余量 930 个。
* 已验 49 个本地 Lean 文件、9,655 行，扣除三件声明抽取得 46 件、8,826 行。另有 164 个上游文件、62,914 行。已恢复 `gordon` 与缩减全题源码。尚无整题编译和 Comparator 结论。

## 07:26 UTC 接续

* [Count](verification/Count.txt) 于 07:25:32 在 4.37.0-rc1 通过。100 行，2.29 秒，八项公理检查仅含标准三项。已核对上游标号、Gordon 计数、Rocha–Caridi 总和及其到原商维数的转接。精确维数仍需总维数下界。上游 14 个新模块净增 3,335 行，含恢复 `Ico_add_one_right_eq_Icc` 和整数后继实例的两次失败，实耗 50.18 秒，末次成功 44.50 秒。
* 当前窗口已用 32/100 个不同上游模块，37 次命令合计 156.88 秒，含排队 157.57 秒，最大驻留 2,028,765,184 字节，最高内存占用指标 391,766,816 字节。已验 50 个本地文件、9,755 行，扣除三件声明抽取得 47 件、8,926 行。另有 178 个上游文件、66,249 行。静态恢复 `count` 和新的 `solution --port --narrow` 成功，后者尚余 918 个上游模块。没有运行整树验收。

## 07:54 UTC 接续

* 第一段 [101 项](window.txt) 已全部完成，113 次上游命令，含失败和修订，实耗 508.72 秒，含排队 510.59 秒。末次成功合计 377.22 秒。单次最大驻留 3,128,573,952 字节，最高 footprint 391,766,816 字节。最近新增 Verma、Kac、特征标三组 7、50、12 件，计 12,126 行，实耗 28.73、124.93、198.18 秒。按模块释放，消失阶模块最慢 72.93 秒。秩界两次超出步数后把连续函数比较单列，最终 11.03 秒。两件本地新入口分别核对 8 项传递公理，只有标准三项。
* 该节点已有 52 个本地文件、9,858 行，扣去三件抽取为 49 件、9,029 行。另有 247 个已验上游文件、78,375 行。实际可恢复的维数入口含 235 个上游模块。缩减转移候选还需 750 件。07:53 UTC 搜索仿射和陪集的 Lean 结果并重查两个公开仓库，主线和分叉 HEAD 仍为 faedf8eb 和 72b113f9。继续按最小依赖分段，后续用 [forward.py](forward.py)。未运行 Comparator。

## 08:07 UTC 接续

* [Factor](verification/Factor.txt) 于 08:07:14 通过，66 行，1.87 秒，八项公理检查仅含标准三项。第一因子的实际电流态和所有整数流模与本端构造定义相等。核对了实际 BRST 微分和上同调真空非零。仍须给出该作用下的奇异秩界、横截性以及陪集正性转移。
* 07:54 至此新增 123 件上游文件、45,238 行。125 次命令实耗 413.51 秒，含队列 415.60 秒，成功合计 407.52 秒，最大驻留 2,326,560,768 字节，最高 footprint 653,009,480 字节。两次失败涉及无关的内自同构应用和复合幂的旧引理，分别通过删除该应用与展开幂解决。累计已验上游 370 件、123,613 行，本地 53 件、9,924 行，扣除三件抽取得 50 件、9,095 行。
* 实际切出单独的滤过引理、通用边界候选和张量引理后，全称候选的静态上游闭包由 995 件减到 906 件，其中 368 件与已验主线相同，待验 538 件。这里只报告 08:07 节点。实际恢复 `factor` 为 259 个上游文件。后续从 `TwoSeriesAffine` 的真实闭包继续。

## 08:22 UTC 接续

* [Coset](verification/Coset.txt) 于 08:22:37 通过。69 行，1.80 秒，四条定义相等及两项双向对照均已核验。12 项传递公理检查只见标准三项，含筛选最高向量、仿射真空行列式的消失阶、无墙引理、低于临界等级的普遍模分级幺正性以及实际辅助因子。
* 自 08:07 节点新增 137 件上游文件、21,810 行，142 次命令实耗 350.08 秒，含排队 352.28 秒，成功合计 337.12 秒，最大驻留 2,306,703,360 字节，最高 footprint 621,213,440 字节。补回双数求值、复数有理代数、两件多元多项式减法和实部求和的直接依赖。累计上游 507 件、145,423 行，本地 54 件、9,993 行，扣除抽取为 51 件、9,164 行。
* [矩阵支线](matrix.py) 只需通用行列式引理。[严格性支线](squeeze.py) 按维数比较的实际方向，仅需上界。前者的仿射部分已核验，后者及切片调用待验。缩减候选静态闭包 874 件，已核验其中 504 件。其余三个上游文件服务于既有低权或短入口。完整核验仍需 [Transport](../output/Atlas28/Transport.lean) 和 [Spectrum](../output/Atlas28/Spectrum.lean)。

## 08:33 UTC 内存压力恢复点

* 08:26:27 与 08:26:35 在独立目录中分别编译、导出 72201c4 的原题，见[验收过程](verification/judge.json)。原题定义和声明与该提交逐字节一致。题面的占位只在独立题面编译时出现，解答的查找路径不含题面对象。导出量 29,586,642 字节。尚未比较解答。
* 08:32:54 已完成 `TwoSeriesHodge`。从 08:22 节点新增 73 件、17,102 行。73 次全部成功，实耗 316.74 秒，含排队 317.93 秒，最大驻留 2,442,149,888 字节，最高 footprint 599,399,736 字节。最慢一件 `TwoSeriesCoset` 52.08 秒。已核验 580 件上游文件、162,525 行，其中原版 477 件、分叉 35 件、本端整理 60 件、拆分 8 件。主线 874 件中已核验 577 件，待验 297 件。
* 当时共享机内存压力升为 2，已停新增，所有运行中的检查均已自然结束。恢复后依次检查 `TwoSeriesHodgeBG`、`TwoSeriesSocleDual`、[Transport](../output/Atlas28/Transport.lean)、`TwoSeriesArakawaUnconditional`，再验 [Spectrum](../output/Atlas28/Spectrum.lean)、[Actual](../output/Atlas28/Actual.lean) 和总入口。上游用 [forward.py](forward.py) 在每件前重查系统压力与队列。

## 08:39 UTC 内存压力恢复点

* 在压力恢复正常后，先单独完成 `TwoSeriesAssembly`，再按段完成实际流模实结构的 `TwoSeriesHodgeBG` 及鬼系统共轭到 `BRSTConjIdentityRhoD`。08:39:22 后检查发现压力又升为 2，暂停新增。下一件 `BRSTConjIdentityCubic`，对应 `TwoSeriesHodgeInputs` 的 15 件剩余依赖。
* 34 次上游检查全部通过，净增 9,976 行，实耗 160.97 秒，含队列 165.12 秒，最大驻留 2,444,197,888 字节，最高 footprint 499,999,952 字节。共验 614 件上游源码，其中 510 件为原版字节、36 件为兼容分叉、60 件为本端整理、8 件为拆分。主线 874 件已验 611 件，余 263 件。08:35 重查两个公开仓的 HEAD 均未变。所有 215 个直接 mathlib 导入均有 4.37.0-rc1 缓存。

## 08:56 UTC 接续

* [Transport](verification/Transport.txt) 通过，94 行，2.39 秒，无警告。24 项公理查询均在许可范围内。其 `original` 只要求各正指标的完整奇异谱，结论含原始的所有奇参数、权和长度。已核对上游第一因子分次商的作用、权空间和奇异子空间与本端构造定义相等。见[双语说明的中文部分](transition.md)和[英文部分](argument.md)。
* 自 08:39 节点新增上游 81 件、22,662 行。83 次尝试合计 460.86 秒，含队列 462.14 秒，成功用时 401.11 秒，最大驻留 2,514,223,104 字节，最高 footprint 578,301,848 字节。`SymbolModelJetDual` 补入导子李括号的直接依赖，先在生成元上证明等式再用乘积法则，见 [compat.py](compat.py)。已验上游 695 件、195,163 行。原版 578 件、分叉 43 件、本端整理 66 件、拆分 8 件。已验本端模块 55 件、10,087 行，扣除上游抽取为 52 件、9,258 行。
* `transport --port` 恢复的上游子图为 683 件。完整解答的 874 件中已验 692 件，余 182 件。先按段核验 `TwoSeriesStrictEndpoint` 的 118 件新依赖，再接特征标、射流与切片。完整题面已隔离导出，尚未导出解答或运行比较。

## 09:05 UTC 内存压力恢复点

* 09:05:46 已验至 `VOA.Commutative.QEuler`。此后内存压力到 2，暂停新增，当前无本端编译在排队。自 08:56 节点新增 68 件上游源码、12,937 行。70 次尝试实耗 226.68 秒，含排队 227.89 秒，成功合计 223.73 秒。最大驻留 2,332,590,080 字节，最高 footprint 511,550,992 字节。`InfiniteJet` 直接导入多元多项式变量引理，Li 乘积和 Jacobi 两步均直接使用已引入的同陈述 `VOA.cbz_lt`。此时累计核验上游 763 件、208,100 行。634 件原版、49 件分叉、72 件本端整理、8 件拆分。
* [Membership](../output/Atlas28/Membership.lean) 将全部正次数的情形统一交给已证的 [Jet.poincare](verification/Poincare.txt)。此稿待验。静态删去另三件次数分支及 `TwoSeriesHighEndpoint`，[原版及移植版](README.md)仍各可恢复 1,300 件。主线 870 件已验 760 件。接续目标依次为 `TwoSeriesStrictEndpoint`、`TwoSeriesModelCharEndpoint`、`TwoSeriesHighReduce`、本端 `Membership`、`TwoSeriesArakawaUnconditional`、`Spectrum`、`Actual`、`Solution` 与 `Audit`。
* 新增 [离线核对程序](evidence.py)。09:06 核对时主线 916 个文件中尚有 114 件未列入成功记录，包括 110 件上游与四个本端文件。题面已导出，解答待验。未取得 Comparator 判定。

## 09:13 UTC 接续

* 补齐仿射特征标上界并在 `JetStrictEndpoint` 和 `TwoSeriesStrictEndpoint` 的实际调用点核验了 [squeeze.py](squeeze.py)。`TwoSeriesStrictEndpoint` 于 09:13:26 通过。以切片检测与模型特征标估计为输入，得每步的单射、保权和流作用交织。两个输入均待实际消去。09:07 核对原仓和兼容分叉公开 HEAD 分别仍为 faedf8eb 和 72b113f9。
* 09:05 节点后内存压力数次升至 2，均在模块间让出队列，回到 1 后再续接。50 件新上游源码一次通过，合计 9,373 行，实耗 139.38 秒，含队列 140.09 秒，最大驻留 2,378,842,112 字节，最高 footprint 429,540,112 字节。累计 813 件、217,473 行，其中原件 679 件、分叉 50 件、本端整理 76 件、拆分 8 件。主线 870 件中已验 810 件，余 60 件。优先核验 `TwoSeriesModelCharEndpoint` 的新增 24 件。

## 09:24 UTC 接续

* [Membership](verification/Membership.txt) 已在 09:24:51 通过。44 行，1.85 秒，五项公理查询只含标准三项。对每个正指标、每个长度得到模型谱，包括秩界及横截性。实际简单商还需要切片检测。已验上游 855 件、231,835 行，其中原版 702 件、分叉 55 件、移植整理 90 件、拆分 8 件。已验本端 56 件、10,131 行，扣除三件逐字抽取为 53 件、9,302 行。
* 09:13 节点后净增 42 件上游、14,362 行。49 次命令实耗 257.37 秒，含排队 258.35 秒，成功用时 205.91 秒，最大驻留 2,421,702,656 字节，最高 footprint 445,174,008 字节。共享机器高压力时在自然模块边界暂停。
* 首验 `TwoSeriesStrictLevelOne` 时缺少特例级数引理。逐个引用核查后，直接用 `fermSeries_eq_product` 与 `fermSeries_le_model` 得到所有正指标的模型特征标界。最初拟略去五件，实测其中 `TwoSeriesModelCharLower` 的有限维实例必需，故保留此文件的通用部分。另补入对称幂计数、多元幂级数重命名及二项式级数三个直接导入，标明负多项式的系数环，在射流生成元上直接求值商提升，见 [socle.py](socle.py) 与 [compat.py](compat.py)。主线上游净减四件，共 866 件，已验 852 件，余下 14 件为切片检测。

## 09:28 UTC 全参数定理

* 09:27:21 完成 `TwoSeriesArakawaUnconditional`，14 件切片模块全部通过，新增 4,990 行，合计 67.68 秒，含排队 67.91 秒，最大驻留 2,412,167,168 字节，最高 footprint 460,746,792 字节。随后 [Spectrum](verification/Spectrum.txt) 与 [Actual](verification/Actual.txt) 先后通过，81 行与 67 行，分别 2.64 与 3.76 秒，15 和 8 项传递公理查询均在许可范围。
* 09:28:05 编译 [Solution](../output/Solution.lean)，用时 1.83 秒。09:28:13 首次检查 [Audit](../output/Audit.lean)，用时 1.65 秒。09:28:59 在正式输出目录仅用正式对象和固定依赖重复核对，2.76 秒。27 项传递公理查询及所有类型输出与首次相同。最终声明与 72201c4 的声明正文逐字一致。
* 主线 912 件源码、243,514 行，包括上游 866 件、235,083 行，原题定义 87 行、本地 44 个证明模块 8,329 行及解答 15 行。本地模块中三件为逐字抽取的上游声明，共 829 行，扣除它们后为 41 件、7,500 行，含解答为 7,515 行。该统计含适配和注释，不能等同于原创数学行数。上游主线包含原版 709 件、兼容分叉 54 件、本端整理 95 件和拆分 8 件。
* 计入早期独立组件后共验 869 件上游文件、236,825 行，58 件 `Atlas28.*`、10,279 行，扣除抽取为 55 件、9,450 行。解答、原题定义、抽象入口和审计文件另计。未重编原版全树或无关组件。
* 09:30:18 用锁定工具链的 `leanexport` 生成解答导出流 823,277,342 字节，实耗 59.96 秒，含队列 59.98 秒，最大驻留 3,800,350,720 字节，最高 footprint 1,360,125,392 字节。与 08:26:35 的独立题面导出采用同一组 34 项目标。文件摘要与实参见 [judge.json](verification/judge.json)。

## 09:34 UTC 锁版 Comparator 验收

* 09:34:03 `lake comparator` 退出码为 0，[原始报告](verification/comparator.json)中 `judgement` 为 `accepted`。`compare_statements`、`check_axioms` 和 `kernel_reports.Lean default` 均为 `success`。报告 SHA-256 为 `04e955dbf2647c966fcffa0817bfe6c56dd81c152e46bb02dcbcaa620b91ed1b`。本地用时 183.55 秒，含排队 183.56 秒，`time -l` 记录最大驻留 1,409,335,296 字节，最高 footprint 1,358,448,392 字节。
* 输入为未修改的 72201c4 原声明与定义。Lean 4.37.0-rc1 自带的 `leanexport` 在隔离题面目录和正式解答目录分别运行。比较器从两份原样导出流取输入，故报告内的依赖解析、构建与导出步骤均为 `skipped`，这五项在比较器外已单独处理。本机 macOS 取 `sandboxed=false`。只用默认 Lean 内核，未运行额外内核或无缓存整树重建。[四步命令及摘要](verification/judge.json)与[构建范围](verification/scope.tsv)分别归档。

## 09:40 UTC 独立恢复

* 在无依赖覆盖的独立目录和带本地固定覆盖的目录各运行一次 `solution --port --narrow`，两次的 941 件交付文件散列清单相同。另有清单自身，共 942 件。独立校验程序核对 912 件解答源码、27 条公理记录、原题与正式报告。未发现个人目录或私仓链接。压缩包逐件读回一致，不含覆盖路径、构建缓存或导出流。
* [随稿说明](supplement.md) 记录旧版 13 件文件的实际关系、原稿对应与中英文范围。两次核对均为源码和证据检查。数学验收以上一节点的原始比较器报告为准。

## 09:43 UTC 离线移交核对

* 从提交 `e4e9903e72e01d566159527c2e183467b1e25a68` 仅导出本单元的 Git 树，在没有 `.lake` 或原工作缓存的目录内用 `uv run --no-project --offline` 实际执行记录核对、源码恢复、独立校验与归档。生成的压缩包与工作副本生成的压缩包逐字节一致，2,974,720 字节，SHA-256 为 `74eef6a9ba81ba51502da24e2d8acc4b460a256852b0ccc1b373f29860c99257`。另与比较仓 72201c4 和原稿仓 3b2c24f 的 Git 对象直接比对了两份 Lean 输入和三份核心原稿，均一致。
* 此阶段为独立源码还原与归档核对，未重新执行整树编译。私有审阅副本可以直接由[随稿说明](supplement.md)中的命令恢复，不需要将本机缓存纳入版本管理。
