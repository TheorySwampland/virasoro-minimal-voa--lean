# 源码恢复和核验

实际证明的默认入口为 [Solution](../output/Solution.lean)。本机逐模块核验，编译时保留原题锁定的 Lean 与 mathlib，不整树重放。命令从单元根目录执行。可独立运行以下源码恢复与记录核对，两条命令均不调用 Lean。

```sh
uv run --no-project python work/restore.py solution --port --narrow --directory reproduce
uv run --no-project python work/evidence.py
```

前者生成可移交的 `work/cache/reproduce` 目录。后者用交付文件复核原始摘要、依赖、完整声明与核验记录。只运行恢复脚本时不需要本机的临时缓存。

## 源码

`uv run --no-project python work/restore.py <stage>` 核对所有输入 SHA-256、锁定版无占位的定义、mathlib 及其传递版本、最终声明原文和 1,302 个上游源文件。加 `--directory <name>` 时，生成 `work/cache/<name>/` 新源码树，写入逐模块依赖顺序 `order.txt`。同名目录不会覆盖。选择本机已有缓存时，可加 `--overrides output/.lake/package-overrides.json`，脚本按清单核对 Git 修订。新环境不传该参数即可使用原 Lake 锁文件。每棵源码树均附 `README.md`、`order.txt` 和 `Audit.lean`，审计命令只涉及该树内的模块。另见[直接上游声明](source.md)。

| stage | 入口 | 是否需要外部 LeanVOA 文件 |
| --- | --- | --- |
| `checked` | [Atlas28](../output/Atlas28.lean) | 无 |
| `affine` | [Affine](../output/Atlas28/Affine.lean)、[Height](../output/Atlas28/Height.lean)、[SugawaraSum](../output/Atlas28/SugawaraSum.lean) | 无。抽象归纳和辅助公式，不含实际 VOA |
| `exhaustive` | [Descent](../output/Atlas28/Descent.lean) 和 [Exhaustive](../output/Atlas28/Exhaustive.lean) | 14 个原版模块，Fock 真空表示 |
| `connection` | [Boundary](../output/Atlas28/Boundary.lean) 和 [Connection](../output/Atlas28/Connection.lean) | 11 个模块，包含单独拆出的分次型和完整的分级幺正性定义 |
| `model` | [Realization](../output/Atlas28/Realization.lean) | 19 个上游模块，给出从原始商到上游权空间的等价和两条转移的合成 |
| `bottom` | [Bottom](../output/Atlas28/Bottom.lean) | 24 个原文件。不经过 Zhu 代数选择最低权 |
| `separation` | [Separation](../output/Atlas28/Separation.lean) | 50 个上游文件，含 Li 根判据 |
| `compact` | [Compact](../output/Atlas28/Compact.lean) | 11 个上游文件，含实结构的上游定义 |
| `zero` | [Wakimoto](../output/Atlas28/Wakimoto.lean) | 29 个上游文件，净增 11 项。任意截断上界的零模公式 |
| `current` | [Rank](../output/Atlas28/Rank.lean) 和 [AffineStep](../output/Atlas28/AffineStep.lean) | 80 个上游文件，与短入口共用 54 项，净增 26 项。给定紧实结构的流作用与奇异符号秩界时在实际仿射商上完成归纳 |
| `conjugation` | [Conjugation](../output/Atlas28/Conjugation.lean) | 82 个上游文件。额外两件为真空模泛性质与流实现。实非临界等级上的紧共轭及其向商的下降 |
| `transport` | [Transport](../output/Atlas28/Transport.lean) | 已在真实仿射商上核对奇异空间，给出从完整谱到原题的蕴涵，含 Hodge、Koszul 和不变量计数 |
| `coset` | [Coset](../output/Atlas28/Coset.lean) | 424 件上游文件。真实陪集因子的双线性型、滤过、实结构与转移命题的双向对照 |
| `factor` | [Factor](../output/Atlas28/Factor.lean) | 259 个上游模块，实际 BRST 因子的流模、实结构与秩界的对接 |
| `link` | [Link](../output/Atlas28/Link.lean) | 143 个上游文件，实际参数、两个简单商、两个实结构、奇异秩和转移的完整合成 |
| `determinant` | [Determinant](../output/Atlas28/Determinant.lean) | 157 个上游模块，实际题面中心荷与 Kac 行列式公式 |
| `dimension` | [ExactCount](../output/Atlas28/ExactCount.lean) | 235 个上游模块，逐权总维数与逐步精确维数，无仿射输入 |
| `count` | [Count](../output/Atlas28/Count.lean) | 166 个上游模块，两种字计数、商维数上界及精确计数所需的逆不等式 |
| `gordon` | [Gordon](../output/Atlas28/Gordon.lean) | 124 个上游模块，实际商的字长上界，给出超过此界时的两条原题结论 |
| `jet` | [Poincare](../output/Atlas28/Poincare.lean) | 9 个上游文件，全指标、全次数的射流理想 Poincaré 引理 |
| `arrangement` | [Arrangement](../output/Atlas28/Arrangement.lean) | 4 个上游文件，包含零变量和所有正指标的排列理想定理 |
| `six` | [Six](../output/Atlas28/Six.lean) | 116 个上游文件，长度二及稳定步外另核验至权七，全部参数与步 |
| `top` | [SixScalar](../output/Atlas28/SixScalar.lean) | 115 个上游文件，顶层归约和不除奇异子式的标量计算 |
| `residual` | [Residual](../output/Atlas28/Residual.lean) | 115 个上游文件，全问题等价于实际商上的实准初级符号 |
| `creation` | [Creation](../output/Atlas28/Creation.lean) 和 [PrimarySource](../output/Atlas28/PrimarySource.lean) | 68 个上游文件，齐次张成、正流公共核和权一伴随 |
| `comparison` | [Comparison](../output/Atlas28/Comparison.lean) | 100 个上游模块。任意实结构下与完整上游分级幺正性的双向等价，含准初级归约 |
| `virasoro` | [Virasoro](../output/Atlas28/Virasoro.lean) | 99 个上游模块，不需要长度二符号结论。实际原商、实结构、严格前步、平面型与全参数条件转移 |
| `through` | [ThroughTwo](../output/Atlas28/ThroughTwo.lean) | 与本机当前小段验收一致。115 个模块，含分次型拆分、七份兼容改动与自对偶删节 |
| `two` | [ThroughTwo](../output/Atlas28/ThroughTwo.lean) | 单元内 114 个模块，沿用删节的 `VirasoroSelfDual` |
| `solution --port --narrow` | [实际解答](../output/Solution.lean) | 本端锁版编译的工程。866 件上游与 46 件其他源码，含原定义、解答和三件逐字抽取的声明。 |
| `solution` | [Solution](../output/Solution.lean) | 单元内原版 1,300 个模块，包括原版 `VirasoroSelfDual`。排除只为长度二独立验收而加的两个模块 |

对 `two` 和 `solution` 加 `--port`，即可同时核对 [4.37 分叉](../input/port/NOTICE.md) 的全部 Git blob 并应用该入口用到的兼容改动。其做法是逐文件核对原始行，逆序应用 [差分](../input/port/change.json)，复原 `VOA.Maintained` 导入路径以核对 Git blob，最后按原 LeanVOA 模块名输出，文件首部注明改动。仅 `VOA` 库沿用该分叉的 `allowNonModules` 和 2,000,000 心跳上限。编译选项不影响核验所允许的公理。本机单独排队时仍须逐模块安排。恢复 `solution` 不加 `--port` 可以获取原版基线。两者都不改动 `output/`。

`connection`、`model` 和 `through` 采用 [分次型拆分](partition.py)。先从未改动源码提取 `gradedForm` 和 `gradedForm_apply` 两条声明，放入 [GradedForm](../output/VOA/Core/GradedForm.lean)，在 [GradedUnitarity](../output/VOA/Core/GradedUnitarity.lean) 改为只导入这两条所需的文件。后者包含原文件的全部声明和证明，采用分叉中已有的一处正交性化简更新。实际根定理所在文件从拆分的文件导入这两条声明。恢复脚本逐字比对这三个文件。`solution` 和 `two` 的恢复树保留上游原模块结构，无需这个拆分。

原目录用 [lean-toolchain](../output/lean-toolchain)、[lakefile.toml](../output/lakefile.toml) 与 [lake-manifest.json](../output/lake-manifest.json) 固定构建。保留 `mathlib` 及其所有依赖，删除未被 #28 导入的 `constructive_qft_comparator` 依赖。脚本从未把 Lean 4.35 的 olean 注入 4.37。LeanVOA 原版及其许可证在 [input](../input/README.md) 内。工程无需访问私仓才能恢复源码。

`work/prepare.py`、`work/trim.py` 和 `work/pack.py` 记录初次上游筛选、裁剪和归档过程。日常恢复只需 `work/restore.py`。若要重查原始归档，只在新的副本中复现初次过程，以免覆盖后续移植。

`through` 和 `solution --port --narrow` 用 [arithmetic](narrow.py) 精简有理数计算所需的 mathlib 导入，补充的下游导入见 [direct.json](direct.json)。[current_word.py](current_word.py) 和 [primary.py](primary.py) 逐字恢复两个单独命名空间中的上游声明，供 `current` 和 `solution` 使用。两组共 20 条原声明，源码行数单列，均不计入本机新增证明。另由 [conjugation.py](conjugation.py) 提取紧共轭所需的 530 行，原版和兼容分叉均逐字核对，单列统计。

## 全题的实际依赖

在 `solution --port` 后加 `--narrow`，由 [narrow.py](narrow.py) 对通过原件哈希校验的源文件作以下操作，保留全题原声明和本地转接文件的原文。各项都要经过实际 Lean 编译。只恢复源码时，不能据此认定移植完成。

* [levels.py](levels.py) 移出九条边界算术声明，让两系列数值参数的证明无需导入奇异向量的构造。后者仍经同一文件取得这些声明。
* [arrangement.py](arrangement.py) 按原命名空间复原排列理想的定义和一般证明。其余引用同一组定义。略去单独的指标二例子。新增的 [Jet.all](verification/Arrangement.txt) 在指标一同时处理正变量数和零变量数。
* [jet.py](jet.py) 从六个模块逐字移出两系列的多项式声明，用准确的导入重建射流商环，保留所有正指标的极化论证。主程序以同一份奇异谱同时调用 `rank_le` 和 `twoSeries_gradedUnitary_of_socleSpectrum`。相应可略去按次数分区的输入和另依赖最大生成元假设的端点。原版树和未缩减的兼容树将 `Arrangement` 的多项式导入名还原为原版的 `TwoSeriesGenIncl`，证明正文保持不变。
* [character.py](character.py) 将奇异向量属于极大理想的证明与行列式估计分开。Benoit–Saint-Aubin 递推直接导入分拆基，Gordon 张成直接导入 GetD，证明正文保留。
* [matrix.py](matrix.py) 令仿射配对调用双数上的一般真空配对和已抽取的行列式引理。[squeeze.py](squeeze.py) 在严格性证明中只调用仿射特征标上界。[compat.py](compat.py) 记录补充的直接导入和局部适配。
* [filtration.py](filtration.py) 抽取一般模的交换和迭代公式与权投影引理，保留滤过、张量和子代数部分。[boundary.py](boundary.py) 限于通用边界奇异向量接口。[tensor.py](tensor.py) 从 Drinfeld–Sokolov 例子取出所需的张量分次、嵌入和宇称引理，省去 triplet 顶点代数的格实现。
* [verma.py](verma.py) 与 [kac.py](kac.py) 提取 Verma 模和一般行列式论证。[lower.py](lower.py) 复用通用的 Feigin–Fuchs 论证并将消失阶与连续性单独处理。[socle.py](socle.py) 在转移中去掉专门重复计算 $q=5$ 的分支，保留作用于全部指标的交换关系。
* [count.py](count.py) 将纯级数恒等式和标号计数从仿射谱的应用中移出。用具体导入替代两件的 mathlib 总入口。仅在涉及总维数下界的文件中再导入 Kac 行列式一支。
* 保留短入口的分次型拆分和 `VirasoroSelfDual` 的两个引理，复用共同部分。长度二专用的两个文件不在全题调用路径中。
* 实际依赖图直接调用 `AffineSl2BoundaryVacuumCharacter.coeff_character_le_product`，省去 `AffineSl2BoundaryMainTheorems` 的反向估计与泊松等价。上界定理所在的命名空间是 `VOA.AffineSl2BoundaryCharacter`。
* `AffineSl2BoundaryMaximalIdeal` 中的 `exists_positiveCurrentSingular_of_currentStable` 原声明和商中的权一证明不变。改用已编译的 [current_bottom](verification/Bottom.txt) 选最低权，免除通过普通模与 Zhu 代数的构造。实际调用已在 `AffineSl2BoundaryMaximalIdeal` 通过。
* 最终选定的导入图已绕过 `Classification/COne/Inputs` 和一般分类分支。字符系数采用正式幂级数与逐次数的证明，未把 `IVirasoro` 加入前提。

`uv run --no-project python work/reuse.py` 对照短入口和未缩减的兼容版。加 `--narrow` 对照实际版本。用 `--record` 更新[基线](verification/reuse.tsv)和[实际版](verification/reuse-narrow.tsv)。未缩减兼容版有 1,300 件、370,291 行。短入口中有 93 件与该版源码及传递导入一致。实际版有 866 件、235,083 行，复用短入口的 113 件，另两件仅用于长度二。219 个直接 mathlib 导入均在固定缓存中找到对象。

## 编译

已有共享缓存时，在原单元用 `uv run --no-project python work/serial.py <module>` 检查一个源模块，如 `Atlas28.Bridge`。该脚本只将锁和低优先级前缀加在实际 Lean 命令上，禁止再套锁。用 `--draft` 时读取 `draft/`，把 olean 放在独立的 `draft/.lake/`，不会加入已验收模块的搜索路径。`Audit` 指向[部分结论检查](Audit.lean)，`Audit --final` 指向[整题检查](../output/Audit.lean)，搜索路径只含正式工程及缓存依赖。每次退出都记录排队加运行秒数、实际命令墙钟秒数、CPU 和内存，临时日志在 `work/cache/`。

本机窗口内用 `uv run --no-project python work/segment.py 0` 只核对净余范围。正整数表示本次小段实际尝试的模块数。在每个模块前检查共享队列，发现占用即退出，模块由 `serial.py` 各自持锁。默认只接受原 114 项及单独拆出的 `GradedForm`。该范围已通过后才可用 `uv run --no-project python work/prepare_current.py --install` 补齐允许的[额外 26 项](current.txt)，再用 `work/segment.py <数目> --current` 同样逐项核验。这两个入口均不会扩展到全题转移。原 `VirasoroSelfDual` 的删节来自 [trim.py](trim.py)，兼容修订来自 [port_two.py](port_two.py)，两条分次型声明的原文抽取见 [partition.py](partition.py)。未经窗口安排，不得把单模块命令串成整批重放。

[window.py](window.py) 只核验已选定的[全称传递模块](window.txt)。传参数 0 只看范围，传 1 至 5 请求一次短段。每条命令单独排队，遇到占用即退出，失败后不自动重试。07:54 UTC 在 110 项上限内完成并封存 101 项。随后 [forward.py](forward.py) 只取实际缩减版 `Solution` 中指定目标的依赖，逐个加入经哈希验证的源码并单独核验。示例 `uv run --no-project python work/forward.py 0 TwoSeriesAffine` 仅读依赖，把首个参数换成 1 至 15 可请求单段核验。默认到 45 秒后不再启动新模块，队列占用、内存压力升高或模块失败时退回。已在运行的单模块自然结束。

在恢复的独立源码树中，常规环境下用 `lake build` 构建其入口，用 `lake env lean -j1 Audit.lean` 复核已附的审计入口。大规模依赖或复跑须先按 Owner 调度取得窗口，本机应按 `order.txt` 每次只取一个模块，在各项实际命令上加 [ENTRY](../ENTRY.md) 的前缀，不把全工程放在同一次持锁中。带缓存的直接 Lean 验收与从清洁源码重建分别记录。

[运行范围](verification/scope.tsv)由 [report.py](report.py) 汇总已存在的 olean、对应成功命令与源码哈希，跳过工作缓存中的独立副本。最初两项 `lake` 取 Lake 报告的编译时间及 olean 时间，其余取实际单项命令的时间与退出时刻。`lean+hash` 还把源文件和原始日志摘要与当次记录逐项比较，`lean` 是启用这个记录前的单项检查。[历史](verification/build.tsv)保留实际失败轮次。范围统计只计每个模块最近的成功运行。传递公理的证据是各次实际 `#print axioms` 输出。

## Comparator

[本次原始判定](verification/comparator.json)为 `accepted`。[实际命令与摘要](verification/judge.json)采用以下双导出流程，声明、公理和默认 Lean 内核三项成功，未使用沙箱，未做整树重编。

仅 `solution` 阶段包含原题文件，题面模块与解答模块分别导出。使用 `lake comparator --config comparator.json --json`，允许公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。在本机 macOS，依原仓[核验说明](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/workflow/formalization.md#verification)，可信本地解答可加 `--inadvisably-no-sandbox`。须区分清洁构建、是否有沙箱、是否运行额外检查器，记录 JSON 中的真实判定。源码哈希一致和 Lean 编译成功均不能替代此项。

为避免在共享机整树重放，[judge.py](judge.py) 还支持固定 Lake 版本的双导出入口。`uv run --no-project python work/judge.py plan` 逐字核对配置、题面和 Lake 源码中列出的导出目标。实际阶段为 `statement`、`challenge`、`solution`、`compare`，一次调用一个阶段。题面模块只编入隔离目录。两次调用随工具链发布的 `leanexport`，导出目标均按 [Lake 源码](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lean/lake/Lake/CLI/Check.lean) 取值，导出流不作修改。比较前重查源码树、成功记录、两个输出摘要，调用 `lake comparator --config … --challenge-from-export … --solution-from-export … --inadvisably-no-sandbox --json`。本方式复用本地编译对象，用实际比较报告判断声明、公理和内核核验。须与无预存 `.lake` 目录的全新构建单独标明。准备计划本身不代表运行验收。

## 复用清单

[逐文件清单](verification/origin.tsv) 记录 [scope.tsv](verification/scope.tsv) 中每件核验过的 LeanVOA 文件。用 `uv run --no-project python work/origin.py` 在恢复原件与移植差分后重算。每行包含实际交付文件摘要、源文件路径和原件中的作者字段。缺少作者字段时仍沿用原件版权头和项目许可证。若另有跨文件选段，则在相同路径的原件外列出选段的原出处。仓库完整原件见 [原版](../input/leanvoa/)，分叉源码对应表见 [source.tsv](../input/port/source.tsv)。

* `release` 与 faedf8eb 逐字节相同。
* `port` 使用 72b113f9 的适配正文，恢复原模块路径并加出处。
* `edited` 在同名文件上作本端整理，包括缩小导入、直接引理、兼容性修改和证明的重新分段。
* `regrouped` 表示将原声明单独置入新文件，没有同名原文件。它们仍计入复用源码。

[验收过程](verification/judge.json) 由 `uv run --no-project python work/attest.py` 依据实际命令和导出记录生成。命令中的目录统一写作 `$UNIT`、`$RESEARCH`、`$HOME`。每一步分别记录退出状态、时间和摘要。只有 `compare` 阶段完成才有比较器判定。

[离线核对程序](evidence.py) 用 `uv run --no-project python work/evidence.py` 运行，无需构建缓存。它从原始快照和移植差分重建所选的 `solution --port --narrow` 图，核对交付源码与成功记录的逐文件摘要、题面、版本、配置及各阶段的源码树摘要。若存在比较报告，则比对原始 JSON 摘要，读取已保存的最终声明公理及判定。此程序只检查材料间的一致性。复验数学证明需调用 Lean。

## 审阅副本

[随稿说明](supplement.md) 给出双语口径、定理到证明的对应、旧稿范围及可移交的精简工程。[review.py](review.py) 只为与原验收摘要相同的源码树附上证据。[review_check.py](review_check.py) 在生成目录内名为 `verify.py`，核对文件及报告。包内 `evidence/scope.tsv` 和 `evidence/origin.tsv` 仅保留进入主线的记录，`evidence/run.json` 保留四阶段数据并省去本机参数路径。所有 Lean 源码和原始比较器 JSON 均原样保存。[archive.py](archive.py) 按校验清单归档，逐件读回压缩包复核。无须在打包时重新编译。
