# 接续稿

此处是**未经完整编译的 Lean 候选源码**。当前证据见[状态](../work/STATE.md)，已核验的独立组件见[输出入口](../output/Atlas28.lean)。文中的代码声明名便于定位，不代表已被 Lean 接受。

## 从末端回读

1. [Solution.lean](Solution.lean) 保留固定题面中的定理名、参数和结论。解答不导入题面，也不使用其占位。它调用已验的 [Link.from_rank](../output/Atlas28/Link.lean) 和待验的 [rank_input、transfer_input](Atlas28/Actual.lean)。
2. [Link](../output/Atlas28/Link.lean) 和原接法 [Transfer](Atlas28/Transfer.lean) 的转移定理取指标 $t$，上下游各自的真实索引为 $m=t+1$ 和 $Q=2t+5$。[Virasoro](../output/Atlas28/Virasoro.lean) 对应字、商、实结构和两个平面测试。另有[长度二核对入口](../output/Atlas28/ThroughTwo.lean)，从全题依赖中分离。
3. [Factor](../output/Atlas28/Factor.lean) 和 [Coset](../output/Atlas28/Coset.lean) 分别核对实际仿射流、双线性型、滤过和实结构的同一性。[Transport](../output/Atlas28/Transport.lean) 将上游的同一份谱分作两路使用。[Rank](../output/Atlas28/Rank.lean) 接收边界指标等式、紧实结构的流作用和 [Spectrum](Atlas28/Spectrum.lean) 的秩上界。奇异谱由[全指标射流引理](../output/Atlas28/Poincare.lean)经 [Membership](../output/Atlas28/Membership.lean) 统一处理正次数，配合待验的切片检测、特征标和严格模型构造。[Actual](Atlas28/Actual.lean) 分别用它的秩分量以及完整谱，后者供上游的 `twoSeries_gradedUnitary_of_socleSpectrum` 使用。秩界给出 [AffineStep](../output/Atlas28/AffineStep.lean) 的奇异符号界。[Conjugation](../output/Atlas28/Conjugation.lean) 另从真空模构造紧共轭并证明唯一性。归纳中水平像、正流核和 Sugawara 恒等式分别来自 [Corrected](../output/Atlas28/Corrected.lean)、[Creation](../output/Atlas28/Creation.lean) 及 [Wakimoto](../output/Atlas28/Wakimoto.lean)。[Direct](Atlas28/Direct.lean) 保留使用完整上游紧结构包的另一写法，依赖 [Horizontal](Atlas28/Horizontal.lean)、[Joint](Atlas28/Joint.lean) 和 [Sugawara](Atlas28/Sugawara.lean)，不在主入口。
4. [Affine](../output/Atlas28/Affine.lean) 把低权归纳、[有界投影](../output/Atlas28/Affine.lean)和[最低权符号](../output/Atlas28/Projected.lean)结合。分次商仅在保层能量为零时使用。降层能量为零时，[零模像](../output/Atlas28/Affine.lean)与伴随已足够。
5. [平方和](square/interface.md)与[论文映射](../work/transition.md)列出更细的对应。抽象模块只需要 mathlib。先核查独立输入 [Height](../output/Atlas28/Height.lean)、[SugawaraSum](../output/Atlas28/SugawaraSum.lean)、[水平作用引理](../output/Atlas28/Affine.lean)，再核实 [CurrentData.all_weights](../output/Atlas28/Affine.lean) 的传递公理和全体字段。实际模型的定号需要所有字段的证明。

## 验收界线

* [Audit.lean](Audit.lean) 是整题未来的检查入口。它依赖 `Solution`，当前没有整题的运行记录。
* `SimpleAffine.of_gap`、`SimpleAffine.of_rank` 与 `SimpleAffine.compact_of_rank` 已逐个编译通过。仍须实际验证 `actual_spectrum`、`actual_rank`、`affine_input` 和末端定理，再按 [Comparator 配置](../work/comparator.json) 核验。
* 题面在独立目录的编译及导出已经完成，见[导出过程](../work/verification/judge.json)。上游与本端归档均不含编译缓存。全称转移按 [ENTRY](../ENTRY.md) 约定的窗口逐项继续，尚未获准整套重放。源码恢复与依赖清单检查不执行 Lean，见[恢复说明](../work/README.md)。
