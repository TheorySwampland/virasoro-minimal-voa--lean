# 接续稿

此处是**未经完整编译的 Lean 候选源码**。当前证据见[状态](../work/STATE.md)，已核验的独立组件见[输出入口](../output/Atlas28.lean)。文中的代码声明名便于定位，不代表已被 Lean 接受。

## 从末端回读

1. [Solution.lean](Solution.lean) 保留固定题面中的定理名、参数和结论。解答不导入题面，也不使用其占位。它调用 [from_affine](Atlas28/Transfer.lean) 和 [affine_input](Atlas28/Actual.lean)。
2. [Transfer](Atlas28/Transfer.lean) 的转移定理取指标 $t$，上下游各自的真实索引为 $m=t+1$ 和 $Q=2t+5$。[Virasoro](Atlas28/Virasoro.lean) 对应字、商、实结构和两个平面测试。另有[长度二核对入口](Atlas28/ThroughTwo.lean)，从全题依赖中分离。
3. [Actual](Atlas28/Actual.lean) 中的 `data` 是唯一将具体边界模型接到 [CurrentData](../output/Atlas28/Affine.lean) 的地方。实际类型见[已核验的连接](../work/verification/Connection.txt)，其中 `current_of_compact` 包含对紧共轭、流代数及步移的统一处理。交叉核对 [Joint](Atlas28/Joint.lean)、[Sugawara](Atlas28/Sugawara.lean)、[Horizontal](Atlas28/Horizontal.lean) 和 [Spectrum](Atlas28/Spectrum.lean)。`kAct` 是流的中心项指标，`kA` 是载体的指标，二者的等式在上游 `CosetLevels.kAct_eq`。
4. [Affine](../output/Atlas28/Affine.lean) 把低权归纳、[有界投影](../output/Atlas28/Affine.lean)和[最低权符号](../output/Atlas28/Projected.lean)结合。分次商仅在保层能量为零时使用。降层能量为零时，[零模像](../output/Atlas28/Affine.lean)与伴随已足够。
5. [平方和](square/interface.md)与[论文映射](../work/transition.md)列出更细的对应。抽象模块只需要 mathlib。先核查独立输入 [Height](../output/Atlas28/Height.lean)、[SugawaraSum](../output/Atlas28/SugawaraSum.lean)、[水平作用引理](../output/Atlas28/Affine.lean)，再核实 [CurrentData.all_weights](../output/Atlas28/Affine.lean) 的传递公理和全体字段。实际模型的定号需要所有字段的证明。

## 验收界线

* [Audit.lean](Audit.lean) 是整题未来的检查入口。它依赖 `Solution`，当前没有整题的运行记录。
* 不能由 `Actual.data` 的定义文本推定每个字段已通过类型检查。首先在锁定版本中验证该结构的构造。其后检查 `affine_input` 和末端定理，再按 [Comparator 配置](../work/comparator.json) 核验。
* 上游与本端归档均不含编译缓存。当前禁止启动全量转移、大批次重编和整套重放。源码恢复与依赖清单检查不执行 Lean，见[恢复说明](../work/README.md)。
