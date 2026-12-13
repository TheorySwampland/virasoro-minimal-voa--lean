# Lean 形式化

## 成果入口

[完整 Lean 解答](output/Solution.lean)和[同权商版本](output/Atlas28/Actual.lean)已通过锁定工具链的逐模块编译。原题 [Comparator 判定](work/verification/comparator.json)为 **`accepted`**，采用双导出、默认内核、无沙箱。[定理全文](work/theorem.md)列出所有参数和约定，[Lean 终检](work/verification/Final.txt)给出真实类型和公理。核验状态见[记录](work/STATE.md)，恢复工程见[操作说明](work/README.md)。[中文对应](work/transition.md)与[英文论证](work/argument.md)按原题和原稿展开。

## 任务

### 形式化目标

证明 [Atlas #28](input/comparator/entry.md) 的 [Lean 原声明](input/comparator/Challenge.lean) `ResearchAtlas.Atlas0028VirasoroGradedUnitarity.graded_unitary`。以 [research-atlas-comparator 固定提交 72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity) 的[定义](input/comparator/Definition.lean)为准。对每个奇数 $q\ge5$ 和所有自然数权 $h$ 与长度 $p$，证明平面型在简单商的每一步非退化，且在与全部严格前步正交的非零商向量上有符号 $(-1)^p$。保留所有模字、同权全径向根测试、固定实字的共轭及第二槽反线性。

正式解答只能导入无占位的定义与已经证明的结果。不得加入计算公理、把纸面结论设作公理，或在解答中导入含目标占位的题面。按固定版本运行 Comparator，单列部分结论与工具链间的缺口。

### 已有材料

见[输入及归属](input/README.md)、[主证明](input/atlas/attempt/20261211-filtered-sign/proof.md)、[转接](input/atlas/attempt/20261211-filtered-sign/interface.md)、[上游](input/atlas/attempt/20261211-filtered-sign/upstream.md)和[当前状态](work/STATE.md)。先读两份独立审查。核对 [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965) 的实际声明、传递公理、许可和工具链。

### 资源和权限

* 仅写本单元。可读 Research 下的相关仓、工具和已有缓存，可联网查找文献、源码和依赖。保留并发工作和私仓同步机制，分批只提交本目录，不推送、不发布。
* 在共享 M2 8 核、24 GB 内存上，优先使用已有 mathlib 和 Lake overrides。Lean 编译与重核验在原目录逐项加前缀 `/usr/bin/lockf -k $HOME/Project/Research/research-task/.state/lock/lean.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1`。每次一条真实命令，每端至多一项排队，按模块释放，不嵌套。依最新调度，优先 Ising 全律唯一性，暂缓未启动的大批次、#28 全量转移及整套重放。只排确需的短编译或直接影响交付的验收。2026-12-12 05:05 UTC 另获协调端批准，实际简单商及长度二入口的净余 96 个模块可分段错峰。出现等待时优先让给 Ising 或临交付短验收。05:59 UTC 再获批在上述 96 项全部完成后按同样方式接续[额外的 26 个模块](work/current.txt)，用于简单仿射商入口。06:55 UTC 另获批至多 100 个全称转移所需的上游模块，逐模块错峰并优先让给 Ising。停止按权增加例子。07:39 UTC 本批上限增至 110 项，后续可在相同队列规则下，按真实仿射和陪集转移的最小依赖分段继续。长队或内存压力下暂停新增项。整树重建继续暂缓。
* 可调度 GPT-6.3-Astra 原生子代理，不另开 hc。按 Owner 最新指令控制运行与报告范围。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对其实际声明和假设。日常采用增量构建、复用编译结果；额外检查围绕具体问题展开，解决后继续推进证明。

将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时不能构建的源码也要保留。有复用价值的补充证明和备选路线也可保留。在 `work/STATE.md` 中记录当前进展、剩余条件和材料用途，方便后续接续工作。目标或工作方式发生变化时，同步修订对应说明。

## 交付

正式项目放在 `output/`，交付前确认构建通过。项目应有清楚的架构，并随附必要源码、修改过的第三方代码、工具链和依赖的版本及恢复说明，使其能够独立构建和分发。参考原文与采用版本保存在 `input/`。

将最终定理的实际完整 Lean 类型整理成便于 Owner 阅读的形式，保留全部参数和假设，包括隐式参数与类型类参数。说明自定义概念和额外假设，并列明实际公理依赖。Owner 核对陈述是否表达了原题，Lean 检查证明的正确性。

## 旧路径

`input/` 与验收记录 `work/verification/judge.json` 保留当时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/atlas/`、`zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/atlas/`、`task/research-swarm/lean/`，`zoo/resource/ising.lock` 现为 `research-task/.state/lock/lean.lock`。
