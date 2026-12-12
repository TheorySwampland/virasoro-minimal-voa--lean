# 备选论证

全题已经移到[正式入口](../output/Solution.lean)，实际类型与公理见[终检](../work/verification/Final.txt)。此处保留早期另一条接合路线。以下五个 Lean 文件均不在正式解答的导入图内，也不计入编译通过的范围。

* [Transfer](Atlas28/Transfer.lean) 直接导入上游 `TwoSeriesGenIncl` 的最终条件转移。正式解答在 [Transport](../output/Atlas28/Transport.lean) 处直接使用同一份奇异谱，并在 [Spectrum](../output/Atlas28/Spectrum.lean) 无条件构造它。
* [Direct](Atlas28/Direct.lean) 尝试在完整的陪集实结构环境中调用 [Horizontal](Atlas28/Horizontal.lean)、[Joint](Atlas28/Joint.lean) 和 [Sugawara](Atlas28/Sugawara.lean)。正式解答先对任意非临界等级的简单仿射商证明[三个一般引理](../output/Atlas28/SimpleAffine.lean)，再用 [Factor](../output/Atlas28/Factor.lean) 和 [Coset](../output/Atlas28/Coset.lean) 对接实际模型。这样仿射归纳的输入和陪集转移的输入可以分别审计。
* [平方和接口](square/interface.md) 解释有限投影计算。[原稿对应表](../work/transition.md) 给出最终实例化。

恢复上游原版或未缩减兼容版的方法见[源码恢复](../work/README.md)。本地备选稿未进入整题核验。
