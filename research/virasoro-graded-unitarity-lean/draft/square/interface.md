# 平方和与最低权的接口

对应[原稿](../../input/atlas/attempt/20261211-filtered-sign/proof.md)式 (3)–(6)、[接口稿](../../input/atlas/attempt/20261211-filtered-sign/interface.md)和[独立复核](../../input/review/virasoro-proof.md)的矩形截断。下列名称均在 `Atlas28.Square`，另标名称空间者除外。实际编译范围以[单元记录](../../work/STATE.md)为准。

## 归一化

令 $M_a(r)$ 表示 `M a r`，$r\in\mathbb Z$。与 [LeanVOA 的 Chevalley 对易式](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L311-L323)对应时取 $\iota=\operatorname{Fin}3$，顺序 $e,f,H$。给定实际简单商上的模式作用，配套参数如下。

| 参数 | 取值 | 用途 |
| --- | --- | --- |
| `s` | [adjointColour](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VermaDual.lean#L22-L26) | 交换 $e,f$，固定 $H$ |
| `d` | [sugawaraWeight](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalCompact.lean#L130-L133) | $1,1,1/2$ |
| `f a b c` | `VOA.AffineVOA.fabc a b c` | $[X_a,X_b]=\sum_c f_{ab}^c X_c$ |
| `z a b m` | $(m:\mathbb C) k\,\kappa(a,b)$ | 中心项，只有 $m+n=0$ 时出现 |

[SquareCurrent](../Atlas28/SquareCurrent.lean) 的 `DualColours s d f` 要求 $s^2=1$ 和 $d_b f_{a,s(b)}^{s(c)}=-f_{a,c}^b d_c$。这是普通基与对偶基的关系。正交归一 Hermitian 基可取 $s=1,d_a=1$，此时仅需后两指标反对称。令

$$
J_a(n)=M_a(n),\qquad N_a(n)=d_a M_{s(a)}(-n).
$$

对应 `posMode M` 和 `negMode M s d`。所有平方和遍历 `modes ι h`，即全部颜色和 $1\le n\le h$。乘积取矩形，绝不预删 $n+\ell>h$ 的项。

## 单投影

在能量公式中，$G$ 取为已经乘入 $(-1)^{p+1}$ 的上层 Hermitian 型，使用 LeanVOA 的首槽反线性约定。这里 $p$ 是前一步，原稿的当前层编号换为 $p+1$。将未乘符号的型记作 $S$，令 $P$ 为到 $\bigoplus_{0\le b\le h}R_{p,b}$ 的 $S$ 自伴投影，$Q=1-P$。

[SquarePrefix](../Atlas28/SquarePrefix.lean) 的 `exists_onto` 用 $R_{p,b}$ 的有限基求解投影方程。将各个投影从 $b=0$ 加到 $b=h$，`exists_stepProjection` 用异权正交和限制型分离获得 `StepProjection R p h S P`。环境空间可无限维。前步为 $p=0$ 时仍投影到真空步，正权的整个第零步由归纳起点处理。

[SquareLayer](../Atlas28/SquareLayer.lean) 的 `StepProjection.signed` 允许同一投影用于乘入符号的 $G$。`upper_mem` 和 `lower_mem` 分别给出第 $p+1$ 层和第 $p$ 层的归属。`F_mem` 先在权 $h-n-\ell$ 证明双流像的归属，`X_mem` 用升权负流时，作用对象只在权 $h-\ell$。`upper_pos`、`lower_pos` 和 `pair_nonneg` 均只要求严格低权的分层符号。

[SquareProjection](../Atlas28/SquareProjection.lean) 使用 $A=QJ$、$D=J$、$B=PJ$、$E=QN$。在实际输入上 $D$ 的参数始终已落入前一步，故此处可直接使用 $J$。$E$ 已吸收 $d$，后续不得再乘一次。定义

$$
X=\sum_u E_u B_u,\qquad U=\sum_u N_u J_u.
$$

分别是 `X (lower P J) (upper P N) h` 和 `X J N h`。后者等于原稿式 (3) 的右侧。前者限制到顶层后才是 [LowestSign](../Atlas28/LowestSign.lean) 的 `LayerSign` 所用的 $X$ 参数。对嵌入 `inc`，下式按定义成立。

```lean
Atlas28.Lowest.weightedEnergy h d S inc L v w =
  Atlas28.Square.energy L h d S (inc v) (inc w)
```

这里 $L$ 作用在环境空间。保层能量 $a$ 取 `L = upper P J`、`S = G`，降层能量 $b$ 取 `L = lower P J`、`S = -G`。

## 声明与条件

| 原稿 | 入口 | 需要的输入与结论 |
| --- | --- | --- |
| (3) 升一层分量 | `StablePrefix.sugawara` | $P x=x$，$y=\alpha x+\beta C_0x$，推出 $Py=y$。对 $x=PJ_i v$ 使用 $y=Ux$。 |
| (4) | `CurrentLaw.at_vector`、`CurrentAt.project`、[Square](../../output/Atlas28/Square.lean) 的 `F_eq` | 从非负流保前步、流模对易、上述 $P Ux=Ux$ 和 $n>h$ 的正流截止得到两种 $F_{iu}$ 写法。 |
| (4) 至 (5) | `sum_correction`、`contraction` | 换元 $\ell=n+r$，交换两颜色，得到 $\sum_u E_uF_{iu}v=A_iXv$。中心项与零模在 $Q$ 下消失。 |
| (5) | `square_identity`、`projected_nonneg` | 前者在实部给出精确等式。后者使用低权 $-\operatorname{Re}G(F_{iu}v,F_{iu}v)\ge0$，推出 $-\operatorname{Re}a(Xv,v)\ge0$。 |
| (6) | `Pairing.split_energy`、`Pairing.lower_energy` | $a(v,w)-b(v,w)=G(Uv,w)$，以及当 $Pw=0$ 时 $G(Xv,w)=-b(v,w)$。 |
| 最低权 | [SquareHorizontal](../Atlas28/SquareHorizontal.lean) 的 `Covariant.X_comm`、`CurrentLaw.energy_adj` | 水平作用对普通基与对偶基的矩阵互为负转置。若 $Py=0$，则 $a+b$ 在 $x,y$ 上具有所需的零模伴随。 |

[LowestCurrent](../Atlas28/LowestCurrent.lean) 将 `DualColours` 的有限检验和 Casimir 的最低权计算专用于 Chevalley 基。实际简单商仍需给出 `CurrentLaw`、逐权的过滤和伴随性质、Sugawara、低权的归纳起点，以及奇异向量和余核两个分支。平方和与单投影结果只在明确输入下成立。

## 接续点

2026-12-12 03:51 UTC 时，主端已用 Lean 4.37.0-rc1 编译 `Atlas28.Square`。队列与运行合计 67.82 秒，实际编译 2.17 秒，最大驻留 834,961,408 字节，峰值占用 207,814,688 字节。两处未用章节变量警告，分别是 `F_swap` 的 `[Fintype ι]` 和 `half_square` 的 `[Module ℂ W]`。主端按新资源调度撤回尚在等待的投影模块。以下五个文件已有完整候选源码，暂未编译。

* `SquareProjection` 依赖 `Square`，`SquareCurrent` 再依赖 `SquareProjection`。
* `SquareHorizontal` 依赖 `SquareCurrent`，供 `LowestCurrent` 调用。
* `SquarePrefix` 依赖 `SquareCurrent` 和 `Lowest`。
* `SquareLayer` 依赖 `SquarePrefix` 和 `Layer`。

重核时检查 `square_identity`、`CurrentLaw.energy_adj`、`exists_stepProjection` 和 `StepProjection.pair_nonneg` 的实际类型与传递公理。现阶段未执行这些公理检查，未运行 Comparator。
