# 上游依赖核对

采用 [Popov–Rastelli，arXiv:2611.06616v5](https://arxiv.org/abs/2611.06616v5) 及 [LeanVOA 代码](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965) 的 `faedf8eb9e3fe275d3ac09e645aac694e496e965`。本次核对到声明、定义和依赖组合，未运行 Lean。下列引用区分仿射分级幺正性作为前提出现的位置与无需该前提的结果。

## 对照

| 本文 | 上游 | 用途 |
| --- | --- | --- |
| 仿射分母 $q=2m+1$，目标 $Q=2m+3$ | [twoSeriesLevels m](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L213-L237) | 仿射 $k=-2+2/q$，辅助 $\ell=-3-2/q$，目标中心荷 $c_Q$ |
| $S,\mathcal R$ 在简单商 $L_k(\mathfrak{sl}_2)$ | [affineForm 与 affineFlag](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L34-L45)，[affineRealStructure](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L88-L108) | 规范化不变型，流与 Sugawara 同计一次，紧共轭 |
| 低权符号蕴含当权每步非退化 | [CurrentSystem.layerNondegenerate_of_lower](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalNoWall.lean#L290-L301) | 抽象引理不要求 $k<-2$，所需 Sugawara 等式在本文 (3) |
| 实际分次商的正流奇异空间 | [sing](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L44-L53)，[SocleSpectrum.rank_le](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L221-L228) | 用水平最低权，电荷 $-2j$ 对应自旋 $j$ |
| 从仿射端到目标 | [twoSeries_gradedUnitary_of_affine_final](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L299-L306) | 参数为 $m-1$，唯一数学假设是本文所证的仿射分级幺正性 |
| 目标中的 $\rho$、$G_p$ 及对角值 | [第 29 章](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L628-L658) 与[第 19 章](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex#L983-L1058) | 规范化简单 Virasoro 商，分拆基共轭，长度滤过 |

若 $\beta$ 为规范化不变双线性型，[上游半双线性型](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex#L495-L516) 为 $\beta(\rho u,v)$。与题设一致，本文取第一槽线性的 $S(u,v)=\beta(u,\rho v)$。两端 $\beta$ 对称且 $\beta(\rho u,\rho v)=\overline{\beta(u,v)}$，后者由实共轭保持真空、顶点运算及规范化不变型的唯一性得到。故两种约定互为转置及复共轭，伴随、对角值和正交层不变。用 $\beta$ 或 $S$ 测限制根和相邻步正交性也一致，因为每步都被 $\rho$ 保持。

## 为什么奇异空间计数不循环

[第 29 章的说明](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2967-L2987)指出，早期注释将后来已补齐的输入标为开放。对任意 $m\ge1$ 和滤过度 $p$，以下是取得实际分次商上计数的组合顺序。它在转移证明中位于使用仿射正性之前。

1. 取 $a=m-1$。[切片检测的合成说明](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2480-L2496)用 [twoSeries_sliceArakawa](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArakawaUnconditional.lean#L505-L511) 和 [twoSeriesModelDetects_of_dsSlice](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesDSSlice.lean#L359-L365) 得到模型检测，即仿射零向量在相应符号模型中为零。[twoSeriesModelCharacter_all](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharEndpoint.lean#L97-L111) 已给全参数的模型角色界。这两个输入给出保共形权并交织非负流的逐层线性单射。这一用途不要求上游的单射是微分代数同态。
2. [symArrangementInclusion](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L282-L290) 和 [jetPoincareCoreT0_of_symArrangement](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementSym.lean#L225-L229) 给出射流理想的 Poincaré 引理所需初始结论。依次用 [jetPoincareCore_of_T0](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesPoincareZero.lean#L260-L269)、[jetPoincareHigh2_of_core 与 jetPoincareHigh_of_two](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L433-L446)、[modelSocleMembership_of_jetPoincare](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighEndpoint.lean#L102-L106) 及 [modelSocleSpectrum_of_membership](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelSocleEndpoint.lean#L229-L240) 得到模型奇异空间计数。
3. [twoSeriesSocleModel_of_strict](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L333-L347) 接受以上检测、角色界和模型计数。由 [TwoSeriesSocleModel.grSpectrum](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSpectrumModel.lean#L88-L97) 拉回并取其 rank_le。由 [SocleIndex 与 socleDegree](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L278-L297) 的次数及电荷定义，得到[主证明](proof.md)的式 (1)。这里并未调用转移的结论，也没有把带有未满足前提的模型当成现成对象。

就奇异空间计数而言，主证明只需要式 (2) 的不等式。[严格嵌入](strict.md)及[外代数插值](height.md)直接给出它。此套推导在收到上游计数的精确位置之前已写入本次尝试。自旋量模型、严格性及更强的计数已有上述 LeanVOA 先例，不将这三个结论另计为本次新结果。两套论证给出的共同界为 $h\le j+(m-1)j(j+1)$。

## 转移的范围

使用全名 `VOA.TwoSeries.JetPoincareTwo.twoSeries_gradedUnitary_of_affine_final`，对应[书中第 29 章的主定理](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2759-L2816)。同名较短的旧声明可能还要求切片或排列理想假设。最终声明中这些额外假设已经消除。此转移在任意权都固定实际长度滤过，并不只计算总签名。按陪集参数复算，

$$
k+1+\ell=-4,\qquad
1-\frac6{(k+2)(k+3)}
=1-\frac{3q^2}{q+2}
=13-\frac{12}{Q}-3Q .
$$

论文摘要中仿射假设的角色很重要。已证的普遍仿射 $V^\ell$ 用普通 PBW 长度且 $\ell<-2$，它只是辅助因子。本次填补的是 $k>-2$ 时简单仿射 $L_k$ 的正性。[主证明的式 (5)](proof.md#仿射前提的证明)利用两次降权后的平方和选出符号。按此组合，原题不再有仿射正性的条件前提。
