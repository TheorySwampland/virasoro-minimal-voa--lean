# Virasoro Graded Unitarity #28 · Interface Review

`2026-12-12 11:16`。**全参数纸面候选在审，先验证上游依赖、独立的奇异向量界和原题二层结论。建议暂缓全面启动。** [t14m 的原稿][attempt]已把核心问题缩至边界仿射商的分层定号。LeanVOA 的转移定理只缺这项输入，正流奇异向量计数可在没有定号假设时调用。与 [proof.md 的上游结果][paperchain] 一致，证明[所有保层分量均为零的情形][caseA]时可直接用这个计数，无需重建另一套严格嵌入与权重界。

本次核对 `research-atlas-cache@7a25168b` 的 [proof.md][proof] 和 [upstream.md][upstream]。引用按本机 Git 提交固定，远端若尚未同步，可在本机相同提交读取。没有独立复证这些手稿，没有编译、重跑公理审计或变更解答状态。[Comparator 的登记][status]仍是 `Partial upstream`。

## Transfer

[Popov–Rastelli v5][paper]（初稿 2026-11-04，修订 2026-11-20）将仿射转移列为条件定理。[LeanVOA v1.1][voa] 的 `main` 与标签在此次查询均指向 `faedf8eb`。以下“已有”指该提交的 Lean 声明，按原环境和所列前提评估可用性。[第 29 章][audit]报告转移仅依赖 `propext`、`Classical.choice`、`Quot.sound`，用的是[既有构建产物][fullsig]。

以 $Q$ 记 [Atlas 原题][atlas] 的奇数，$q$ 记新稿的仿射分母。取 $t\in\mathbb N$，$Q=2t+5$，$m=t+1$，$q=2m+1=Q-2$，令 $L$ 为 `twoSeriesLevels (t + 1)`。[TwoSeriesLevels.lean][levels] 中的 [level_eq][kA] 配合 [boundaryCharge][vcharge] 和 [boundaryMinimalCentralCharge][central] 给出如下参数。

$$
k_A=-2+\frac2q,\qquad k_U=-3-\frac2q,\qquad
L.c=\operatorname{boundaryCharge}(m+1)=13-\frac{12}Q-3Q.
$$

[参数对应][index]与原稿一致。转移入口是 [TwoSeriesGenIncl.lean][transfer] 的 `VOA.TwoSeries.JetPoincareTwo.twoSeries_gradedUnitary_of_affine_final t hA`。当 $Q=5$ 时传入 $t=0$，需要 $L_{-4/3}$。转移定理可写成下式。

```lean
GradedUnitary (affineForm L) (affineRealStructure L) (affineFlag L) →
  VirGradedUnitary L.c (targetRealStructure L)
```

* [TwoSeriesAffine.lean][affineData] 以简单商 $L_{k_A}(\mathfrak{sl}_2)$ 的归一化不变型、从普遍模下降的[紧实共轭][aParity]及修正滤过为输入。[AffineSl2GoodFiltration.lean][cost] 令流 $J^a_{-i-1}$ 和 Sugawara 模 $L_{-i-2}$ 各计一，$i\ge0$。对应 [strict.md][strict] 的正规积时，导数采用 $\partial^i/i!$，仍需明确从生成元字到商中各步的对应。辅助因子 $V^{k_U}$ 已有 [auxiliaryGradedUnitary][aux]，用普通流长，Sugawara 按二次流处理。$k_A>-2$，不能把辅助定理代给 `hA`。
* [TwoSeriesHodgeGeometry.lean][norm] 给真空归一化和两类生成元的滤过步。[TwoSeriesHodgeBG.lean][compact] 的 `affineCompactLayerData` 给滤过稳定、型的共轭相容、对称及对合。[aMode_rho][conj] 与 [aMode_adj][mode] 各有一个负号，合成后 Hermitian 伴随为 $E_n^\sharp=F_{-n},F_n^\sharp=E_{-n},H_n^\sharp=H_{-n}$。原稿改用三个 Hermitian 正交基向量，需要保持 $(E,F)=1,(H,H)=2$，核对基变换、结构常数的共轭符号及 Casimir 因子 $2j(j+1)$。
* 结论 [VirGradedUnitary][vir] 对简单 Virasoro 商的每个整数权、每个自然数长度同时给出非退化和带符号正定性。独立的 [boundary_gradedUnitaryThroughTwoAt][through] 对 $n=m+1\ge2$、任意权与任意实结构成立，按 [ThroughTwo 的定义][throughDef] 仅限 $p\le2$。这两项都还需要转为 [Challenge.lean][challenge] 中的平面型。

## Independent input

可用 [TwoSeriesSpectrumModel.lean][spectrum] 的 `TwoSeriesSocleModel.grSpectrum` 在实际仿射分次商上取得 `rank_le`。[第 29 章][stale]说明旧注释已过期，库中尚无将此结果整合为单一定理的声明。与 [upstream.md][upstream] 逐项对照后，以下组合只用 $m\ge1$，不要求 `hA`。

1. [TwoSeriesDSSlice.lean][detect] 和 [TwoSeriesArakawaUnconditional.lean][arakawa] 给 `twoSeriesModelDetects_of_dsSlice t (dsSliceMap _ _) (twoSeries_sliceArakawa t)`。[第 29 章][detectAudit]记录已单独核对这一组合。配上 [twoSeriesModelCharacter_all][char] 得到 [StrictModelMap][strictModel]，从第 $r$ 层分次商单射到模型，保持共形权并交织非负流。这是逐层线性映射，不能直接当成草稿所述的微分代数同态。
2. [symArrangementInclusion][sym] 经 [jetPoincareCoreT0_of_symArrangement][t0]、[jetPoincareCore_of_T0][core]、[jetPoincareHigh2_of_core 和 jetPoincareHigh_of_two][high] 给出 [modelSocleMembership_of_jetPoincare][mem] 的输入。接 [modelSocleSpectrum_of_membership][modelSpec] 和 [twoSeriesSocleModel_of_strict][socle]，取 `grSpectrum.rank_le`，结论见 [TwoSeriesSocleSpectrum][directRank]。这一链可与转移的末步分开用，避免先假设分级幺正。
3. [sing][sing] 和 [SocleSpectrum][rank] 统计被全部正流杀死且 $F_0 v=0$ 的**最低权**向量，电荷 $-2j$。[grDeg_finiteDimensional][grdim] 已给逐权有限维性。仍须把正交层映到 `GrA` 并在正流不变子空间取最低权向量，才能将[原稿的自旋 $j$ 分量][caseA]代入。[height.md][height] 使用最高权 $+2j$，不能直接沿用电荷。
4. 非零空间迫使出现相同权 $h$ 和长度 $j$ 的 [socle 标签][label]。其定义是 $h=j+\sum_{t=1}^{m-1}(c_t^2+c_t)+\operatorname{inv}$。这里 $c_t\le j$，逆序数至多 $j^2$，所以 $h\le m j(j+1)$。若 $j=0$ 则 $h=0$，若 $j>0$ 则 $h<qj(j+1)/2$。此弱界已够[排除所有 $A_i v=0$ 的情形][caseA]。[proof.md][paperchain] 按阈值细分逆序，给出更强界。此处只核对调用条件。

## Affine audit

[proof.md][proof] 在“仿射前提的证明”中采用直接的流模平方和推导，[affine.md][affine] 给出复形版本。下表按前者估计。

| 原稿位置 | 可复用的入口 | 需补的证明或审查 |
| --- | --- | --- |
| [非退化归纳][nondeg] | [CurrentSystem][system] 及 [layerNondegenerate_of_lower][nowall] 只需补齐流系统、当前权的全空间非退化和低权逐层正性，未假设 $k<-2$。 | 为简单商修正滤过补实例。应核实负流张成、全空间非退化、[普遍模 Sugawara 恒等式][suga] 经商下降，特别是零模项与正模项的因子二。 |
| [分层与伴随][layer] | [aMode_flag 和 aMode_adj][mode]、[aZeroModesPreserveLayers][zero] 可独立调用。[modForm][mod] 构造 $G$ 用双线性正交关系的对称性、当前权各步非退化及有限维。 | `aMode_shifts` 的类型含 `hA`，[layerDeg_shifts][allshift] 也要求所有权重已非退化。归纳中只可用已知权重范围上的结论，区分 $G$ 非退化和 $G$ 正定。 |
| [流模恒等式 (4)–(5)][modes] | [TwoSeriesKoszulSymbolMaps.lean][dce] 的 `dCE_facts` 属于转移中的 BRST 复形，已要求 `hA`。 | 另核 $B_i^\dagger=-E_i$、取对易子的升降分量、换元消项和平方和。混合对易子只在 $B_u v$ 上调用，须保证所有中间权不超过归纳上界，并约定 $E_s^c=0$ 于 $s\le0$。 |
| [排除错号][exclude] | 奇异向量计数只处理 $a(v,v)=0$。 | 须核水平自旋分解、$X$ 保持等型分量、式 (6) 和以 $a+b$ 对角化 $G$（含 $\lambda=0$）。$b(v,v)=0$ 还要把前层负流投影的像识别为分次商中的乘法像，证明余核由纯 Sugawara 字张成，故只有平凡水平作用。 |

## Atlas interface

[proof.md 的最后一节][return] 给出纸面对应。[Definition.lean][definition] 与 [GradedUnitarity.lean][gu] 的对照还需四步。

1. **长度。** 令 $\pi$ 将 `State` 中的单字送到 $[L_{-2-n_1}\cdots L_{-2-n_r}\Omega]$ 并线性延拓。[第 19 章][l19] 的 [goodFil][flag] 定义为排好序的字张成空间的商像。[negWordVir_mem_virFil][sort] 已覆盖任意次序且不增加长度。还须写明 `weight`、`energyVir`、`ket` 的索引转换，证明 `InStep h p` 的像恰为 `pieceIn p h`，严格小于 $p$ 对应 `pieceLT`，$p=0$ 时下步为零。
2. **实结构。** [targetRealStructure][target] 用 [virasoroSimpleRealStructure][real]，`parity := fun _ => 1`。这与 [Atlas 的修正][atlas] $s=(-1)^{2h+d}=1,d=0$ 一致。$(-1)^p$ 是新层的符号。`rho_mkQ_negWordVir` [固定所有实字][fix]，对复系数取共轭。[rhoStableOn_vir_pieceIn][stable] 对**全部** $p$ 成立。故可用 [orthogonal_gradedSesq_eq][ortho] 将双线性型 $\beta$ 的正交补换成 $K(x,y)=\beta(\rho x,y)$ 的正交补。Atlas 共轭第二变量，径向对应式须写成 $S(a,b)=K(\pi b,\pi a)$。对角样例检查不出变量次序错误。[IsPosOn][positive] 给出正实数等式，可以直接取实部。
3. **径向根。** [virWord_adjoint][word]、[universal_gram_entry][poly]、[Bsimp_leftRadical][rad] 和 [gram_simple_negWord][gram] 已给伴随、规范化多项式及商上的配对。仍要按 `commute`、`vacuumMoment` 的深度和前后缀证明有理递归与配对一致，包括带插入模的 `matrixElement`。再由同权字张成及异权正交，证同权支撑的 $a$ 满足 `NullAt Q h a` 当且仅当 $\pi a=0$。`NullAt` 测试所有同权字，不能仅测当前步。
4. **平面型。** `planeEntry` 插入 $D^j E^j/(j!)^2$，$D=L_{-1}, E=L_1$。需接成 $B_h(a,b)=\sum_{j=0}^h S(E^ja,E^jb)/(j!)^2$，这里 $S$ 已通过 $\pi$ 传到商。上游已有 [L_neg_one_goodFil][translation]，还需落实 $E$ 保持长度和分层正交的传递。[source.md][source] 对准初级权 $\Delta>0$、$h=\Delta+r$ 的塔给出 $B_h=\alpha S$，其中 $\alpha=(2\Delta)_{2r}/(r!(2\Delta)_r)>0$ 依赖 $\Delta$。真空单列。也可直接用上式核对各径向正交层在 $E$ 下的归属、层间混合项为零及 $j=0$ 项严格性，沿 [layerDecomposition][split] 的径向分解得每步平面非退化。只做 $p\le2$ 时可改用[局部分解引理][localsplit]，只需前一步非退化。

最小验收样例为 $h=0$ 的真空、$h=1$ 的空权、长度一的 $T$ 与 $L_{-3}\Omega$。后者的对角值为 $S=2c_Q$、$B_3=10c_Q$，两者符号相同而数值不同。另用 $S(iT,T)=i c_Q/2$ 检查共轭方向，用 $Q=5,h=4$ 的 $L_{-2}^2\Omega-\tfrac35L_{-4}\Omega$ 检查非零字组合在简单商中为零。

## Estimate

[LeanVOA][voa] 为 Apache-2.0，Lean `4.35.0-rc3`、[Mathlib `b63f6e8a`][vmath]。[Comparator][cmake] 为 [Lean `4.37.0-rc1`][ctool]、Mathlib `31ce06ea`。在固定提交中忽略注释识别 `import`，按 `VOA.*` 递归去重。模块数含入口，物理行数含空行和注释，均不含 Mathlib。`TwoSeriesGenIncl` 为 1,300 个模块、370,050 行，`VirasoroLengthTwoLayerPositive` 为 166 个模块、63,547 行。合并两入口与 `VirasoroUniversalPairing`、`VirasoroFiltrationTranslation`、`AffineSl2BelowCriticalNoWall` 为 1,302 个模块、370,972 行。统计基于提交归档，不代表最小证明依赖，未验证可在 Comparator 版本下重建。

| 交付范围 | 预估净增千行 |
| --- | ---: |
| 识别商、径向递归、两种配对及层分解，先验收无界 $Q,h$ 的 $p\le2$，再接一般转移结论 | 5–12 |
| 实际仿射商的流系统、分层投影、非退化及最低权计数接口 | 5–13 |
| 流模平方和、谱分解、两种边界情况及全参数归纳 | 8–20 |
| 同一工具链下合计，假设纸面论证通过独立复核 | **18–45** |

按现行换算约占 codex4 参考周额度 **1.8%–4.5%**。这是[规划估算][calibration]，未含上游移植修复或纸面缺口，不能由 37 万行依赖推算兼容性成本。[旧评估][old] 的 9–19 千行针对 91 个矩阵的有限证书，路线与范围不同。

建议首轮先在同一工具链上验证转移入口及其传递公理，分别验收不带 `hA` 的奇异向量界与只加入 $p\le2$ 的原题两条结论。对完整原题，待平方和恒等式及 $b(v,v)=0$ 的余核论证审定、上游兼容性确认后再决定是否全面启动。

[attempt]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/ATTEMPT.md
[paperchain]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L17-L43
[caseA]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L125-L126
[proof]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md
[upstream]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/upstream.md
[status]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0028-virasoro-graded-unitarity/status.toml
[paper]: https://arxiv.org/abs/2611.06616v5
[voa]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/README.md#L1-L27
[audit]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2824-L2827
[fullsig]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L3072-L3088
[atlas]: https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/28-virasoro-graded-unitarity.md#L9-L21
[levels]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L213-L236
[kA]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L87-L104
[vcharge]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoBoundary.lean#L32-L40
[central]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoArithmetic.lean#L295-L298
[index]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2778-L2795
[transfer]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L293-L306
[affineData]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L34-L45
[aParity]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L93-L133
[cost]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L53-L86
[strict]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/strict.md
[aux]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L145-L159
[norm]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGeometry.lean#L67-L87
[compact]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L542-L569
[conj]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L603-L608
[mode]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L79-L104
[vir]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGradedUnitarity.lean#L140-L149
[through]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoLayerPositive.lean#L743-L766
[throughDef]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoLayerPositive.lean#L552-L566
[challenge]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Challenge.lean#L8-L16
[spectrum]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSpectrumModel.lean#L87-L97
[stale]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2967-L2982
[detect]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesDSSlice.lean#L359-L365
[arakawa]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArakawaUnconditional.lean#L505-L509
[detectAudit]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L2485-L2497
[char]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharEndpoint.lean#L96-L110
[strictModel]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L309-L324
[sym]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L281-L287
[t0]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementSym.lean#L224-L227
[core]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesPoincareZero.lean#L259-L264
[high]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L433-L444
[mem]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighEndpoint.lean#L100-L105
[modelSpec]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelSocleEndpoint.lean#L229-L238
[socle]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L326-L345
[directRank]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L145-L154
[sing]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L44-L57
[rank]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L220-L227
[grdim]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L72-L90
[height]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/height.md
[label]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L277-L300
[affine]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/affine.md
[nondeg]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L45-L58
[system]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalNoWall.lean#L64-L104
[nowall]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalNoWall.lean#L292-L309
[suga]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalCompact.lean#L203-L209
[layer]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L60-L68
[zero]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGood.lean#L270-L290
[mod]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/ConcreteHodgeLayers.lean#L295-L320
[allshift]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/BRSTGoodnessMatter.lean#L168-L174
[modes]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L68-L104
[dce]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulSymbolMaps.lean#L204-L219
[exclude]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L106-L128
[return]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L130-L147
[definition]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Definition.lean#L21-L84
[gu]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L503-L558
[l19]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex#L983-L1058
[flag]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L72-L85
[sort]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/LeeYangCharacterSorting.lean#L103-L118
[target]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L163-L165
[real]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroRealStructure.lean#L243-L276
[fix]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoBoundarySemantic.lean#L40-L47
[stable]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoBoundarySemantic.lean#L91-L126
[ortho]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L464-L496
[positive]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L296-L300
[word]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroWordPairing.lean#L20-L38
[poly]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroUniversalPairing.lean#L184-L194
[rad]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L69-L91
[gram]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L132-L154
[translation]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroFiltrationTranslation.lean#L193-L212
[source]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/source.md
[split]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L592-L599
[localsplit]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L413-L427
[vmath]: https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/lake-manifest.json#L1-L13
[cmake]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/lakefile.toml#L1-L15
[ctool]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/lean-toolchain
[calibration]: https://github.com/TheorySwampland/planar-n4-amplitude--lean/blob/main/research/six-point-monotonicity-lean/work/calibration.md
[old]: https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/lean/review/partial-algebra.md#virasoro-graded-unitarity-28
