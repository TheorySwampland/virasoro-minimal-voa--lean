# 证明对照

以原题参数 $Q$ 记自然数奇数，$Q=2t+5$，仿射指标 $m=t+1$。仿射层的电荷用 $c$，Virasoro 中心荷用 $c_Q$。保留 [原证明](../input/atlas/attempt/20261211-filtered-sign/proof.md)、[接口](../input/atlas/attempt/20261211-filtered-sign/interface.md) 与[审查](../input/review/virasoro-proof.md) 的区分。以下是数学对应，编译证据单见[状态](STATE.md)。

## 商与平面型

| 原稿位置 | Lean 入口 | 精确范围 |
| --- | --- | --- |
| 接口稿，真空词的递归余量 | [VacuumData.commute_eq、vacuumMoment_go_eq、matrixElement_eq](../output/Atlas28/Moment.lean) | 对任意整数模列、任意插入成立。首负模由伴随杀真空。余量不小于词长即可，扫过的前缀保持正序。 |
| 接口稿，字的线性延拓 | [realize_range、pairing_op_eq、nullAt_iff_orthogonal](../output/Atlas28/State.lean) | 对任意可能线性相关的字族。第一槽系数 $x$，第二槽系数 $\bar y$。径向根测试包括所有同权字。 |
| 接口稿，式 (7) | [planeEntry_eq](../output/Atlas28/Moment.lean)、[PlaneData.op_form](../output/Atlas28/Plane.lean) | $D=L_{-1}$，$E=L_1$，$T_h=\sum_{s=0}^h D^sE^s/(s!)^2$，用 $\beta(T_hx,\rho y)$ 计算原平面型。 |
| 接口稿，两个全局模保步 | [VacuumData.shift_word_mem](../output/Atlas28/Shift.lean)、[wordSpan_finite、rho_mem_wordSpan](../output/Atlas28/WordFinite.lean) | $L_1$ 遇首个 $L_{-2}$ 时用同一归纳处理 $L_{-1}$。每个滤过步由有界字母表上有界长度的字张成。 |
| 接口稿，式 (7) 后的逐层定号 | [PlaneData.op_surjective、layer_pos、step_nondegenerate](../output/Atlas28/Plane.lean) | 以长度作归纳。前步上 $T_h$ 满射，把平面测试还原为径向测试。每个 $E^j$ 保持径向层，乘符号后各项非负，第零项严格正，遂得新步单射且满射。无需假设前步或当步平面非退化。 |
| 原题两条量词 | [RealVacuum.of_radial、null_iff_of_radial](../output/Atlas28/Bridge.lean) | 要求真实表示公理及所有权上到当前步的径向层符号。显式给出 $\mathrm{NullAt}\iff\pi a=0$。[Actual](verification/Actual.txt) 提供全参数输入。 |
| 实际简单 Virasoro 商 | [Virasoro.span_eq、null_iff、of_graded_unitary](../output/Atlas28/Virasoro.lean)与[独立的 through_two](../output/Atlas28/ThroughTwo.lean) | 直接以 LeanVOA 的 $\mathrm{VirUniv}\,/\,\mathrm{maxIdealVir}$、$\mathrm{Bsimp}$、$\mathrm{virGradedFlag}$ 和实结构实例化。将上游长度受控插入移植到任意目标 VOA，见 [Boundary.span_eq_image](../output/Atlas28/Boundary.lean)。另用 Li 的根定理识别原商。 |
| 参数与转移 | [Link.from_rank](../output/Atlas28/Link.lean) 与 [Transport](../output/Atlas28/Transport.lean) | 对 $t\ge0$ 用同一谱分别证明仿射正性和转移。$Q=5$ 时仿射指标为 1。 |

## 已验的长度二边界

[原题测试](verification/ThroughTwo.txt)的 `through_two` 中 $q=2n+1$，$n\ge2$，取 `boundaryVirasoroRealStructure n`。由 `boundary_gradedUnitaryThroughTwo` 得出每个整数权里前三级 $0,1,2$ 的层符号。平面步骤只消耗这些层符号。配合不带参数限制的 [graded_unitary_stabilized](../output/Atlas28/Exhaustive.lean)，`two_or_stabilized` 覆盖 $p\le2$ 或 $p>\lfloor h/2\rfloor$，`through_weight_five` 覆盖 $h\le5$ 的任意步。`two_on_quotient` 独立保留同权商上的两个测试，其范围是 $p\le2$。

## 双向核对

[准初级判据](verification/Quasi.txt) 对任意固定上界 $p$ 同时处理所有权和 $i\le p$。记 $E=L_1,D=L_{-1}$，设 $x$ 在第 $i$ 径向层中，$E^{r+1}x=0$。正权时取 $r<h$ 即可，因不存在权一的模字。若 $r>0$ 且 $y=E^r x\ne0$，则 $y$ 仍在相应的第 $i$ 层，且 $Ey=0$。由 [GlobalConformalTowers](../output/VOA/Core/GlobalConformalTowers.lean) 得
$$
E^rD^ry=a y,\qquad a=r!\left(2(h-r)\right)_r>0.
$$
置 $z=D^r(y/a)$。由两个伴随方向，$x-z$ 与 $z$ 在含共轭的型中两个方向都正交，且 $E^r(x-z)=0$。$z$ 的对角值为 $y$ 的对角值除以 $a$，余项按深度归纳。零权直接是准初级。反向在 $Ex=0$ 时平面算子固定 $x$，用原商的核等式排除零向量。

[完整等价](verification/Comparison.txt)进一步从径向层符号推出每步的双线性限制非退化。若非零根向量存在，以其共轭在当前步测试，便与层符号冲突。径向型在原商上为 Hermitian 型，故实部定号可恢复正实数见证。负整数权由正能量消去。由此得到任意指定实结构下的 `Virasoro.unitarity_iff`。实际径向符号由 [virasoro_input](verification/Actual.txt) 给出。

## 直接核对真空和单字

[OneMoment](../output/Atlas28/OneMoment.lean) 独立使用原题有理数求值器。它不依赖任何表示或商的存在性。设 $B_{i,m,j}$ 为 $i$ 个 $1$、一个非负模 $m$、$j$ 个 $1$ 及末模 $-(i+m+j)$ 的真空矩。由首模 $1$ 的交换关系与末尾 $1$ 的个数归纳，得到 `block_law` 与 `block_step`，即 $B_{i+1,m,j}=0$ 及 $B_{0,m,j+1}=(m-1)B_{0,m+1,j}$。其中 $m=0$ 另用 $B_{0,1,j}=0$。由 `translation_head` 消去 $-1$，平面和的每个对角项非正，首项严格负。最后以原题的复系数配对和全体同权根测试证明以下范围。

| 入口 | 范围 |
| --- | --- |
| `planeEntry_single_neg` | $q\ge5$，任意单字 $[n]$，权 $n+2$ |
| `nullAt_iff_zero_through_one` | $q\ge5$，任意权，$p\le1$，整个同权径向根与该步交为零 |
| `graded_unitary_through_one` | $q\ge5$，任意权，$p\le1$，原题两条结论 |
| `graded_unitary_low_weight` | $q\ge5$，$h\le3$，任意 $p$，包括前步已穷尽同权空间时的严格测试 |

这里无需奇数假设。完整原题仍按奇数 $q$ 处理。

## 仿射端

使用 $e,f,H$ 与其对偶 $f,e,H/2$，将 $1,1,1/2$ 保留为正权重。$G(v,w)=(-1)^p\beta(\rho v,w)$ 遵从上游的第一槽反线性约定，平面型中反过来对第二槽施加共轭。两者在对角上由 $\beta$ 对称性一致。详见[投影接口](../draft/square/interface.md)。

| 原稿位置 | Lean 入口 | 内容 |
| --- | --- | --- |
| (1)–(2) | [Socle.inversions_le、degree_le、gap_of_label_count](../output/Atlas28/Height.lean) | 逆序对 $(i,j)$ 送至阈值 $x_i$ 及同一对上的单射。逐阈值消去 $c_t^2$，得 $h\le j+(m-1)j(j+1)$，包括 $m=1$。 |
| 实际奇异空间 | [actual_spectrum、gap_on_representative](../output/Atlas28/Spectrum.lean) | 用切片检测、特征标界和排列理想输入得到严格模型。由 [gap_on_class](../output/Atlas28/Symbol.lean) 对最低权、任意复电荷调用 $\mathrm{rank\_le}$，由非零符号抽出标号和自旋，不用仿射幺正性。 |
| (3) | [SugawaraSum](../output/Atlas28/SugawaraSum.lean) | 以两个半区间处理负模与正模，保留零模的 $1/2$，权 $t\le h$ 使用同一个上界 $h$。 |
| 限制根与归纳 | [CurrentData.separated、by_weight](../output/Atlas28/Affine.lean) | 限制根的正流像位于同层低权，平方和为零。从简单商正流公共核为零推出当权限制分离，之后才取投影。 |
| (4)–(5) | [Square.contraction、square_identity、neg_energy_nonneg](../output/Atlas28/Square.lean) | 指标取全矩形，混合交换仅用于先降权的向量。换元和对偶颜色的转置关系消去两个额外和。 |
| (6) 与最低权版本 | [exists_negative_lowest_real](../output/Atlas28/Lowest.lean)、[Lowest.LayerSign.positive](../output/Atlas28/Projected.lean) | 以 $a+b$ 为内积，取负 Rayleigh 特征空间，再取最低电荷。用缩放后的特征向量等式，不除以 Casimir 差，覆盖零差。 |
| 余核与最低权计数 | [CurrentData.kill_horizontal、singular、all_weights](../output/Atlas28/Affine.lean) | 降层全零时只用 $H_0$ 的像落入前步与负流像之和。保层全零时仅对非零最低权符号调用计数。 |

所有带显式假设的普通定理只能在相应前提另获证明后用于原题。上游自述、公理输出、当前机器的实际编译结果和 Comparator 验收分别记录。

## 仿射归纳的字段与来源

[实际 Lean 打印结果](verification/Affine.txt)中的 `CurrentData` 只对原空间给条件，参数依次是边界指标 $m$、步空间 $R$、第一槽反线性的型 $G$、整数流 $M$、中心项 $z$。在 [Connection](../output/Atlas28/Connection.lean) 中，`current_of_compact` 负责流代数、伴随、分次和真空，`of_current` 负责到上游分级幺正性的提升，`of_graded_unitary` 负责从 Virasoro 端返回原测试。见[实际类型](verification/Connection.txt)。以下对应 [SimpleAffine.of_gap](../output/Atlas28/AffineStep.lean) 中已核验的实例化。实际分层结论在 `all_weights` 中由这些字段推出。

| 字段 | 模型来源及使用处 |
| --- | --- |
| `herm`、`orth` | [CurrentVacuum](../output/Atlas28/Compact.lean) 的共轭、对称、对合和 [stable](../output/Atlas28/AffineStep.lean) 的保步性质，配合不变型的异权正交。 |
| `finite`、`mono`、`neg`、`zero_step` | `piece_finiteDimensional'`、`GradedFlag.mono`、VOA 正权条件与 `GradedFlag.bot`。 |
| `vacuum_eq`、`vacuum_pos` | 权零真空线，规范化及 `isPosOn_layer_zero_vacuum`。这是唯一显式的正性输入。 |
| `law`、`central`、`adj` | [SimpleAffine.law](../output/Atlas28/AffineStep.lean)，$z_{ab}(n)=n k_{\rm act}\kappa_{ab}$。`compact_current` 和 `adjoint` 各有一个负号，相消后得到对偶颜色。 |
| `preserve`、`raise` | [SimpleAffine.shift](../output/Atlas28/SimpleAffine.lean) 对于 $n\ge0$ 的步增量为零，对于 $n<0$ 为一。 |
| `joint` | [SimpleAffine.joint](../output/Atlas28/SimpleAffine.lean)。取齐次提升，用 `grading_le_span_creation` 逐项配对，再用 Li 的逐权根定理。 |
| `sugawara` | [SimpleAffine.sugawara](../output/Atlas28/SimpleAffine.lean)。要求任意 $t\le h$ 的截断，覆盖先降权再代入原上界的情形。 |
| `socle` | [奇异空间](../output/Atlas28/Spectrum.lean)。只在非零的新层符号被所有正流杀掉、又是最低电荷向量时，调用无幺正性前提的秩界。 |
| `horizontal_image` | [修正字](../output/Atlas28/Corrected.lean)在普遍模上的长度和权经流作用交织等式下降。[SimpleAffine.horizontal](../output/Atlas28/SimpleAffine.lean) 把整个零模像送入负流像的和，强于模前步后的要求。 |

## 不依赖符号的平面测试

原稿接口式 (7) 另有一条独立验算。[Mobius](../output/Atlas28/Mobius.lean) 的 `translated_top` 从 $[L_1,L_{-1}]=2L_0$ 推出平面各项在 $\ker E^{k+1}/\ker E^k$ 上的系数非负。第零项给一。由 $k=h$ 降至零，得到每步上 `plane_kernel` 和 `plane_surjective`，不使用正负号结论。

[Tests](../output/Atlas28/Tests.lean) 的 `testVector` 直接在第二个代表的系数上取共轭。`plane_iff_radial_tests` 在每步给出全部右测试的等价，第一槽可任意。字长至多 $\lfloor h/2\rfloor$，故 `plane_iff_null` 从这一步起即给出与全体同权径向根的等价。这里仍有规范化真空表示和 $L_{-1}\Omega=0$ 的前提。

[非零真空](../output/Atlas28/Cyclic.lean)经 `Cyclic.to_vacuum` 给出所需数据。取所有产生字所张的循环子空间 $U$，及在真空上为一、在非零 $L_0$ 特征空间上为零的线性泛函 $f$。在 $U\oplus U^*$ 上令模作用为 $(x,g)\mapsto(L_m x,g\circ L_{-m})$，配对取 $g(y)$，真空取 $(\Omega,f)$。取 [Lld](../output/VOA/Examples/VirasoroFock.lean) 和 [exists_lam](../output/VOA/Examples/VirasoroNonvanishing.lean) 的具体作用即可消去真空存在性条件。这一辅助空间只用于解释原题标量矩阵，原题中的 `NullAt` 未变。

[Exhaustive](../output/Atlas28/Exhaustive.lean) 中的 `plane_iff_radial_tests`、`plane_iff_radial_earlier` 都是对任意参数、权和步成立的等价式。后者在零步核对严格测试只有零向量。`plane_iff_null` 在 $p\ge\lfloor h/2\rfloor$ 时成立。当 $p>\lfloor h/2\rfloor$ 时全体同权字已在严格前步，故 `graded_unitary_stabilized` 给出两个原题结论。当 $p=\lfloor h/2\rfloor$ 时不能援用这最后一步。

## 同权商上的型和实结构

[Descent](../output/Atlas28/Descent.lean) 从同权代表空间 `Weight h` 出发，以所有同权径向测试为零为核 `kernel q h`，取模商 `Simple q h`。这里的核不依赖长度。转置不改变真空递归，故两种实字矩阵对称。先由第二槽系数取共轭得到 Hermitian 对称性，再用 `NullAt` 推出两个槽的换代表不变性。任一提升的取值向商下降，`Descends.form_mk` 表明所选提升不影响结果。`rho` 逐系数共轭，保步、固定各实字且为反线性对合。两个下降型在实结构下变成自身的共轭。

`plane_nondegenerate` 证明整个同权商的非退化，`zero_tests` 给出每步上两种测试的等价。`quotient_iff` 将完整代表元命题与该商上相应的两项断言双向对应，滤过步和严格前步均取真实的商像。特别在 $p=0$ 时严格前步只有零向量。[on_quotient](verification/Actual.txt) 将全参数结论运到这个商上。

## 两个商之间的同构

[Model](../output/Atlas28/Realization.lean) 的假设是中心荷一致、真空规范化、各步由指定字张成、整个同权空间的双线性型分离。末项只要求所有同权向量的测试，不要求任一中间滤过步非退化。由齐次实现映射的满射性及核等式，`Model.equiv` 使用 mathlib 的第一同构定理。它把实字类送到对应的产生模字，`equiv_step` 和 `equiv_earlier` 分别给当前步和严格前步的像，`equiv_radial` 和 `equiv_plane` 给两槽完整复配对，`equiv_conj` 给共轭交换。`rho_square` 和 `rho_unique` 证明任何两个上游实结构在这些权空间上一致且平方为一，因而接长度二与接全参数时不需要偷换实结构。

[合成检查](verification/Realization.txt)中的 `Model.from_current` 把 [Connection](../output/Atlas28/Connection.lean) 的两个方向合并。输入仍包含满足条件的实际流数据，以及从该仿射分级幺正性到该 Virasoro 目标的转移定理。该局部引理本身不包含任一端分级幺正性的无条件结论。

## 边界仿射商的最低权

[Bottom](../output/Atlas28/Bottom.lean) 对非零分次流稳定子空间 $Q$ 选出 $Q \cap W_n \ne 0$ 的最小 $n$。权一流的正模将该交中的向量送入更低的交，故全部为零。该引理对应上游 `AffineSl2BoundaryMaximalIdeal.exists_positiveCurrentSingular_of_currentStable` 的选取步骤。应用时所需的分次性由该文件已有的 `singularQuotientCurrentStable_isGraded` 给出，流在商中属于权一的证明保持原文。实际调用在[缩减稿](narrow.py)中。此处得到正流奇异向量的存在性，最高权条件仍需原来的水平升算子论证。

## 实际流与紧实结构

主入口转为 [SimpleAffine](../output/Atlas28/SimpleAffine.lean) 和 [AffineStep](../output/Atlas28/AffineStep.lean)。载体是 `affineSl2VOA_closed` 除以 `maxGradedIdeal`，滤过来自 `correctedAffineRQuotientFlag`。两类字母都计一步。保留 [Direct](../draft/Atlas28/Direct.lean) 用于与上表对读。

* [simple_joint](verification/Separation.txt) 用 Li 的逐权根判据和简单性，直接在目标商上搬移流。[Creation](../output/Atlas28/Creation.lean) 只需齐次字的张成性。
* [CurrentVacuum](verification/Compact.txt) 将型的对称性、共轭相容性和共轭平方归约到负流生成、伴随、真空及共轭在流上的作用。共轭换色和取负各用两次。
* [实际调用](../output/Atlas28/Actual.lean) 只从两系列端取等级、紧实结构对各流的作用以及最低权奇异符号的不等式，再将结论送入转移。[完整调用及传递公理](verification/Final.txt) 已逐项核对。核验范围以[状态](STATE.md)为准。

## 奇数顶层与实结构

[OddTop](../output/Atlas28/OddTop.lean) 中，对 $p>0$，权 $2p+1$ 的有序顶层字只能是 $[1,0,\ldots,0]$。交换两个产生模的修正项严格降长。平移全零字在前步取商后等于这个字的 $p$ 倍，因而被 $E=L_1$ 消去且与前步正交的向量只能为零。进一步 [Top](../output/Atlas28/Top.lean) 证明该层上 $DE=4p$，用 $D=L_{-1}$ 的伴随把奇权符号还原到偶权。平面各项只需同一步的更低权符号。

[RealLayer](../output/Atlas28/RealLayer.lean) 取 $x+\rho x$ 和 $i(x-\rho x)$。二者均属于原步、通过原先的较短字测试、仍为准初级且被 $\rho$ 固定。二者的有符号对角值相加为原向量的四倍，非零 $x$ 时至少一个不为零。[Residual](../output/Atlas28/Residual.lean) 将上游全参数命题和两条 Atlas 原测试分别与真实简单商上的这一实向量检查双向对应，长度至少三且权 $h\ge 2p$，可略过 $h=2p+1$。

## 权六和七

由原版 [VirasoroGram56](../output/VOA/Examples/VirasoroGram56.lean) 的四个普遍模字取商得到 $a,b,c',t$，分拆分别为 $(6),(4,2),(3,3),(2,2,2)$。这里 $c$ 仍指中心荷。[Six](../output/Atlas28/Six.lean) 使用
$$
z=-6(10c+13)a-3(42c+67)b+93c'+(70c+29)t.
$$
前三个字与 $z$ 正交。记 $d=70c+29$，$\ell=3c(2c-1)(5c+22)(7c+68)/4$，则 $\beta(z,t)=\ell$。对非零实层向量 $x$，泛函 $\ell\beta(x,-)-\beta(x,t)\beta(z,-)$ 在四个字上为零，故在 $x$ 上为零。因此 $\ell\beta(x,x)=d\beta(x,t)^2$。同权分离性给出 $\beta(x,t)\ne0$。[SixScalar](../output/Atlas28/SixScalar.lean) 在所有边界值证明 $d<0$ 和 $\ell\ge0$，所以对角值为负。$\ell=0$ 时这样的非零 $x$ 不存在。用 [Top](../output/Atlas28/Top.lean) 的逐权结论得到权七。标量候选曾用本地 SymPy 展开选择，Lean 中逐式证明，未引入计算公理。

## 奇异秩与紧共轭

[Rank](verification/Rank.txt) 对应[接口](../input/atlas/attempt/20261211-filtered-sign/interface.md)中“只用已知范围内的层”和“最低权简化”。令 $r=p+1$，$F_i$ 为修正滤过第 $i$ 步在所有整数权的上确界。先作 $F_r/(F_p\cap F_r)$，再把第 $d$ 权映入其中。分次独立保证齐次向量落入全权前步等价于落入同权前步。故新层代表元给出非零类，正流进入前步等价于在商上被正流消去。由商像的有限维性，奇异秩上界给出同度同电荷的标号，进而得主稿的严格间隙。此处不需要横截性。

[ConjugationSource](verification/ConjugationSource.txt) 复用真空模泛性质、Chevalley 对合与共轭表示。对于真空模上的紧共轭 $C$ 和最大分次理想 $I$，$C^{-1}I$ 是不含真空的理想，故 $C^{-1}I\subseteq I$。由 $C^2=1$ 得 $C(I)\subseteq I$，从而 [Conjugation](verification/Conjugation.txt) 中的半线性商映射存在。它固定真空与共形向量，对三个流作 $(-F,-E,-H)$ 的变换。负流生成性给出加性映射的唯一性。边界等级时，`compact_of_rank` 的唯一表示论输入为上述奇异秩界。

## 全参数连接与排列理想

[Link](verification/Link.txt) 对应[上游对照表](../input/atlas/attempt/20261211-filtered-sign/upstream.md)。取 $m=t+1$，仿射分母为 $2m+1$，目标奇参数为 $2m+3$。沿用上游在 $m=1$ 对两个仿射等级表示的处理。流的交织给出算子相等，紧共轭的唯一性给出两种写法在整个商上的映射相等。由此搬移带符号对角值，权和步不变。两个外部接口 `Rank` 与 `Transfer` 各自按所有 $t$ 量化。

[Arrangement](verification/Arrangement.txt) 在 $n\ge2$ 使用现成的全次数包含定理。若 $n=1$ 且变量数为正，任取一个单点集，沿该集塌缩变量是恒等映射，故消失条件即多项式为零。若无变量，截断幂生成的理想由空集生成，结论仍成立。这给出原上游对称窗口以外的全次数版本，可直接用于 `jetPoincare_of_arrangement`。

## 射流 Poincaré 引理与两次用谱

[已验的射流结论](verification/Poincare.txt)中，$J_n$ 由 $(\sum_{i\ge0}T_i z^i)^n$ 的全部系数生成。固定次数 $k$ 和权 $E$，每个 $T_i$ 的权为 $i+1$。若所有 $i\ge N$ 的偏导属于 $J_n$，则 $F$ 在商环中等于同次数同权且全部下标小于 $N$ 的单项式的线性组合。这里 $n\ge1$，而 $N,k,E$ 可以为零。直接调用 Popov 的极化引理，配合 [Jet.all](verification/Arrangement.txt)，无需拆分次数范围。

[谱构造](../output/Atlas28/Spectrum.lean) 将这一结论与严格模型、特征标和切片检测结合。[仿射入口](../output/Atlas28/Actual.lean) 在 `rank_input` 中只使用奇异秩不等式，`transfer_input` 则把同一份完整谱和实结构已校准的仿射结论交给 `twoSeries_gradedUnitary_of_socleSpectrum`。这个转移仍需要谱中的横截性。

## 商中的统一长度界

在 $q=2n+3$ 处，上游奇异向量递推给出全部射流关系，进而可用满足 $w_i\ge w_{i+n}+2$ 的有序字张成实际商。由 $i+ns<p$ 得 $w_i\ge2s$。[Gordon.energy](verification/Gordon.txt) 对 $s$ 与字递归，证明 $2p(s+1)\le h+ns(s+1)$。取 $s=\lfloor p/n\rfloor$，利用 $(p-ns)(n(s+1)-p)\ge0$ 得 $p(p+n)\le nh$。若任一必要不等式失效，严格前步已经张成整个同权商。[full_test](verification/Gordon.txt) 将此等式用于原题平面测试，对任意第一槽代表元都与同权全径向零测试等价。原题第二条在这个范围没有非零层向量。此处只使用张成上界。

## 标号计数和商维数

[Count](verification/Count.txt) 中 `rank_card` 用定义相等核对本端秩界与上游按同权同电荷取出的标号数。上游 `socleWordCount_eq` 给每个长度上的计数等式，`gordon_sum_eq_rcq` 将总和写成 Rocha–Caridi 交错和。由逐步同构搬到 Atlas 实际同权商的滤过，张成给出每步维数上界。`refined_iff` 将全部逐步等式等价地化为逐权总维数的反向不等式。此处不从计数直接推出正性，也没有把总维数下界作为已知结论。

## 原题中心荷、秩下界与精确维数

[Determinant](verification/Determinant.txt) 在 $q>0$ 时将原题有理中心荷嵌入复数，等于 $t=2/q$ 的 BSA 中心荷。Kac 行列式先用非实参数上的筛选向量和多项式恒等式证明，再代入有重根的参数。真空曲线上消去公因子后，补块的核维数 $k$ 满足 $b+k\le a$。否则穿孔邻域上的恒等式在极限中会把非零因子等同于零。该步骤在 [TwoSeriesCharacterGramRank](../output/VOA/Examples/TwoSeriesCharacterGramRank.lean) 中拆成一般连续函数引理与原行列式的代入。

[ExactCount](verification/ExactCount.txt) 以实际简单模维数下界关闭 [Count](verification/Count.txt) 留出的条件。逐权总维数等于 Rocha–Caridi 系数，逐步维数等于满足 Gordon 间隔条件的弱降序字数。任意次序的原字通过已核验的滤过像等式纳入，商仍由全部同权径向测试定义。维数公式本身不给平面配对的符号。

## 第一仿射因子的同一性

[Factor](verification/Factor.txt) 逐定义比较实际 BRST 复形的第一因子与上文的最大分次理想商。电流态均为 $J^a_{-1}\mathbf{1}$ 的像。对所有陪集等级和所有整数模，纯偶超顶点代数上的流作用与秩论证中的流作用定义相等。因此紧共轭中的负号及两根色的交换也作用于同一空间。实际秩界的证明仍由谱论证承担。

## 双线性型和两个实结构

[Coset](verification/Coset.txt) 给出四条定义相等。第一因子的归一化型、电流及应力张量均计一次的修正滤过、最大分次理想商上的紧共轭与本端的构造逐一相同。目标端的配分基实结构正是原字平面配对所用的实结构。辅助因子取普遍真空模，实等级严格低于 $-2$，使用普通滤过并直接引用已核验的无条件定理。此结论与第一因子的边界等级正性分开。

## 同一份谱的两次使用

[Transport](verification/Transport.txt) 在 $m=t+1$ 时逐一定义核对了实际分次商中的权空间、流作用与最低权奇异子空间。第一处只取谱在 $r=p+1$ 的秩上界，允许全部整数权与复电荷。从非零奇异类得到可用的标号，电荷的量子化随之推出。真空步由独立的归纳起点覆盖。

第二处包含 $r=0$。在权 $d$、电荷 $-2N$，横截性将奇异子空间与 Cartan 理想的像、其他权空间及 $h_0+2N$ 的像之和分开。结合秩上界得到能分离向量的对偶族及不变量计数。Koszul 嵌入将双次数 $(2r,0)$ 上首项上同调的秩控制在 $\operatorname{gr}_r L_k\otimes L_1$ 的对角流不变量的秩之下。这里使用基数值的秩，避免无限维的 `finrank` 取零问题。Gordon 计数与 Virasoro 特征标给出 Hodge 论证所需的维数比较，再用已核过的实结构回到原字配对。

## 奇异谱的无条件构造

[谱构造](verification/Spectrum.txt)取 $m=t+1$。Drinfeld–Sokolov 切片用指标 $m$ 的仿射商和指标 $t$ 的 Virasoro 商，最后的陪集转移则用指标 $m$ 的 Virasoro 商。故 $q=5$ 时切片目标指标为零。`twoSeries_sliceArakawa` 将最大仿射理想中每个向量的各个切片分量送入最大 Virasoro 理想。合成 Virasoro 符号后得到消去该理想的求值泛函，从而证明首项符号能下降到简单商。

固定共形权 $H$，记简单仿射权空间为 $L_H$，模型中第 $r$ 步的齐次像为 $S_{r,H}$，仿射乘积为 $P_m$。[严格性证明](../output/VOA/Examples/TwoSeriesStrictEndpoint.lean)用到
$$
 \dim L_H\le [z^H]P_m\le \sum_{r=0}^H\dim S_{r,H}
 \le \sum_{r=0}^H\dim (\operatorname{gr}_r L)_H\le\dim L_H .
$$
依次用 Li 滤过和弧空间上界、模型特征标下界、逐次逐权满射与滤过维数。等号迫使每一项的满射都是单射，其余步为零，再用分次独立得到整个符号映射的单射性。这个方向只引用仿射特征标上界，见 [squeeze.py](squeeze.py)。

[Membership](verification/Membership.txt) 在 $N<r$ 时写 $r=N+k$。好提升的尾部偏导都落在 $J_m$，故对所有 $k\ge1$ 可以统一取权 $d-r$ 应用射流引理，负权的空间直接为零。将所得包含与受限下标单项式的维数估计合成，得到模型所需的秩上界。$N\ge r$ 的情况由上游零次数和空空间的证明补齐。模型定理由此得到秩界及横截性。严格映射保权、交织流作用且将 Cartan 理想的像送入相应的像，故两项均可回拉到真实简单商。构造过程中不调用仿射分级幺正性。
