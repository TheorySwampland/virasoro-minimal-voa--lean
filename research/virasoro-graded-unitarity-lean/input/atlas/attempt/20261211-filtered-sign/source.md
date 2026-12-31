# 题面与证据

## 版本

2026-12-12 UTC 读取 [chimingchang 的 Atlas 第 28 题](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/28-virasoro-graded-unitarity.md)。当时 main 的 HEAD 为 `a722fedb9ed234a86b93970e30ffcc32a6a0c9f5`（2026-11-16 UTC），该文件最后一次变动为 `2488fbb697a7dd542e85dccd35baa1ad87614cc2`（2026-10-08）。用 GitHub contents API 按提交读回正文并比较，官方与[本地题面](../../problem.md)的 Git blob 都是 `1bd677f5d9e5939ad52b8f821d32808dce9760cf`，7325 字节。该仓 11 月 15 日及 16 日的文献核查未检出第 28 题的条目，限定该仓检索 “graded unitarity” 的 issue 和 PR 无命中。

[Comparator](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0028-virasoro-graded-unitarity) 与旧单元采用 CAMELLYA8000 镜像 `c239c9dc470205da00724fa3d3b5600855714993`。Comparator 的 source/entry.md 只把导航链接绝对化。两次 2026-11-26 的 pass 是对陈述的复核。其 graded_unitary 仍有 sorry。NullAt 对全部同权字测径向型之根，planeEntry 插入 $\sum_j L_{-1}^j L_1^j/(j!)^2$，两条量词分别为步非退化与新层严格符号。

唯一需区分的奇偶性是 [Arabi Ardehali–Beem–Lemos–Rastelli v2](https://arxiv.org/abs/2507.23781v2) 的式 (2.10) 和 Definition 2.2(i)。Atlas 明取 $s=(-1)^{2h+d}=1$，$d=0$，$\rho$ 反线性且固定 $\Omega,T$。字面 $(-1)^{h+d/2}$ 在 $L_{-3}\Omega$ 出错。[JHEP 刊本第 15 个 PDF 页面](https://link.springer.com/content/pdf/10.1007/JHEP06%282026%29075.pdf#page=15)的 Definition 2.2 也保留这一字面指数。此处采用 Atlas 明定的修订，未查到对应作者勘误。正性要求的是新层上 $(-1)^p B_h$，$B_2(T,T)=c_q/2$。

## 本机证据

* [状态与 2026-11-16 评估](https://github.com/ACACIA0047/research-task/tree/04c8d54a0360cb69a1a367f75580c1c4d5343076/problem/virasoro-graded-unitarity-28)登记为 Partial。评估明确只读记录，未复核证明。
* [旧单元](https://github.com/TheorySwampland/virasoro-minimal-voa/tree/47256158d79266eae56cdcea295379985c97d737/research/virasoro-graded-unitarity)报告全部 $q$ 的 $p\le4$，全部层在 $q=5$ 到权 44、$q=7$ 到权 25，以及 $c\le-8192P^2$ 时的 $p\le P$。这些为原稿报告，不能用最后一项交换量词。旧稿的平面型归约可直接检查，详见下文。
* research-task 的 task/research-swarm/atlas/STATUS.state.md 启动时标记本端在研，随后标为候选在审，避免重复已证参数及条件仿射转移。task/research-swarm/lean/review/partial-algebra.md 记载对奇数 $5\le q\le17$、$0\le h\le12$ 的 91 个矩阵另做了精确复算。该项没有验证无界层。

## 形式等价

记 $D=L_{-1}, E=L_1$，径向型 $S$ 取第一槽线性。全局共形 $\mathfrak{sl}_2$ 保持每个长度过滤步。由 $ED^k u=k(2\Delta+k-1)D^{k-1}u$ 对 $Eu=0$、$\Delta>0$ 成立，逐权可在每步分解为这样的塔与真空。具体地 $ED$ 在上一正权的每座塔上是正标量，用 $D(ED)^{-1}E$ 分出导数项，且 $V_1=0$。不同起始权的塔对 $S$ 正交。平面两点函数的全局共形协变性也使这些塔彼此正交。对起始权同为 $\Delta$ 的 $u,v$，

$$
S(D^ku,D^kv)=k!(2\Delta)_k S(u,v),\qquad
B_{\Delta+k}(D^ku,D^kv)=(2\Delta)_{2k}S(u,v).
$$

后式来自对 $(-1)^\Delta S(u,v)(z-w)^{-2\Delta}$ 双侧各求 $k$ 次导数并置 $z-w=i$。比值为正，真空归一化为 1。故每一步的限制根、惯性、相邻步正交层对两种型一致。这里不曾预设步非退化。由此可以在简单商上直接处理径向型，等价于 [Kaufmann 1994](https://arxiv.org/abs/hep-th/9405041) §4.2 的真空长度符号问题。

## 外部查重

2026-12-12 UTC 复查启动后出现的 task/research-swarm/lean/screen/algebra.md 第 28 题及上游说明，和 task/research-swarm/lean/review/partial-algebra.md 的既有结论一致。以下分开记录可用内容和限制。

* [Popov–Rastelli v5](https://arxiv.org/abs/2611.06616v5) 以 $L_{-2+2/q}(\mathfrak{sl}_2)$ 的分级幺正性为假设得到转移。检视 [LeanVOA 的第二层定理](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoLayerPositive.lean) 和[第 19 章](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex)。无条件的仿射论证对 $k<-2$ 用普通流的 PBW 长度，Sugawara 向量计二。所需 $k=-2+2/q>-2$，且边界过滤不同。长度二结论不覆盖无界层。本次未编译这些文件。
* [Kulkarni v1](https://arxiv.org/abs/2611.17403v1) 在过滤假设下给必要条件。[Beem–Garner](https://arxiv.org/abs/2509.10364) 的保性结论需输入分级幺正性。经 [INSPIRE](https://inspirehep.net/api/literature?q=refersto%3Arecid%3A2955873) 查询原论文、Popov–Rastelli 和 Kaufmann 的引用集（各 14、1、5 项），并按题名、分级幺正、Kaufmann 和边界容许级别检索，未找到覆盖全题的定理。
* [OpenAI math](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/RepresentationTheory/VertexAlgebra/MinimalComparator.lean#L676-L686) 的 main 要求普通幺正及强有理，负中心荷下 $S(T,T)<0$。依据代数组筛查记录及当前 HEAD，[Anthropic formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 没有此题，[DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 的[相关有理性声明](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2303.12268/Papers/arxiv_2303_12268/Rationality.lean#L716-L724) 先假设幺正全纯。[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec) 未提供匹配的解答。
* 直接检索 Hexagon 的 [graded unitarity](https://hexagonmath.org/api/v1/works?q=graded%20unitarity) 无命中，[Virasoro](https://hexagonmath.org/api/v1/works?q=Virasoro) 返回六项，主题为模自举、谱隙及其他 VOA 构造。检索和论文摘要均有覆盖限制，上述判断不是首创性证明。
