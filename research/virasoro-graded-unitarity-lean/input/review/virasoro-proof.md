# Virasoro Graded Unitarity #28 · Proof Review

STATUS.state.md · [Interface Review](virasoro-update.md)

2026-12-12。Lacia 独立复核了 t14m 在 `research-atlas-cache@7a25168b` 的 [proof.md][main] 和 [affine.md][ce]。**式 (4)–(6) 成立，归纳没有调用当权正性，两个零项分支均能排除。** 取 [Interface Review](virasoro-update.md) 的 Transfer 与 Independent input 两节所核对的转移和奇异空间上界为输入，论证在纸面上覆盖 [Atlas #28][problem] 的全部奇数 $Q\ge5$ 及全部权、滤过步。本次没有重证上游结果、审查备选严格嵌入的每个引理或执行 Lean 构建。

建议在稿件中写出两处细节。展开混合对易子后要保留 $n+\ell>h$ 的相消项。余核处可以直接证明零模的像落入负流的升层像之和。另有一个从式 (5) 直接推出定号的证明，可省去同时对角化。

## Induction

沿用 [proof.md][normal] 的约定，$q=Q-2=2m+1$、$k=-2+2/q$，$S$ 对第一槽线性。以 $e,f,H$ 为标准三元组，取

$$
J^1=(e+f)/\sqrt2,\qquad J^2=(e-f)/(i\sqrt2),\qquad J^3=H/\sqrt2 .
$$

由 $e_n^\sharp=f_{-n}$、$H_n^\sharp=H_{-n}$ 得 $(J^a_n)^\sharp=J^a_{-n}$。方括号中 $f_{123}=i\sqrt2$，其余按全反对称性决定。水平 Casimir 为 $C_0=e_0f_0+f_0e_0+H_0^2/2$，在最高权 $2j$ 上为 $2j(j+1)$。Sugawara 的零模正规序给 $2(k+2)L_0=C_0+2\sum_{a,n>0}J^a_{-n}J^a_n$，与式 (3) 一致。

写 $R_{p,d}=\mathcal R_p U_d$，负权和负层均取零。用 $\partial^s/s!$ 归一化的流与共形向量的生成字分别对应 $J^a_{-s-1}$ 和 $L_{-s-2}$。对 $n\ge0$，把 $J_n$ 移过生成字，流与流的交换子给单流或标量，$[J_n,L_{-r}]=nJ_{n-r}$。故非负流保持每步，负流至多升一步。

设 $h>0$，只对 $d<h$ 假定定号。若 $v\in R_{p,h}$ 与整个 $R_{p,h}$ 正交，则 $J^a_n v\in R_{p,h-n}$ 且与 $R_{p-1,h-n}$ 正交。又因零模保步，

$$
0=S(((k+2)h-C_0/2)v,v)
 =\sum_{a,1\le n\le h} S(J^a_n v,J^a_n v).
$$

每项乘 $(-1)^p$ 后非负，故每个正流都杀 $v$。正权空间由负流作用在低权上的像张成，因而 $v$ 与整个 $U_h$ 正交。简单商的规范化不变型非退化，其根为不含真空的理想，且不同权正交，故 $v=0$。同一个张成论证表明 $U_h$ 上的正流公共核为零。这里第一步要求 $v$ 在**限制根**中，仅有 $S(v,v)=0$ 不够。

现在可在 $0\le d\le h$ 内定义 $W_{p,d}=R_{p,d}\cap R_{p-1,d}^{\perp_S}$ 和 $G|_{W_{p,d}}=(-1)^p S$，分层正交。各步限制非退化保证 $R_{p,d}=R_{p-1,d}\oplus W_{p,d}$。真空给归纳起点，空层无须另证。

## Local identity

记 $i=(a,n)$、$u=(b,\ell)$，$1\le n,\ell\le h$。对 $v\in W_{p,d}$，$J^a_n v$ 与 $R_{p-2,d-n}$ 正交，分量只有 $A_i$ 保层、$B_i$ 降一层。相应负流分量只有保层与升一层 $E_i$。负流仅在**源权加模数不超过 $h$** 时使用。对 $z\in W_{p-1,d-n}$，

$$
G(B_i v,z)=(-1)^{p-1}S(v,J^a_{-n}z)=-G(v,E_i z).
$$

所以 $B_i^\dagger=-E_i$，其中 $\dagger$ 相对于 $G$。对每个 $d\le h$ 取式 (3) 的升一层分量，得 $\sum_{b,1\le\ell\le d}E_u A_u=0$。这也适用于 $B_i v$ 所在的权 $h-n$。

[原式 (4)][eq4] 取正流对易子的降一层部分，逐项为

$$
A_i B_u+B_i A_u-A_uB_i-B_uA_i=\sum_c f_{abc}B^c_{n+\ell}.
$$

故 $F_{iu}=B_u A_i-B_i A_u=-F_{ui}$。对 $v\in W_{p,h}$，在 $B_u v$ 上取混合对易子的升一层部分，

$$
(A_iE_u-E_uA_i) B_u v
=\mathbf1_{\ell>n}\sum_c f_{abc}E^c_{\ell-n} B_u v .
$$

当 $\ell=n$ 时零模和中心项都保层。$\ell<n$ 时右边的正流无升层分量。两个乘法次序的权分别为 $h-\ell\to h\to h-n$ 与 $h-\ell\to h-\ell-n\to h-n$，后一条一旦进入负权就为零。无需在截断空间顶端假设完整的混合对易关系。

固定 $i$，令 $X=\sum_uE_u B_u$。展开 $\sum_u E_u F_{iu}v$ 时，$-\sum_u E_u A_u B_i v=0$。换序后除 $A_i Xv$ 外只剩

$$
-\sum_{\ell=n+1}^{h}\sum_{b,c} f_{abc}E^c_{\ell-n} B^b_\ell v
-\sum_{r=1}^{h-n}\sum_{b,c} f_{abc}E^b_r B^c_{n+r} v .
$$

第一和令 $\ell=n+r$，交换 $b,c$ 即得第二和的相反数。结构常数尚未跨过 Hermitian 配对，此处只用反对称性。于是 $\sum_u E_uF_{iu}v=A_iXv$。

**截断检查。** $F_{iu}v$ 自身在 $n+\ell>h$ 时为零，但换序后的单项可以非零。例如取 $h=4$、$v=e_{-3}e_{-1}\mathbf1$，它有水平电荷 4，故与第一步正交而属第二层。取正流 $H_2$，把 $\ell=3$ 的基收缩改写为 $e,f,H$ 及其对偶。$f_3v=(3k-2)e_{-1}\mathbf1$，$e_3v=H_3v=0$，所以

$$
A^{H}_2\sum_b E^b_3 B^b_3v=2(3k-2)e_{-1}^2\mathbf1\ne0 .
$$

非零性可由 $f_1^2 e_{-1}^2\mathbf1=2k(k-1)\mathbf1$ 验证。此项来自 $2+3>4$，混合对易子的校正项正好补偿。保留整个矩形指标范围再消项即可避免误删。

## Sign

交换 $i,u$，反对称性使 $\sum G(F_{iu}v,B_iA_uv)$ 等于 $\sum G(F_{iu}v,B_uA_iv)$ 的负值。再用 $B_u^\dagger=-E_u$，得到 [式 (5)][eq5]

$$
P(v):=\frac12\sum_{i,u}G(F_{iu}v,F_{iu}v)
=\sum_{i,u}G(F_{iu}v,B_u A_i v)
=-\sum_iG(A_iXv,A_iv)\ge0 .
$$

非负性只用 $h-n-\ell<h$ 上的归纳假设。即使 $G$ 在权 $h$ 不定，代数伴随仍存在。

零模与各层投影交换。由 $[J^d_0,J_n^a]=\sum_c f_{dac}J_n^c$，$[J^d_0,X]$ 中的两项是对 $a,c$ 对称的 $E^c_n B^a_n+E^a_n B^c_n$ 收缩反对称的 $f_{dac}$，所以为零。有限维水平 $\mathfrak{sl}_2$ 模完全可约，$C_0$ 自伴、不同自旋的特征值不同。故每个自旋 $j$ 的等型分量 $V\subset W_{p,h}$ 都非退化且被 $X$ 保持。

对 $v,w\in V$，记 $a(v,w)=\sum_iG(A_iv,A_iw)$、$b(v,w)=\sum_iG(B_iv,B_iw)$。由式 (3) 和层间的符号变化得到 [式 (6)][eq6]

$$
a-b=\lambda G,\qquad G(Xv,w)=-b(v,w),\qquad
\lambda=(k+2)h-j(j+1).
$$

两型半正定。各个像都落在低权，故 $a(v,v)=0$ 等价于全部 $A_i v=0$，$b(v,v)=0$ 等价于全部 $B_i v=0$。正流公共核为零，故 $a+b$ 正定。

### Kernel

* **保层分量全零。** 若 $v\ne0$ 且 $a(v,v)=0$，则 $v$ 在 $R_{p,h}/R_{p-1,h}$ 的像非零。该符号被正流杀死。由零模与正流的对易关系，正流不变子空间对水平作用稳定。在 $v$ 的符号生成的等型子模中取非零最低权向量，其电荷为 $-2j$，无需假设 $v$ 自身已是最低权。由 [式 (1)][count]，每对逆序至少跨一个阈值，故 $\operatorname{inv}(x)\le\sum_t c_t(j-c_t)$。于是 $h\le j+(m-1)j(j+1)$。因 $h>0$，必有 $j>0$，从而 $q\lambda=2h-qj(j+1)\le-j(3j+1)<0$。这包含 $m=1$ 时的空阈值和。
* **降层分量全零。** 定义 $M=\sum_{a,1\le n\le h} E^a_n W_{p-1,h-n}\subset W_{p,h}$。若 $b(v,v)=0$，伴随关系给出 $v\perp_G M$。从 $R_{p,h}$ 沿 $R_{p-1,h}$ 投影到 $W_{p,h}$，$J^a_{-n}R_{p-1,h-n}$ 的像恰为 $E^a_n W_{p-1,h-n}$，因为 $J^a_{-n}R_{p-2,h-n}\subset R_{p-1,h}$。

为证明余核上的水平作用平凡，可直接在生成字上计算。含流的长度 $p$ 字中，把最左的流移过它前面的 Sugawara 模。每次换序的交换子 $[L_{-r},J^a_{-n}]=nJ^a_{-r-n}$ 少一个因子，在分次商中为零。故此字的投影属于 $M$。不含流的字由 $L_{-r}$ 构成，零模与这些模交换且杀真空。于是 $J^d_0 W_{p,h}\subset M$。这一结论只需张成，不需纯 Sugawara 字线性无关，亦不需 $M$ 非退化。

现在对每个 $w\in W_{p,h}$ 都有 $G(J^d_0 v,w)=G(v,J^d_0 w)=0$。由 $W_{p,h}$ 非退化，$J^d_0v=0$。所以 $v\ne0$ 且 $b(v,v)=0$ 必有 $j=0$，从而 $\lambda=2h/q>0$。

### Definiteness

[原稿的共同对角化][diag] 有效。取 $g=a+b$ 为正定内积，用 $g$ 正交归一基对角化 Hermitian 型 $G$，再用 $2a=g+\lambda G$、$2b=g-\lambda G$。$G$ 非退化，因此对角项均非零。若有负项，对应向量 $v$ 满足 $Xv=-b(v,v)v/G(v,v)$。当 $a(v,v)b(v,v)>0$ 时式 (5) 右端严格为负。若 $a(v,v)=0$，式 (6) 要求 $\lambda>0$，与上段的 $\lambda<0$ 冲突。若 $b(v,v)=0$，式 (6) 要求 $\lambda<0$，同样矛盾。$\lambda=0$ 时 $a=b=g/2$，自动属于两项皆正的情形。

也可**省去共同对角化**。在 $V$ 上令 $Y=\lambda I-X$，式 (6) 给 $G(Yv,w)=a(v,w)$。由式 (5)、(6) 直接得到

$$
\begin{aligned}
G(Xv,Xv)&=P(v)-\lambda b(v,v),\\
G(Yv,Yv)&=P(v)+\lambda a(v,v).
\end{aligned}
$$

确实，$P(v)=-a(Xv,v)=-\lambda G(Xv,v)-b(Xv,v)=\lambda b(v,v)+G(Xv,Xv)$，而 $G(Yv,Yv)=a(Yv,v)=\lambda a(v,v)-a(Xv,v)$。

1. $\lambda<0$ 时，降层全零已排除，故 $b$ 正定。第一式使 $X$ 单射，在有限维 $V$ 上即满射，故 $G$ 正定。
2. $\lambda>0$ 时，保层全零已排除，故 $a$ 正定。第二式同理给出 $Y$ 满射和 $G$ 正定。
3. $\lambda=0$ 时，$a=b=g/2$ 正定。由 $G(Yv,w)=a(v,w)$ 得 $Y$ 单射，故满射。第二式先给 $G$ 半正定，再由 $G$ 非退化得正定。

这段定号论证只用实标量的符号、有限维单射与满射等价及 Hermitian 型的基本性质，便于将式 (5) 以后的部分独立写成代数引理。

### Lowest weight

若希望连等型分解定理也省去，可以把上述 $X,Y$ 论证限到 [interface.md][interface] 的最低权空间。记 $W=W_{p,h}$，在整层取正定型 $g=a+b$。三个 $J^d_0$ 对 $g$ 仍自伴。直接将零模移过 $g(v,w)=\sum_{a,n}G(J_n^av,J_n^aw)$，附加项由 $\overline{f_{dac}}=f_{dca}$ 抵消。因此 $e_0,f_0$ 对 $g$ 和 $G$ 都互为伴随。$H_0$ 由生成字给出偶整数权分解。

取 $K_j=\ker f_0\cap\ker(H_0+2j)$。其上 $C_0=2j(j+1)$，且 $X$ 保持 $K_j$。于是式 (6) 与 $X,Y$ 两条平方公式都适用。若 $a(v,v)=0$，符号自动是上游计数要求的最低权向量。此时只需先得到 $G|_{K_j}$ 半正定，因而 $\lambda=0$ 分支无需预设 $G|_{K_j}$ 非退化。

为把半正定性传回整层，令 $L$ 为所有 $e_0^r K_j$ 的和，$j,r\ge0$。由

$$
f_0e_0^r v=r(2j-r+1)e_0^{r-1}v,\qquad v\in K_j,\quad r\ge1,
$$

$L$ 与 $L^{\perp_g}$ 都水平稳定。若后者非零，取其中电荷最小的非零向量 $z$，则 $f_0z=0$，且 $g(H_0z,z)=-g(e_0z,e_0z)\le0$。故 $z$ 属于某个 $K_j\subset L$，矛盾。由此 $W=L$。不同 $r$ 的塔向量可用伴随将较多的升算子移到另一侧而得零，同一 $r$ 而不同 $j$ 时按电荷正交。对 $0\le r\le2j$，

$$
G(e_0^r v,e_0^r v)=r!\,\frac{(2j)!}{(2j-r)!}\,G(v,v).
$$

第 $2j+1$ 次升算子作用后，按 $g$ 的同一递推得零向量。于是 $G$ 在整层半正定，整层非退化再给出严格正定。此版本同时省去 $G$ 的对角化与完整的水平表示分类。

## Cross-check

[affine.md][ce] 中的复形计算与直接证明一致。外乘和收缩使 $\{P_{\rm CE},D^\sharp\}$ 的两项合成 $\sum f_{abc}\varepsilon_{a,s}\iota_{c,s+r}J^b_{-r}$，恰消去 $\{D,D^\sharp\}$ 的 $t>s$ 项。取伴随时 $f_{abc}$ 为纯虚数，同时交换基指标，消去 $s>t$ 项。等指标项只有零模或标量。截断到总权 $h$ 时，收缩 $\iota_{b,t}$ 非零意味着原外变量的总权至少为 $t$，对应负流至多把内因子的权升到 $h$。因而升降分量的计算仍只使用已建立的分层。直接证明已足够，不必把整套复形作为新增输入。

[平面型换算][plane] 也可逐塔核对。若 $L_1u=L_1v=0$ 且两者起始权为 $\Delta>0$，径向型在 $L_{-1}^s$ 后乘 $s!(2\Delta)_s$。平面型对 $(-1)^\Delta S(u,v)(z-w)^{-2\Delta}$ 两端各求 $s$ 次导数，再令 $z-w=i$，因 $(-1)^{\Delta+s}i^{-2\Delta-2s}=1$，乘数为 $(2\Delta)_{2s}$。不同起始权的塔正交。各步在 $L_{\pm1}$ 下稳定，在前一正权上 $L_1L_{-1}$ 逐塔为非零标量，故分解在各步内部成立。真空单列，权一为空。每座塔上两型相差正标量，故限制根、相邻层正交条件及符号都相同。

综上，仿射归纳所需的外部数学输入是实际分次商上的正流奇异空间界。随后用上游条件转移，得到原题两项结论。**纸面审查通过的范围止于上述推导**，上游输入的 Lean 版接合及全题核验仍须分别验证。

[interface]: https://github.com/TheorySwampland/research-atlas-cache/blob/3b2c24f57bdceb0c8ec527e645aa81baaaf49221/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/interface.md#L33-L69
[main]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md
[ce]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/affine.md
[problem]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/problem.md
[normal]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L45-L68
[eq4]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L68-L94
[eq5]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L94-L104
[eq6]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L106-L119
[count]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L17-L43
[diag]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/proof.md#L121-L128
[plane]: https://github.com/TheorySwampland/research-atlas-cache/blob/7a25168bd5e0406bcb05bb2a352a81c4e2523416/problem/0028-virasoro-graded-unitarity/attempt/20261211-filtered-sign/source.md#形式等价
