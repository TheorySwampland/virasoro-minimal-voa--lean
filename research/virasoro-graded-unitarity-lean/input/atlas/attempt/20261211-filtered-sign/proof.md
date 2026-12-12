# 修正奇偶性下 $(2,Q)$ Virasoro 极小模型的分级幺正性

**定理。** [Atlas 第 28 题](../../problem.md)的命题成立。对所有奇数 $Q\ge5$，令 $c_Q=13-12/Q-3Q$，在简单商 $V_Q=L(c_Q,0)$ 中以 $G_p$ 记题设长度滤过。对于所有 $h,p\ge0$，平面两点型 $B_h$ 在 $F_{p,h}=G_p\cap V_{Q,h}$ 上非退化，且对每个非零 $a\in F_{p,h}\cap F_{p-1,h}^{\perp_{B_h}}$ 有 $(-1)^pB_h(a,a)>0$。因此题设的 $H_h$ 正定。

以下是数学证明。为分清指标，用 $Q$ 记原题的 $q$，用 $q=Q-2=2m+1$ 记辅助仿射分母，故 $m\ge1$。证明利用 Popov–Rastelli 的条件转移和正流奇异向量计数。补足转移前提的关键是式 (5) 的平方和恒等式。它也有[正流复形的解释](affine.md)。不需要旧稿对小长度或有限权的任何结论。

## 用到的上游结果

固定 [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965) 及[配套书第 29 章](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex)。令

$$
k=-2+\frac{2}{q},\qquad U=L_k(\mathfrak{sl}_2).
$$

以 $\mathcal R_p$ 表示由仿射流 $J$ 及 Sugawara 向量 $T_U$ 的导数的至多 $p$ 个因子的正规积张成的子空间。此处 $J$ 和 $T_U$ 都只计一次。用 $S$ 表示规范化的径向型，紧实结构下取 Hermitian 基使 $(J^a_n)^\sharp=J^a_{-n}$。

1. **转移。** 若 $U$ 在上述型与滤过下每步非退化且第 $p$ 正交层的符号为 $(-1)^p$，则 $L(c_{q+2},0)$ 在规范化径向型与 Virasoro 长度滤过下满足相同的结论。这是 [Popov–Rastelli v5](https://arxiv.org/abs/2611.06616v5) 的条件定理，准确声明见 [TwoSeriesGenIncl.lean 第 301 行起](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L301-L306)。在该声明中代入自然数 $m-1$。其仿射分母为 $2(m-1)+3=q$，目标参数为 $2(m-1)+5=Q$。这个转移没有假定 Virasoro 目标的非退化性。
2. **正流奇异空间。** 在 $\operatorname{gr}_{\mathcal R}^p U$ 上，若重 $b$、水平自旋 $j$ 的正流不变量非零，则存在长 $j$ 的字 $x$，字母取 $0,\ldots,m-1$，满足 $\sum_i(x_i+1)=p$ 及

$$
b=j+\sum_{t=1}^{m-1}(c_t^2+c_t)+\operatorname{inv}(x),\qquad
c_t=\#\{i:x_i\ge t\}.
\tag{1}
$$

这是上游对奇异空间维数的上界在维数非零时的推论。取不变量空间的最低权向量，$H_0$ 特征值为 $-2j$。见[奇异空间与秩界](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L223-L226)、[标号与次数](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L278-L297)及[拉回到实际分次商](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSpectrumModel.lean#L88-L97)。严格模型及模型计数的输入不使用仿射分级幺正性。具体依赖和另一套可独立检查的纸面论证见[来源核对](upstream.md)。

## 仿射前提的证明

一次逆序 $i<l,\ x_i>x_l$ 至少跨过一个阈值 $x_l<t\le x_i$。固定阈值可贡献的对数至多为 $c_t(j-c_t)$。因此 (1) 给出

$$
b\le j+(j+1)\sum_{t=1}^{m-1}c_t\le j+(m-1)j(j+1).
$$

若 $b>0$，则 $j>0$，并且

$$
(k+2)b-j(j+1)<0.
\tag{2}
$$

在此也可直接用[不变量界](height.md)，无需引入 (1)。 这里的正流指 $t\mathfrak{sl}_2[t]$，水平作用指常数项 $\mathfrak{sl}_2$。自旋 $j$ 的最高权为 $2j$，真空模由自旋一的流生成，故只出现整数自旋。

以下给出只用流模的证明。[复形版](affine.md)说明平方和恒等式的来源。取长根平方为 $2$，在紧实形乘 $i$ 中取正交基，记

$$
[J^a_n,J^b_l]=\sum_c f_{abc}J^c_{n+l}+kn\delta_{ab}\delta_{n,-l}.
$$

$f_{abc}$ 全反对称。对水平自旋 $j$，$\sum_a J^a_0J^a_0=2j(j+1)$。在任意权上有

$$
\sum_{n>0,a}J^a_{-n}J^a_n=(k+2)L_0-\frac12\sum_a J^a_0J^a_0 .
\tag{3}
$$

权零真空型为 $1$。设要处理权 $h>0$，所有低权结论已知。非负流保滤过，负流至多升一步，这是把流模移过字的直接结果。若 $v$ 在 $\mathcal R_p U_h$ 的限制根中，$J^a_n v$ 对 $n>0$ 在权 $h-n$ 的第 $p$ 正交层，这是因为对 $w\in\mathcal R_{p-1}U_{h-n}$，有 $S(J^a_n v,w)=S(v,J^a_{-n}w)=0$。(3) 右侧保滤过，与 $v$ 配对为零。左侧为同号平方和，所以每个正流都杀 $v$。正权由负流从低权生成，整个权空间的型在简单商上非退化，故 $v=0$。

于是直到权 $h$ 已有正交分层。在第 $p$ 层令 $G=(-1)^p S$。$G$ 非退化，低权正定。正流只有保层与降一层两部分，因为它作用于第 $p$ 层的结果还与 $\mathcal R_{p-2}$ 正交。负流由伴随关系只有保层与升一层两部分。用 $i=(a,n)$、$u=(b,l)$ 表示正模指标，写

$$
J_n^a=A_i+B_i,\qquad
A_i\text{ 保层},\quad B_i\text{ 降一层},\qquad
E_i=(J^a_{-n})_{\text{升一层}}.
$$

相对于 $G$ 有 $B_i^\dagger=-E_i$。取 (3) 的升一层部分得 $\sum_u E_u A_u=0$。定义

$$
X=\sum_u E_u B_u,\qquad
F_{iu}=A_iB_u-A_uB_i-\sum_c f_{abc}B^c_{n+l}=B_uA_i-B_iA_u.
\tag{4}
$$

最后的等号取自正流对易子的降一层部分，$B^c_{n+l}$ 表示指标 $(c,n+l)$ 的降层分量。同样写 $E^c_s=E_{(c,s)}$，并约定 $s\le0$ 时 $E^c_s=0$。在 $B_u v$ 上取混合对易子的升一层部分，有

$$
[A_i,E_u]=\mathbf1_{l>n}\sum_c f_{abc} E^c_{l-n}.
$$

这里只在先降权 $l$ 后使用此式，所有中间权都不超过 $h$。因此

$$
\begin{aligned}
\sum_u E_u F_{iu}
&= A_i X
-\sum_{\substack{l>n\\b,c}} f_{abc} E^c_{l-n} B^b_l
-\sum_{\substack{l>0\\b,c}} f_{abc} E^b_l B^c_{n+l}\\
&=A_i X.
\end{aligned}
$$

第一行已用 $\sum_u E_u A_u=0$。把第一个求和中的 $l$ 写成 $r+n$ 并交换 $b,c$，由 $f_{acb}=-f_{abc}$ 恰好抵消第二个求和。这给出关键平方和恒等式

$$
\boxed{\displaystyle
\frac12\sum_{i,u}\|F_{iu}v\|_G^2
=\sum_{i,u}G(F_{iu}v,B_u A_i v)
=-\sum_i G(A_i Xv,A_i v).}
\tag{5}
$$

第一步用 (4) 和 $F_{ui}=-F_{iu}$，第二步用 $G$ 的伴随。左侧全在严格较低权上。所有求和逐权有限。

固定权 $h$ 的第 $p$ 层、水平自旋 $j$ 的等型分量 $V$。零流保持层，各等型分量正交非退化。$E_i$ 与 $B_i$ 的基指标均按伴随表示变换，求和收缩后的 $X$ 因而与水平作用交换，保持 $V$。记

$$
a(v,w)=\sum_i G(A_i v,A_i w),\qquad
b(v,w)=\sum_i G(B_i v,B_i w).
$$

两型半正定，和正定，因为正权没有被所有正流杀死的非零向量。由 (3) 和伴随关系，

$$
a-b=\lambda G,\qquad \lambda=(k+2)h-j(j+1),\qquad
G(Xv,w)=-b(v,w).
\tag{6}
$$

令 $g=a+b>0$，取 $g$ 正交归一基使 $G$ 对角。由 $2a=g+\lambda G$ 和 $2b=g-\lambda G$，两型也都对角。这包括 $\lambda=0$。

假设有错号，取共同对角基中的 $v$ 满足 $G(v,v)<0$。则 $Xv=\xi v$，其中 $\xi=-b(v,v)/G(v,v)\ge0$。若 $a(v,v), b(v,v)$ 均非零，(5) 右侧等于 $-\xi a(v,v)<0$，矛盾。余下两个情形也不可能。

* 若 $a(v,v)=0$，所有 $A_i v=0$。于是 $v$ 的非零符号被全部正流杀死，按 (2) 有 $\lambda<0$，与 (6) 矛盾。
* 若 $b(v,v)=0$，所有 $B_i v=0$。于是 $v$ 与所有负流从前一层的乘法像正交。分次代数由流、$T_U$ 及其导数生成，模去这些乘法像后只由纯 $T_U$ 及其导数的乘积张成，水平作用平凡。若 $j>0$，则 $v$ 自己也在乘法像之和内，推出 $G(v,v)=0$，矛盾。故 $j=0$，从而 $\lambda=(k+2)h>0$，又与 (6) 矛盾。

这证明了 $G$ 在当权所有层正定，归纳完成。

## 回到指定的平面型

至此转移的前提已证。上游使用不变双线性型 $\beta$ 定义正交层，用它与实结构复合所得的半双线性型检验正性。按题设，本文以第一槽为线性槽，取 $S(u,v)=\beta(u,\rho v)$。上游的 $\beta(\rho u,v)$ 与之互为转置及复共轭，对角值及伴随相同。两端每个滤过步都稳定于其实结构，所以限制非退化和正交层对这两种写法完全相同。仿射端的规范见[第 29 章的两端数据](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L29.tex#L513-L575)。Virasoro 端的共轭固定真空和共形向量，故固定每个实系数模字，正是题设的 $\rho$。权二准初级共形向量的不变型公式给 $L_n^\sharp=L_{-n}$，配合真空归一化得到径向 Shapovalov 型 $S$。上游[按长度过滤的有序字](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex#L983-L1058)与题设所有字张成相同的步，因为换序的交换子少一个因子。所得结论已在简单商上。

最后用[全局共形塔的计算](source.md#形式等价)。每个 $G_p$ 都在 $D=L_{-1}, E=L_1,L_0$ 下稳定。始于权 $\Delta>0$ 的准初级态 $u,v$ 满足

$$
B_{\Delta+s}(D^su,D^sv)=
\frac{(2\Delta)_{2s}}{s!(2\Delta)_s}\,S(D^su,D^sv).
$$

比值为正，真空比值为一。不同起始权的塔彼此正交，每个滤过步均按这些塔分解。因此 $B_h$ 的每步非退化且层符号与 $S$ 相同。在 $h=1$ 的零空间或某步未新增状态时，严格符号断言为空。有限权空间上的滤过穷尽，故有 $V_{Q,h}=\bigoplus_p W_{p,h}$。对 $a=\sum_p a_p\ne0$，按题意取 $\sigma a_p=(-1)^pa_p$，得到

$$
H_h(a,a)=\sum_p(-1)^p B_h(a_p,a_p)>0 .
$$

这同时证明了构造 $\sigma$ 所需的非退化性和全部权、全部层的正定性。
