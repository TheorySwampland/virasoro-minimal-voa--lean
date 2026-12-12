# 正流不变量的权重界

下文为本次推导。$q=2m+1\ge3$ 表示辅助仿射分母，最终 Virasoro 参数为 $q+2$。记

$$
A_m=\mathbb C[W_0,W_1,\ldots]/([t^n]W(t)^m:n\ge0),\qquad W(t)=\sum_{n\ge0}W_nt^n.
$$

在 $A_m[x_i,y_i:i\ge0]$ 中用普通幂级数 $x(t),y(t)$，考虑下列四个级数的系数所生成的子代数 $\mathcal B_m$，

$$
E=x^2,\quad H=-2xy,\quad F=-y^2,\quad T=W+xy'-x'y.
$$

$x_i,y_i$ 各重 $i+1/2$，$W_i$ 重 $i+2$。另按 $x_i,y_i$ 各计 $1/2$，$W_i$ 计 $1$ 定义长度。令 $\mathfrak{sl}_2[t]$ 对 $(x,y)$ 按标准二重态作用并固定 $W$，即 $e_n y=t^nx,\ f_n x=t^ny,\ h_n(x,y)=t^n(x,-y)$，其余升降作用为零。这里的作用均为导子，满足 $J_n T(t)=n t^{n-1}J(t)$。与实际仿射商的同一性见[严格性证明](strict.md)。

**定理。** 设 $\mathcal B_m$ 中重 $h>0$、水平自旋 $j$ 的非零向量被 $t\mathfrak{sl}_2[t]$ 杀死。则 $j\ge1$ 且

$$
h\le j+(m-1)j(j+1)<\frac{q}{2}j(j+1).
\tag{1}
$$

这里自旋 $j$ 表示最高权 $2j$。第一条上界比符号证明所需的严格不等式更强。

## 化至最高向量

取不变量空间中的水平最高向量，并取非零的定长分量。全多项式环中的正流不变量只含 $x_0,y_0,W_i$。事实上若出现最高下标 $N>0$ 的自旋量变量，则 $e_N$ 和 $f_N$ 分别为 $x_0\partial_{y_N}$ 和 $y_0\partial_{x_N}$。即使 $A_m$ 有幂零元，$x_0,y_0$ 仍非零因子。归纳后再用 $e_0$，最高向量必为

$$
x_0^{2j}P(W),\qquad P\ne0\text{ in }A_m,\quad
\deg_W P=r,\quad \deg_{\rm jet}P=d,\quad h=j+2r+d,
$$

其中 $\deg_{\rm jet}W_i=i$，且 $j$ 是非负整数。若 $r=0$，则 $h=j$，结论成立。$m=1$ 时 $A_m=\mathbb C$，也已处理。以下设 $r>0$ 且 $k=m-1\ge1$。

## 分离系数的外代数代入

将 $r$ 个标号分为 $k$ 组 $I_\alpha$，大小为 $r_\alpha$，允许空组。令 $a_i$ 代数独立，$z_i=1/a_i$。在 $\mathbb C(a_1,\ldots,a_r)$ 上用彼此独立的奇生成元 $\sigma_i,\eta_{\alpha,s}$ 构成外代数，$0\le s<r_\alpha$。置

$$
\chi_\alpha(t)=\sum_{s<r_\alpha}\eta_{\alpha,s}t^s,\qquad
\mathcal W(t)=\sum_{\alpha=1}^k
\left(\sum_{i\in I_\alpha}\frac{\sigma_i}{t-a_i}\right)\chi_\alpha(t).
\tag{2}
$$

每项是两个奇元之积，平方为零，各项交换，故 $\mathcal W^m=0$。在 $t=0$ 展开定义对 $A_m$ 的代入。取 $P(\mathcal W)$ 中按固定次序用尽所有奇生成元的系数，记为 $D(z)$。

**分离引理。** 对每个上述非零 $P$，可选分组使 $D(z)\ne0$。此时 $D$ 在同组的 $z_i$ 间交错，每个变量最小指数至少 $1$，且总次数为

$$
d+r-\sum_\alpha\binom{r_\alpha}{2}.
\tag{3}
$$

证明先把 $P$ 写成单项式 $W_{n_1}\cdots W_{n_r}$ 的线性组合，其中

$$
0\le n_1\le\cdots\le n_r,\qquad n_{b+k}\ge n_b+2.
\tag{4}
$$

若不满足，有 $m$ 个下标仅差零或一。利用同总和的 $[t^l]W(t)^m=0$ 解出这一最均衡的单项式。其余项的下标平方和严格增加，定总和下过程终止。合并同类项，因 $P\ne0$，至少有一项系数非零。

按下标降序列表的字典序取所剩非零项中最小者，记其升序列表为 $(n_b)$。将升序列表按位置模 $k$ 分组，同组相邻下标至少差二。若一组为 $N_1<\cdots<N_l$，在该组标号上取 $u_i=N_i-(i-1)$，得到严格递增的非负整数。考察 $D$ 中 $\prod z_i^{u_i+1}$ 的系数。由

$$
[t^n]\mathcal W(t)=-\sum_{\alpha}\sum_{i\in I_\alpha}
\sum_{0\le s\le n,\ s<r_\alpha}\sigma_i\eta_{\alpha,s} z_i^{n-s+1}
$$

可见该系数作为 $P$ 的线性泛函，由下列多项式与每个 $W_{b_1}\cdots W_{b_r}$ 配对（取 $[t_1^{b_1}\cdots t_r^{b_r}]$），差一个非零常数，

$$
\operatorname{Sym}_{t_1,\ldots,t_r}
\prod_\alpha
\det(t_b^{u_i})_{i,b\in I_\alpha}
\det(t_b^s)_{\substack{0\le s<r_\alpha\\ b\in I_\alpha}}.
\tag{5}
$$

确实，按组分配乘积的槽位，再独立分配各 $\sigma_i$ 和各 $\eta_{\alpha,s}$，即得两套置换的符号。两套同时交换槽位时符号相消，所以最后是普通对称化。组内两个严格递增的指数列按同序配对时给出唯一最大的降序指数多重集 $\{N_i\}$，不同序时按降序比较严格变小，可逐个比较最大和并删去。合并各组并排序保持此序。最高多重集的贡献同号，故 (5) 的最高降序指数正是所选单项式，系数非零。由选择的最小性，别的剩余项不贡献，证得分离。交换同组两个 $z_i$ 同时交换对应 $\sigma_i$ 保持 (2)，故 $D$ 交错。次数断言也从展开逐项得到。引理得证。

## 极点消去

固定引理给出的分组。在同一外代数的偶部取多项式

$$
e(t)=\prod_i(t-a_i),\qquad b(a_i)=\sigma_i\chi_\alpha(a_i)\quad(i\in I_\alpha),\qquad \deg b<r
$$

定义 $b$ 为 Lagrange 插值。先在 $\mathbb C[a_1,\ldots,a_r,\Delta(a)^{-1}]$ 上的外代数偶部计算。其系数的分母只用根差，诸 $t-a_i$ 两两互素。各 $b(a_i)^2=0$，故 $b^2/e$ 是多项式。取 $x^2=e,\ y=b/x$ 作为 $t=0$ 的形式级数，必要时在系数域中添加 $\sqrt{e(0)}$。于是

$$
E=e,\qquad H=-2b,\qquad F=-b^2/e,\qquad
T=\mathcal W+b'-b\,e'/e.
$$

$T$ 中各根处的简单极点恰好消去。更直接地，分母 $t-a_i$ 上的分子为 $\sigma_i\chi_\alpha(t)-b(t)$，可被 $t-a_i$ 整除。四个级数的所有系数因此都在只倒置根差的环中，$F$ 的除法也只需首一除式。对每个 $a_i=0$ 的一般点，这些系数无极点。

由 $x_0^{2j}P(W)\in\mathcal B_m$，代入后取上述外代数系数，得到

$$
\left(\prod_i(-a_i)\right)^jD(a_1^{-1},\ldots,a_r^{-1})
$$

对每个 $a_i=0$ 都无极点。故 $D$ 的每个变量次数至多 $j$。同组交错性使非零单项式在该组有不同的正指数，故 $r_\alpha\le j$，总次数至多 $rj-\sum_\alpha\binom{r_\alpha}2$。结合 (3) 得

$$
r\le (m-1)j,\qquad d\le r(j-1),\qquad h\le j+r(j+1).
$$

这也排除了 $j=0$。因 $q/2=m+1/2$，即得 (1)。
