# 边界仿射滤过的严格嵌入

设 $m\ge1$，$q=2m+1$，$k=-2+2/q$，$U=L_k(\mathfrak{sl}_2)$。取 $[H,E]=2E$，$[H,F]=-2F$，$[E,F]=H$，记仿射 Sugawara 向量为 $T$。滤过 $\mathcal R_pU$ 由 $E,H,F,T$ 及其任意阶导数的至多 $p$ 个因子的正规积张成，每个因子都计一。四个生成元的奇异 OPE 系数均为标量或单个生成元的导数的线性组合，故负模至多加一个因子，非负顶点模不增加因子数。后一个断言可将模逐次移过各因子，使用模交换公式和真空条件得到。特别地，$\operatorname{gr}_{\mathcal R}U$ 是由四个符号生成的交换微分代数，流的非负模在其上作用为导子。

## 命题

以下用普通系数 $a(t)=\sum_{i\ge0}a_it^i$ 记微分变量，$a_i=\partial^i a_0/i!$，撇号表示对 $t$ 求导。对顶点代数生成元则写 $J(t)=\sum_{i\ge0}(\partial^i\bar J/i!)t^i$，保留 $J_n$ 表示流的模。令

$$
\mathcal W_m=\mathbb C[W_i:i\ge0]/\big([t^i]W(t)^m:i\ge0\big),\qquad
\mathcal B=\mathbb C[x_i,y_i:i\ge0]\otimes\mathcal W_m .
$$

给 $x_i,y_i$ 权 $i+1/2$、滤过度 $1/2$，给 $W_i$ 权 $i+2$、滤过度 $1$。则有保权、保滤过度的微分代数单射

$$
\begin{aligned}
\operatorname{gr}_{\mathcal R}U&\longrightarrow\mathcal B,\\
E(t)&\longmapsto x(t)^2,\qquad H(t)\longmapsto-2x(t)y(t),\qquad
F(t)\longmapsto-y(t)^2,\\
T(t)&\longmapsto W(t)+\omega(t),\qquad \omega=xy'-x'y .
\end{aligned}
\tag{1}
$$

在右边令 $E_n$ 送 $y\mapsto t^n x$、$F_n$ 送 $x\mapsto t^n y$，各自对另一个分量为零，令 $H_n$ 送 $(x,y)\mapsto t^n(x,-y)$。三者均杀掉 $W$。当 $n\ge0$ 时 (1) 与这些导子的作用相容。

证明分两步。先用简单商的自由场实现得到 (1) 的满射到像。再给像构造足够多的线性泛函，维数下界恰好达到 $U$ 的真空角色。第二步才给出严格性。

## 简单商到符号代数

记 $V_q=L(13-12/q-3q,0)$，用 $G$ 表示其中的 Virasoro 长度滤过。由 [van Ekeren–Heluani，§15.10–15.13](https://arxiv.org/pdf/1804.00017v4#page=43)，$\operatorname{gr}_G V_q=\mathcal W_m$，$W_0$ 为 Virasoro 向量的符号。该文用的射流坐标对应 $x_i=i!W_i$。这里把 Li 滤过按权重编号。具体地，权 $h$ 上的 Li 第 $a$ 步等于 $G_{\lfloor(h-a)/2\rfloor}$。长度 $r$ 的生成元单项式导数总数为 $h-2r$，故从右到左成立。反过来，在 Li 的张成字中展开每个权 $b$ 的态为至多 $\lfloor b/2\rfloor$ 个因子的字。正规积和求导的模作用不会额外引进生成元，Li 指标至少 $a$ 表示这些态的权之和至多 $h-a$。这也说明乘法与导数的编号相容。$m=1$ 时 $V_3=\mathbb C$，$\mathcal W_1=\mathbb C$。

用 $\alpha,\beta$ 表示 [Adamović，§3.5、§4、定理 5.5](https://arxiv.org/pdf/1711.11342#page=16) 中的 $c,d$。它们均各向同性，$(\alpha,\beta)=2$。令

$$
\mu=\tfrac12\beta+\tfrac k4\alpha,\qquad
\nu=\tfrac12\beta-\tfrac k4\alpha .
$$

在该文取 $p=q,\ p'=2$。命题 3.1 式 (12)–(14) 给出普遍顶点代数同态，推论 5.3 给出奇异向量的像，此参数另见例 5.4。降到简单商即得到定理 5.5 的保真空同态 $\Phi:U\to V_q\otimes\Pi(0)$。由上述生成元公式和式 (20)，若 $T_V$ 为 $V_q$ 中的 Virasoro 向量，则

$$
\begin{aligned}
\Phi(E)&=e^\alpha,& \Phi(H)&=2\mu_{-1}\mathbf1,\\
\Phi(F)&=\big((k+2)T_V-\nu_{-1}^2-(k+1)\nu_{-2}\big)e^{-\alpha},\\
\Phi(T)&=T_V+\tfrac12\alpha_{-1}\beta_{-1}\mathbf1
              -\tfrac12\beta_{-2}\mathbf1+\tfrac k4\alpha_{-2}\mathbf1 .
\end{aligned}
$$

这里省略张量中的真空。$\Phi$ 的定义域已经除掉了仿射奇异向量，故下述保滤过映射可以直接在简单商上取符号。

在 $\Pi(0)$ 的 Heisenberg 基上，令 $e^{r\alpha}$ 的次数为 $r\in\mathbb Z$，$\alpha_{-i}$ 次数零，$\beta_{-i}$ 次数一，$i\ge1$。取总次数至多 $d$ 的张成空间作为第 $d$ 步。平移保持次数。为验证乘法，设 $P$ 为负模多项式。指数场作用为

$$
Y(e^{r\alpha},z)P(\alpha_{-i},\beta_{-i})e^{s\alpha}
=e^{(r+s)\alpha}
\exp\!\left(\sum_{i\ge1}r\alpha_{-i}z^i/i\right)
P(\alpha_{-i},\beta_{-i}-2rz^{-i}).
$$

每次选取替换项都少一个 $\beta$，未替换项只含 $z$ 的非负幂。$\alpha(z)$ 的湮灭部分只会去掉一个 $\beta$。$\beta(z)$ 的湮灭部分可去掉 $\alpha$ 或以零模作用于指数态，此时都比加一个 $\beta$ 少一次。两个场的创生部分给出常规乘法和它的 Taylor 展开。取场的导数保持这些估计，因为正则项的导数仍正则。一般基向量的场是这些 Heisenberg 场的导数与指数场的正规积，创生部分在左，湮灭部分在右，故无收缩项给出次数相加的正则项，其他项至少低一次。因此分次代数为

$$
\mathbb C[u,u^{-1},\partial^j a,\partial^j b:j\ge0],\qquad
u=\overline{e^\alpha},\quad a=\overline{\alpha_{-1}\mathbf1},\quad
b=\overline{\beta_{-1}\mathbf1},\qquad \partial u=au.
$$

这里的自由性直接来自负模基。滤过虽有负指标，在固定指数扇区有下界。与 $G$ 取总滤过后，分次代数就是上式与 $\mathcal W_m$ 的张量积，可逐个负模基向量分解验证。

四个 $\Phi$ 像次数至多一，故 $\Phi$ 保滤过。其一次符号依次为

$$
u,\qquad b,\qquad -b^2/(4u),\qquad W_0+ab/2-\partial b/2.
$$

把该目标分次代数代入 $\mathcal B[x_0^{-1}]$，令 $u=x_0^2,\ b=-2x_0y_0,\ a=2x_1/x_0$，并与导数交换。这是单射。给原环添上可逆元 $X$ 满足 $X^2=u$，即可取 $\partial X=aX/2$，由 $x_0=X,\ y_0=-b/(2X)$ 及其导数给出逆变换。代入四个符号即得 (1)，尤其是 $ab/2-\partial b/2=x_0y_1-x_1y_0$。所有像都在未局部化的 $\mathcal B$ 中，且 $x_0$ 对 $\mathcal B$ 为非零因子。记这些像生成的微分子代数为 $\mathcal A$。现已得到 $\operatorname{gr}_{\mathcal R}U\twoheadrightarrow\mathcal A$。

作用相容性可直接在生成元上核对。对任意流 $J$，$J_n$ 对其他流符号给出 $t^n$ 乘伴随作用，中心项因降次消失。由 $[J_n,L_{-i-2}]=nJ_{n-i-2}$，其对 $T(t)$ 的作用为 $nt^{n-1}J(t)$，$n=0$ 时为零。右侧对 $\omega(t)$ 求导子给出完全相同的结果。

## 待达的维数

以下只在有限维的齐次分量取对偶。用 $z$ 记权，$(z)_d=\prod_{i=1}^d(1-z^i)$。[Arakawa–Dai，式 (5.8)、(5.16)、(5.33) 及引理 6.1](https://arxiv.org/html/2609.33348v1#S5) 给出未平移的真空角色

$$
\operatorname{tr}_U z^{L_0}=
\sum_{\substack{r_1,\ldots,r_m\ge0\\a,b,c\ge0}}
\frac{z^{\sum_{i,j=1}^m\min(i,j)r_i r_j+\sum_i i r_i+(r_m+1)(a+b+c)+ab}}
{\prod_i(z)_{r_i}\,(z)_a(z)_b(z)_c}.
\tag{2}
$$

这里只使用未细分滤过度的角色恒等式。下文在 $\mathcal A$ 上另建滤过并逐项给出这个级数的下界。

令 $\mathcal J$ 是 $J=(x^2,xy,y^2)$ 的系数生成的子代数。若 $u$ 计 $J$ 的个数，$z$ 仅计下标之和，其 Hilbert 级数为

$$
\prod_{i\ge0}\frac{1-u^2z^i}{(1-uz^i)^3}
=\sum_{a,b,c\ge0}\frac{u^{a+b+c}z^{ab}}{(z)_a(z)_b(z)_c}.
\tag{3}
$$

为证左式，考察三列独立变量 $A,B,C$ 截断到下标 $N$，施加 $[t^i]\big(AC-B^2\big)=0$，$0\le i\le N$。常数三元组非零的开集由 $A_0\ne0$ 或 $C_0\ne0$ 两张相交的光滑不可约坐标片覆盖，维 $2(N+1)$。在第一片可逐次开方 $A=x^2$ 并令 $y=B/x$，第二片同理。常数三元组为零的闭集在 $N\ge2$ 时为低两阶的同一截断空间乘 $\mathbb A^3$，归纳得维 $2N+1$，$N=0,1$ 时分别为 $0,3$ 维。因此各不可约分支都遇到上述开集，因为 $N+1$ 个方程给出每个分支维数至少 $2(N+1)$。方程组是完全交，无嵌入分支，且一般点光滑，故坐标环为整环。参数化稠密说明这给出了全部关系。由完全交的双次数得左式，逐次增大截断即可。

右式先求和 $b,c$，用 $(u;z)_a=\prod_{i=0}^{a-1}(1-uz^i)$ 得

$$
\frac{1}{(u;z)_\infty^2}\sum_{a\ge0}\frac{(u;z)_a}{(z)_a}u^a
=\frac{(u^2;z)_\infty}{(u;z)_\infty^3}
$$

其中等号为 $q$-二项式定理，见上述 Arakawa–Dai 式 (5.14)。

## 一阶导数的配对

记 $v=(x,y)$。对 $2p$ 个 $v$ 因子的系数多项式，线性泛函可写成 $2p$ 个位置变量 $s_i$ 的多项式，带有每个位置的分量指标 $\gamma_i\in\{1,2\}$。具体地，将泛函作用在 $\prod_i v_{\gamma_i}(s_i)$ 上，得到同时置换位置和指标不变的多项式。反过来每个这样的多项式逐系数定义泛函，因为唯一的对称要求来自各因子交换。对两种独立的向量列，要求在两组内分别对称。

固定 $p=r+L$。要配对 $r$ 个 $\omega$ 和 $L$ 个 $J$，每个因子占两槽。定义

$$
P(Z)=\left[Z^p\prod_{i=1}^{2p}(1-s_i/Z)^{1/2}\right]_{\ge0},
$$

方括号取无穷远展开的多项式部分。选 $r$ 个标记槽 $I$，取任意在标记和未标记两组分别对称的带指标多项式 $f$。对

$$
f\,\prod_{i\in I}P(s_i)
\tag{4}
$$

作所有槽的同时对称化，得到一个泛函。它在含少于 $r$ 个 $\omega$、其余为 $J$ 的 $p$ 对上为零。在恰有 $r$ 个 $\omega$ 时，设其位置为 $\tau_1,\dots,\tau_r$，$L$ 个 $J$ 的位置为 $u_1,\dots,u_L$。所得评价的线性张成恰为

$$
\prod_{i<j}(\tau_i-\tau_j)^2
\prod_{i=1}^r\prod_{a=1}^L(\tau_i-u_a)
\ \cdot\ \mathbb C[\tau_1,\dots,\tau_r]^{\mathfrak S_r}\otimes\mathcal J_L^* .
\tag{5}
$$

这里 $\mathcal J_L^*$ 是长度 $L$ 的分次对偶，用 $L$ 个 $J$ 的位置和分量指标表示。式 (4) 中插入的因子总次数 $rp$，随后求导 $r$ 次，净增 $r(p-1)$ 次，恰为 (5) 中两个乘积的总次数。

事实上，将每对位置取为同一个 $\xi_j$ 后，$P(Z)=\prod_{j=1}^p(Z-\xi_j)$，所以每个标记都给零。写 $\varepsilon_{12}=1=-\varepsilon_{21}$，对角元为零。$\omega$ 的评价是对相应槽 $a,b$ 作 $\frac12\sum_{\gamma_a,\gamma_b}\varepsilon_{\gamma_a\gamma_b}(\partial_{s_b}-\partial_{s_a})$ 再取等位。法向导数在等位处杀掉 $P(Z)$ 的每个系数，因为系数关于 $s_a,s_b$ 对称。因此恰好 $r$ 个导数时，非零贡献要求每个 $\omega$ 对上恰一个标记，每个导数都落在本对标记的自变量上。所得因子为 $\prod_{\ell\ne j}(\xi_j-\xi_\ell)$，符号取决于标记在本对的哪一侧。互换两侧也使 $\varepsilon$ 变号，所以同时对称化后各项相加。合并 $r$ 对便得 (5) 的两个乘积，差一个非零常数。

剩下的是将 $f$ 在每个 $\omega$ 对上按一标记一未标记作交错收缩，并在 $J$ 对上按两未标记作普通评价。此映射满到 (5) 中的最后两个因子。其对偶把独立标量列 $D$ 的系数及 $\mathcal J$ 送入两列独立向量 $v,w$ 的系数环，规定 $D=v_1w_2-v_2w_1$，$J$ 仍由 $v$ 给出，$w$ 对应标记槽。此代数映射是单射，因在 $x_0\ne0$ 处可取 $w_1=0,\ w_2=D/x$，任意指定 $D$，而 $\mathcal J$ 已嵌入 $v$ 的系数环。取 $D$ 次数 $r$、$J$ 次数 $L$ 及各固定下标和即可。这证明了 (5) 的等号。

## 加入 $W$ 并分块

在 $\mathcal A$ 的固定滤过度中，按使用 $T=W+\omega$ 的个数至多 $R$ 取递增滤过。考察第 $R$ 个商，设另有 $L$ 个 $J$。泛函若杀掉少于 $R$ 个 $T$ 的所有字，即可在这个商上评价。对 $R$ 个 $T$ 的位置再按分拆 $\lambda\vdash R$ 做等位评价，即把同一块内的位置都置为 $v_a$，其中 $a$ 为块号。下文的 $v_a$ 是标量位置。按字典序从大到小依次评价，若某些泛函在更大的分拆上为零，则它们在当前分拆上的像维数可作为新贡献。各次贡献可相加，因为这些评价的核逐次取交。

取 $\lambda=(m^{r_m},\ldots,1^{r_1})$，记 $r=r_m$。令 $\mu$ 由每个大小 $m$ 的块减一而得，零块丢弃。对 $W$ 取次数 $R-r$ 的泛函，其位置多项式在 $m$ 个变量重合时为零。这正是对 $[t^i]W^m$ 的所有倍数为零的条件。我们需要它在所有字典序大于 $\mu$ 的分拆上为零，而在 $\mu$ 上给出

$$
\prod_{a<b}(v_a-v_b)^{2\min(\mu_a,\mu_b)}
\tag{6}
$$

乘任意按相同块长分别对称的多项式。

这样的评价可由以下泛函线性张成。按共轭分拆的列长 $c_i=\mu'_i$ 分成 $m-1$ 组变量 $S_i$，将 $\prod_{i=1}^{m-1}\Delta(S_i)^2 f_i(S_i)$ 全对称化，其中 $\Delta$ 为 Vandermonde 乘积，$f_i$ 为任意对称多项式。$m$ 个位置重合必有两个同组，故定义良好。若在分拆 $\nu$ 上有非零项，每组内不能重复同一块。于是任意前 $l$ 块的总大小至多 $\sum_i\min(l,c_i)=\sum_{a\le l}\mu_a$，排除 $\nu>\mu$。在 $\mu$ 上各部分和均饱和，块 $a$ 恰好占用前 $\mu_a$ 组，故得到非零常数乘 (6) 和 $\prod_i f_i(v_a:\mu_a\ge i)$。相邻组的幂和相减得到每种等长块的幂和，因此张成所需全部多项式。若 $m=1$，只用空分拆和常数泛函。

把该 $W$ 泛函与 (4) 的泛函取张量积，其中 $p=r+L$。只取 $W$ 次数 $R-r$，对其余次数延零。在少于 $R$ 个 $T$ 的字上，若 $W$ 次数合适则 $\omega$ 数少于 $r$，故结果为零。在恰有 $R$ 个 $T$ 时，展开中只取 $r$ 个 $\omega$。由 (5)，它们必须分处不同块。每个大小 $m$ 的块至少用一个 $\omega$，否则 $W$ 泛函为零。更大块、更多大小 $m$ 的块都不可能有贡献。若大小 $m$ 的块恰好有 $r$ 个，则各用一个 $\omega$，剩余 $W$ 块由这些块各减一得到。因此大于 $\lambda$ 的分拆全部给零。

在 $\lambda$ 上，每个大小 $m$ 的块内选择 $\omega$ 的方式给出相同结果，重数为 $m^r$。由 (5) 和 (6)，两个大小 $m$ 的块间恰好多出二次差因子，合起来得到

$$
\prod_{a<b}(v_a-v_b)^{2\min(\lambda_a,\lambda_b)}
\prod_{a:\lambda_a=m}\prod_{j=1}^L(v_a-u_j)
\tag{7}
$$

乘 $\mathcal J_L^*$ 和任意按 $\lambda$ 的等长块分组对称的多项式。的确，(6) 把原长 $m$ 与原长 $m-1$ 的块合在了一组，(5) 又给出原长 $m$ 这一组单独的对称函数，取幂和之差便可分开。$m=1$ 时由 (5) 直接得到 (7)。乘 (7) 在带分量指标的多项式空间中是单射，所以不会损失维数。

## 维数比较

每个 $T$ 的基础权为二，每个 $J$ 的基础权为一，位置多项式的次数给出额外的下标和。式 (7) 的次数为

$$
\sum_{i,j=1}^m\min(i,j)r_i r_j-R+r_m L,\qquad R=\sum_i i r_i .
$$

加上 $2R+L$，再乘等长块对称多项式的级数 $\prod_i(z)_{r_i}^{-1}$ 及 (3) 中 $u^L$ 的系数，即得到 (2) 中 $a+b+c=L$ 的相应各项。对各 $R,L$ 和分拆求和是下界，因为固定总滤过度 $R+L$ 时先取 $T$ 数滤过的商，再在对偶上依次取等位评价的核。每一步都只统计已经构造出的评价像。

于是逐权有

$$
\dim U_h\ \ge\ \dim\mathcal A_h\ \ge\ \dim U_h .
$$

第一处用 $\operatorname{gr}_{\mathcal R}U$ 到 $\mathcal A$ 的满射，以及 $U_h$ 上有限穷尽的滤过。两端相等即证 (1) 的单射性。特别地，$\Phi$ 确实严格保滤过，任意非零向量的最高滤过符号在目标中保持非零。整个比较只用简单商的角色和代数结构，没有使用任何正性假设。
