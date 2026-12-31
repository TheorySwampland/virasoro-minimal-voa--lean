# 从流模到 Atlas 两条量词

本文补全[主证明](proof.md)的接口细节，并给出一种只取最低权向量的简化。对应 2026-12-12 的本机 research-task/task/research-swarm/lean/review/virasoro-update.md。这里是纸面等式，没有进行 Lean 实施。

## 仿射端

### 生成元与伴随

在 $U=L_k(\mathfrak{sl}_2)$ 的真空上，将字母 $(g,s)$ 解释为 $g_{(-s-1)}$，$s\ge0$。它等于 $(\partial^sg/s!)_{(-1)}$，对流和 Sugawara 向量分别给出 $J_{-s-1}$ 和 $L_{-s-2}$。所以[上游字长](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L28.tex#L377-L432)逐字就是右嵌套正规积的因子数。正规积改括号所产生的收缩均降次数，因为两生成元的奇异 OPE 系数至多含一个生成元及其导数。也可始终用右嵌套作为定义。商映射保权并与所有模作用交换，所以先按权取步再取商像，与在简单商直接张成相同。所有步骤均允许空字，负步为零。

不变双线性型 $\beta$ 取真空值一，径向型 $S(v,w)=\beta(v,\rho w)$ 第一槽线性。紧共轭送 $(E,F,H)$ 至 $(-F,-E,-H)$。权一初级流在 $\beta$ 下的转置为 $-J_{-n}$，故在 $S$ 下

$$
(E_n)^\sharp=F_{-n},\qquad (F_n)^\sharp=E_{-n},\qquad (H_n)^\sharp=H_{-n}.
$$

取 $J^1=(E+F)/\sqrt2,\ J^2=(E-F)/(i\sqrt2),\ J^3=H/\sqrt2$。在 $(E,F)=1,(H,H)=2$ 的标准不变型下这是正交归一基。$\rho J^a=-J^a$，$(J^a_n)^\sharp=J^a_{-n}$。有 $[J^1,J^2]=i\sqrt2 J^3$ 及循环置换，故主证明的 $f_{abc}=i\sqrt2\epsilon_{abc}$。主证明式 (5) 前的换标抵消只用反对称性。

Sugawara 场为 $\sum_a:J^aJ^a:/[2(k+2)]$。取其物理零模，$n,-n$ 和 $-n,n$ 两项正规排序后都是 $J^a_{-n}J^a_n$，$n>0$。零模平方只出现一次，故

$$
2(k+2)L_0=\mathcal C+2\sum_{a,n>0}J^a_{-n}J^a_n,\qquad
\mathcal C=E_0F_0+F_0E_0+\tfrac12H_0^2 .
$$

这些作用在普遍真空模中成立，逐个向量求和有限。由于最大分次理想受所有模保持，等式原样下降到简单商。在 $F_0v=0,\ H_0v=-2jv$ 上，$F_0E_0v=-H_0v=2jv$，故 $\mathcal Cv=2j(j+1)v$。

### 只用已知范围内的层

令 $P_{p,b}=\mathcal R_p U_b\cap(\mathcal R_{p-1}U_b)^{\perp_S}$。只有在 $b\le h$ 的各步非退化已证之后才使用它。映射

$$
P_{p,b}\longrightarrow (\mathcal R_p U_b)/(\mathcal R_{p-1}U_b)
$$

为同构，因为 $\mathcal R_p U_b=\mathcal R_{p-1}U_b\mathbin{\oplus^\perp}P_{p,b}$。零流保层，该同构与零流交织。正流在分次商上的作用恰对应保层分量 $A_i$，因为另一分量 $B_i$ 被商掉。相应地从第 $p-1$ 层出发的负流 $J^a_{-n}$ 的升层分量 $E_i$ 对应在分次商中乘以 $\partial^{n-1}\overline{J^a}/(n-1)!$。这里 $E_i$ 是主证明的记号，与根向量的模 $E_n$ 分开使用。

直接看伴随也可验证位移范围。$J^a_n$ 作用于 $P_{p,b}$ 落在第 $p$ 步，且对第 $p-2$ 步正交，因为 $J^a_{-n}$ 将该步送进第 $p-1$ 步。于是只有两层。$S$ 伴随把 $B_i$ 变为 $E_i$，乘入 $(-1)^p$ 后相邻两层异号，故 $B_i^\dagger=-E_i$。这里只对两端权都在 $[0,h]$ 中的映射取伴随。对 $[A_i,E_u]B_uv$，若 $i=(a,n),u=(b,l)$，中间权依次为 $h-l,h,h-n$ 或 $h-l,h-l-n,h-n$。负权空间按零处理。所以主证明式 (5) 没有使用高权结论。

若希望避开分次乘法的任何表示，令 $M=\sum_i E_iP_{p-1,h-n}$，求和中 $n$ 是 $i$ 的模编号。任意长度 $p$ 的字只要含一个流，就能将这个负流交换至最外层。与另一个流或负 Sugawara 模交换时，对易子只有一个流，产生的字长度至多 $p-1$。最外层流所乘的内字只需保留第 $p-1$ 层，因为更短的部分作用后仍在第 $p-1$ 步。故该字的第 $p$ 层投影在 $M$ 中。纯 Sugawara 字由零流杀死。这直接给出 $J^a_0 P_{p,h}\subset M$。若 $B_i v=0$ 对全部 $i$ 成立，则 $v\perp_G M$，故 $G(J^a_0 v,w)=G(v,J^a_0w)=0$ 对一切 $w\in P_{p,h}$ 成立。利用当层非退化性即得 $J^a_0v=0$。

### 最低权简化

也可免去对整个水平表示的等型分解。把主证明的 $a,b$ 先定义在整个 $P_{p,h}$ 上，$g=a+b$ 已正定。对 $v,w$ 在该层，有

$$
g(v,w)=\sum_{c,n>0}G(J^c_n v,J^c_n w)
$$

因为保层与降层的像正交。零模 $J^d_0$ 对 $G$ 和 $g$ 都自伴。对于后者，把 $J^d_0$ 移过上式两侧的 $J^c_n$，多出项按 $c,e$ 换标，即由 $\overline{f_{dce}}=-f_{dce}=f_{dec}$ 抵消。

写 $G(v,w)=g(Rv,w)$，$R$ 为 $g$ 自伴，且与全部零流交换。若有错号，取 $R$ 的某个负特征值 $\theta$。在其非零特征空间中取 $H_0$ 的最小特征值向量 $v$。存在这样的向量，因为该空间有限维且 $H_0$ 自伴。用 $E,F,H$ 的负模写成的字的 $H_0$ 电荷分别按 $2,-2,0$ 相加，均为偶整数，故在商中仍为偶整数。$F_0$ 降电荷二并保持该特征空间，所以 $F_0v=0$。又

$$
g(H_0v,v)=g([E_0,F_0]v,v)=-\|E_0v\|_g^2\le0.
$$

写 $H_0v=-2jv$，$j\in\mathbb N$。由上述 Casimir 计算，取 $\lambda=(k+2)h-j(j+1)$，于是对整层的任意 $w$，

$$
(a-b)(v,w)=\lambda G(v,w),\qquad
(a+b)(v,w)=\theta^{-1}G(v,w).
$$

从 $G(Xv,w)=-b(v,w)$ 得 $Xv=(\lambda-\theta^{-1})v/2$。无需另证 $X$ 与任意选定的不可约分解相容。主证明式 (5) 保证 $a(v,v),b(v,v)$ 中必有一个为零。若 $a(v,v)=0$，上文的分次同构把 $v$ 直接送入 [sing](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L44-L53) 中电荷 $-2j$ 的非零最低权向量，故可调用主证明的式 (1)。若改用[插值证明](height.md)，由水平 Weyl 元交换最高和最低权，正流子代数在此作用下不变。若 $b(v,v)=0$，上一小节直接给出 $j=0$。两种情形的矛盾与主证明一致。

## Comparator 端

按[定义](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Definition.lean)和[目标](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Challenge.lean)取 $Q=q+2$。

### 字、商与型

令 $\pi$ 把字的有限线性组合映入 $V_Q$。对 $u=(u_1,\ldots,u_r)$，令 $K(u)=L_{-2-u_1}\cdots L_{-2-u_r}$，$\pi u=K(u)\Omega$。空字的 $K$ 为恒等。ket 中第 $i$ 个整数为 $-(2+u_i)$，其相反数之和同时为 weight 和上游的 energyVir。任意次序的字通过对易子排成弱递减而不增长度，取商后等式保留。因此 InStep 的像恰为 $F_{p,h}$，严格小于 $p$ 的像为 $F_{p-1,h}$，其中 $p=0$ 时只允许零线性组合。

任意整数列 $I$ 的模积记为 $L_I$，按列从左至右乘。vacuumMoment 在 $c=c_Q$ 的值等于 $S(L_I\Omega,\Omega)$。为证这一点，在递归余量至少为列长时对列长归纳。空列给一。首模为负时用伴随令其在真空上按正模作用，得零。首模 $L_s$ 为非负时将其向右移动，每遇 $L_t$ 产生

$$
(s-t)L_{s+t}+\mathbf1_{s+t=0}\frac{c_Q}{12}(s^3-s).
$$

此时已经越过的前缀以原顺序放回，正是 commute 的累积前缀。每个新期望的列长至少少一，递归余量够用。完全移到最右时 $L_s\Omega=0$，包括 $s=0$。归纳也适用于有中间插入模的列。因而

$$
\operatorname{matrixElement}(Q,u,I,v)
=S(K(u)^\sharp L_I K(v)\Omega,\Omega)
=S(L_I\pi v,\pi u).
$$

实字和整数插入都被 $\rho$ 固定，故这些值实。空插入时也等于 $S(\pi u,\pi v)$。按第一槽线性、第二槽反线性延拓，径向 pairing 正是 $S(\pi a,\pi b)$。当 $a$ 的支撑全重 $h$ 时，NullAt 测试了所有同权字，而这些字张成整个 $V_{Q,h}$。异权正交且简单商的径向型非退化，所以 NullAt 当且仅当 $\pi a=0$。

### 平面与两条结论

记 $D=L_{-1},E=L_1$。插入 $D^sE^s$ 时，由伴随和实字上的对称性，matrixElement 等于 $S(E^s\pi u,E^s\pi v)$。故 planeEntry 的 pairing 为

$$
\sum_{s=0}^h \frac{S(E^s\pi a,E^s\pi b)}{(s!)^2}.
\tag{7}
$$

也可从 VOA 不变型直接得到 (7)。对等权 $a_0=\pi a,b_0=\pi b$，设 $x=z-w$。由平移协变性及真空平移不变性可把第二个插入点移到零，再用不变型定义与创生公式，

$$
\begin{aligned}
\langle Y(a_0,z)Y(\rho b_0,w)\rangle
&=\beta(Y(a_0,x)\rho b_0,\Omega)\\
&=\beta\big(\rho b_0,Y(e^{xE}(-x^{-2})^{L_0}a_0,x^{-1})\Omega\big)\\
&=(-1)^h x^{-2h} S(e^{D/x}e^{xE}a_0,b_0).
\end{aligned}
$$

最后一行在与 $b_0$ 配对后只留同权项，即两指数中同次幂的乘积。用 $D^\sharp=E$，并置 $x=i$ 使 $(-1)^h x^{-2h}=1$，恰得 (7)。这一推导在有理函数意义下成立，也不要求 $a_0,b_0$ 为准初级态。

在准初级权 $\Delta>0$ 的第 $r$ 级导数塔上，(7) 与 $S$ 的比值为

$$
\sum_{s=0}^r\binom rs\binom{2\Delta+r-1}s
=\binom{2\Delta+2r-1}r
=\frac{(2\Delta)_{2r}}{r!(2\Delta)_r}.
$$

第一式来自 $ED^r u=r(2\Delta+r-1)D^{r-1}u$。它与[平面插入点的计算](source.md#形式等价)完全相同，真空值为一。

也可直接从径向分层推出 (7) 的正性。$D,E$ 在各权之间保长度，因与单个负模交换时仍只有一个模，出现 $L_{-1}$ 时移到右端即可。二者互为伴随，故 $E$ 把第 $p$ 径向正交层送入低一权的第 $p$ 径向正交层。于是不同层在 (7) 中交叉项全零，同一层乘入 $(-1)^p$ 后每项非负，$s=0$ 项在非零向量上严格为正。

所以 (7) 在每一步非退化。若代表元在该步与整步正交，则 $\pi a=0$，即目标第一条。若代表元不满足 NullAt，且在第 $p$ 步与严格低于 $p$ 的字正交，则 $\pi a$ 是第 $p$ 正交层的非零向量，故 (7) 的实部乘 $(-1)^p$ 严格为正，即第二条。

### 规范核对

空字在权零取值一，权一没有字。$S(T,T)=B_2(T,T)=c_Q/2$，$S(iT,T)=i c_Q/2$。由 $ET=0$ 及 $EDT=4T$ 得 $S(DT,DT)=2c_Q$，$B_3(DT,DT)=10c_Q$。当 $Q=5$ 时，$L_{-2}^2\Omega-\tfrac35L_{-4}\Omega$ 被 $L_1,L_2$ 同时杀死，故被全部正模杀死，在简单商中为零。最后一个例子说明限制根须在真商上判定。
