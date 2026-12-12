# 边界仿射分级幺正性

**定理。** 设 $m\ge1,\ q=2m+1,\ k=-2+2/q$。令 $U=L_k(\mathfrak{sl}_2)$，以仿射流和 Sugawara 向量各计一次的滤过记作 $\mathcal R$。在每个共形权上，规范化紧实结构的径向 Hermitian 型 $S$ 限制到各 $\mathcal R_p$ 非退化，在 $\mathcal R_p\cap\mathcal R_{p-1}^{\perp}$ 上符号为 $(-1)^p$。

此处是 [Popov–Rastelli v5](https://arxiv.org/abs/2611.06616v5) 的仿射转移所需的输入。本文取 Hermitian 型对第一槽线性。以下用正流 Lie 代数的普通 Chevalley–Eilenberg 复形将定号归约到[不变量界](height.md)，再由该界排除余下情形。主证明的平方和式只用到这个复形的前两步。复形在每个总权上有限维。

## 规范与归纳

取长根平方为 $2$ 的归一化，用紧实形乘 $i$ 中的正交 Hermitian 基，记流为 $J^a_n$。例如从 $[E,F]=H$、$(E,F)=1$、$(H,H)=2$ 取 $(E+F)/\sqrt2,(E-F)/(i\sqrt2),H/\sqrt2$。有

$$
[J^a_s,J^b_t]=\sum_c f_{abc}J^c_{s+t}+k s\delta_{ab}\delta_{s,-t},
\qquad (J^a_s)^\sharp=J^a_{-s},
$$

其中 $f_{abc}$ 纯虚、全反对称，$\sharp$ 为 $S$ 的伴随。$S(\mathbf1,\mathbf1)=1$，$S$ 在简单商的每个权上非退化。这个约定等价于不变双线性型与固定紧实形的反线性共轭复合，因为权一流的不变型伴随带一个负号。所有水平自旋 $j$ 为整数，Casimir $\sum_a J^a_0 J^a_0$ 在自旋 $j$ 上为 $2j(j+1)$。Sugawara 等式为

$$
\sum_{n>0,a}J^a_{-n}J^a_n=(k+2)L_0-\frac12\sum_a J^a_0 J^a_0.
\tag{1}
$$

权零由真空给出。设 $h>0$，在所有较低权已知定理。先证 $\mathcal R_p U_h$ 非退化。若 $v$ 在其限制根中，则 $J^a_n v$ 在低权的第 $p$ 正交层，$n>0$。这是因为正流保滤过且 $J^a_{-n}$ 至多升一步。式 (1) 右侧保滤过，与 $v$ 配对为零。左侧为同号平方和，所以一切正流杀 $v$。而 $U_h$ 由负流作用于低权张成，故 $v=0$。这一步与 [LeanVOA 第 19 章](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L19.tex) 的仿射非退化论证相同。

现在直到权 $h$ 都已有正交层，记作 $U_{p,b}$，其中 $b$ 为权。定义 $G|_{U_{p,b}}=(-1)^p S|_{U_{p,b}}$，各层相互正交。$G$ 非退化，当权尚未使用正性。零流保持各层，正流只有保层与降一层两部分。确实，对 $v\in U_{p,b}$ 和 $z\in\mathcal R_{p-2}U_{b-n}$ 有 $S(J^a_n v,z)=S(v,J^a_{-n}z)=0$。负流的两个分量相应保层与升一层。

## 两个微分的交叉关系

用指标 $(a,n)$，$n>0$，引入外乘 $\varepsilon_{a,n}$ 和收缩 $\iota_{a,n}$，以外单项式正交归一的正定型使它们互为伴随。单个外变量重 $n$，不计入 $\mathcal R$。令 $C^b$ 为 $U$ 张量外次数 $b$ 后取总权 $h$ 的子空间。把 $S,G$ 各自与此外代数正定型作张量积，仍记 $S,G$。于是 $G$ 在所有 $b>0$ 的 $C^b$ 上正定。记 $G$ 的代数伴随为 $\dagger$。

在 $C^\bullet$ 上取正流 Chevalley–Eilenberg 微分

$$
d=D+P,\qquad
D=\sum_{a,n>0}\varepsilon_{a,n}J^a_n,\qquad
P=-\frac12\sum_{\substack{s,t>0\\a,b,c}}
 f_{abc}\varepsilon_{a,s}\varepsilon_{b,t}\iota_{c,s+t}.
$$

各处基指标都取遍三元基。$d^2=0$ 来自正流表示及 Jacobi 恒等式。按层降幅写 $d=d_0+d_1$，其中 $P$ 全在 $d_0$。比较降幅得到 $d_i^2=0$ 及 $\{d_0,d_1\}=0$。

还需要

$$
\{d_0^\dagger,d_1\}=0.
\tag{2}
$$

为此直接证明 $\{d,d^\sharp\}$ 保层。外代数关系给出

$$
\{D,D^\sharp\}
=\sum_{a,n>0}J^a_{-n}J^a_n+
\sum_{a,b,s,t>0}\varepsilon_{a,s}\iota_{b,t}[J^a_s,J^b_{-t}].
$$

另有

$$
\{P,D^\sharp\}
=\sum_{s,r>0}\sum_{a,b,c}
 f_{abc}\varepsilon_{a,s}\iota_{c,s+r} J^b_{-r}.
$$

即先收缩 $P$ 的第一外乘得 $-\sum f_{bac}\varepsilon_{a,s}\iota_{c,s+r}J^b_{-r}/2$，收缩第二外乘贡献相同。这恰消掉上式 $t>s$ 的流项，因为 $f_{acb}=-f_{abc}$。取 $\sharp$ 伴随消去 $s>t$ 的项。等指标项仅有零流与标量，$\{P,P^\sharp\}$ 只含外代数算子，首项由 (1) 保层。故整个反对易子保层。取降一层的分量即得 (2)，因为 $d_0^\sharp=d_0^\dagger$。因此

$$
\Delta_0=\{d_0,d_0^\dagger\},\qquad
\Delta_0 d_1=d_1\Delta_0 .
\tag{3}
$$

这里的交换关系在当权 $G$ 仍可能不定时就成立。

## 排除错号

固定 $C^0$ 的一层和一个水平自旋等型分量 $V\subset U_{p,h}$，记 $A=d_0|_V,\ B=d_1|_V$。等型分量正交非退化，$\Delta_0$ 保持 $V$，因为微分与水平作用相容，水平作用在外代数上是余伴随作用并保持所选正定型。令

$$
a(u,v)=G(Au,Av),\qquad b(u,v)=G(Bu,Bv),\qquad
\lambda=(k+2)h-j(j+1).
$$

$C^1$ 正定，故 $a,b$ 半正定，且 $a+b$ 正定，因其根被所有正流杀死。(1) 给出

$$
a-b=\lambda G|_V.
\tag{4}
$$

选 $a+b$ 的正交归一基并对角化 $a$，则 $b$ 也对角。若 $\lambda\ne0$，$G$ 同时对角。若 $\lambda=0$，$a=b=(a+b)/2$，可再酉变换使 $G$ 对角。若 $G$ 非正定，取其中一个负方向 $v$。由 $C^0$ 上 $\Delta_0=d_0^\dagger d_0$ 及此共同对角化可知

$$
\Delta_0v=\mu v,\qquad \mu=\frac{\|Av\|_G^2}{G(v,v)}.
$$

假若 $Av,Bv$ 均非零，则 $\mu<0$。由 (2)，$d_0^\dagger Bv=-d_1d_0^\dagger v=0$。由 (3) 得

$$
0\le\|d_0Bv\|_G^2=G(Bv,\Delta_0 Bv)=\mu\|Bv\|_G^2<0 .
$$

左端只用 $C^2$ 正性。通往 $C^0$ 的项已经为零，所以没有循环。余下两种情况如下。

* 若 $Bv=0$，则由 (4) 得 $\lambda<0$。而 $v$ 与所有 $J^a_{-n}U_{p-1,h-n}$ 正交。在相应的分次商上，这些生成元的乘法像的余核由纯 Sugawara 符号及其导数的乘积张成，水平作用平凡。若 $j>0$，该自旋分量全在乘法像中，与其非退化性矛盾。故 $j=0$，从而 $\lambda=2h/q>0$，矛盾。
* 若 $Av=0$，则由 (4) 得 $\lambda>0$。$v$ 的符号非零且被所有正流杀死。由[严格嵌入](strict.md)和[正流不变量界](height.md)，$h<qj(j+1)/2$，故 $\lambda<0$，矛盾。

两者同时为零已由 $a+b$ 正定排除。这样 $G$ 在当权每层均正定，归纳完成。

## 辅助级别

转移时还用 $V^\ell(\mathfrak{sl}_2)$，$\ell<-2$，只以流的个数过滤。上述证明也直接给出所需结果。先在普遍真空模中排除正权奇异向量，因为若被所有正流杀死，(1) 左侧为零，而右侧在每个等型分量上的特征值 $(\ell+2)h-j(j+1)$ 严格为负。任何非零真子模的最低权向量都给出这样的奇异向量，所以此模简单且型非退化。重复归纳时 $Av=0$ 要求特征值正，已排除。$Bv=0$ 也不可能，因为普通 PBW 分次代数由流生成，在正权上上述乘法像的余核为零。这也重获 [Popov–Rastelli 的低于临界级别定理](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalAnchor.lean)。
