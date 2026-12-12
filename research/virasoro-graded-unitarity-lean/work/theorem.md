# 原题与核验对象

## 完整声明

命名空间为 `ResearchAtlas.Atlas0028VirasoroGradedUnitarity`。以下声明逐字取自[解答](../output/Solution.lean)，与固定[题面](../input/comparator/Challenge.lean)一致。定理没有隐式参数、类型类参数和额外数学假设。五个显式参数依次是自然数 $q$、下界证明、奇性证明、自然数权 $h$ 和自然数长度上界 $p$。

```lean
theorem graded_unitary (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (h p : ℕ) :
    let B := pairing (planeEntry q h)
    (∀ a : State, InStep h p a → (∀ b : State, InStep h p b → B a b = 0) → NullAt q h a) ∧
    (∀ a : State, InStep h p a → ¬ NullAt q h a →
      (∀ b : State, (∀ u ∈ b.support, weight u = h ∧ u.length < p) → B a b = 0) →
      0 < (-1 : ℝ) ^ p * (B a a).re)
```

[最终类型与传递公理](verification/Final.txt)记录 Lean 对常量本身的输出。其传递公理恰为 `propext`、`Classical.choice` 和 `Quot.sound`。解答只导入 [Atlas28.Actual](../output/Atlas28/Actual.lean) 和它的依赖，所有题面用语都取自 72201c4 的[原定义](../output/ResearchAtlas/Atlas0028VirasoroGradedUnitarity/Definition.lean)。对含占位的题面文件只作隔离核验。

## 如何核对两个量词

* `Word` 是自然数列表，含空字。字母 $i$ 表示 $L_{-2-i}$，字重是 $2+i$ 之和。列表保留顺序。`State` 为这些字的有限复线性组合。`InStep h p` 允许支撑中的全部权 $h$、长度至多 $p$ 的字。
* 中心荷为 $13-12/q-3q$。径向矩阵元用原题的真空对易递归计算。`NullAt q h a` 要求对每一个同权字的径向配对消失，不限制测试字的长度。第一项假设是第 $p$ 步内的全部平面测试消失，结论是同权径向根。
* 在第二项中，$a$ 在商中非零，测试向量 $b$ 的每个支撑字均须满足严格不等式 $\ell(u)<p$。因此 $p=0$ 时允许的测试向量只有零。结论给出 $(-1)^p\operatorname{Re}B(a,a)>0$。
* 平面矩阵元取 $0\le j\le h$，插入 $L_{-1}^jL_1^j$，除以 $(j!)^2$ 后求和。第一槽线性，第二槽反线性，共轭固定每个实字。

## 同权商

[Descent](../output/Atlas28/Descent.lean) 先限制到同权子空间，再商去上述完整径向根。`Descent.step` 和 `Descent.earlier` 分别是两种长度条件的商像。`Descent.form` 通过任意代表元计算，[下降证明](../output/Atlas28/Descent.lean)保证其不依赖选取。全参数 [on_quotient](verification/Actual.txt) 给出每步非退化和每个严格前步正交层上的符号。与上游简单 Virasoro 真空模之间的同构保留两种商像、共轭和含阶乘的平面配对，见 [quotient_conj 和 quotient_plane](verification/Final.txt)。

数学分工见[原稿对照](transition.md)、[英文说明](argument.md)与[上游声明索引](source.md)。实测范围与比较器状态见[核验记录](STATE.md)。
