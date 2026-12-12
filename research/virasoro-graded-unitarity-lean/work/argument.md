# Atlas 28 proof map

Read the [verification record](STATE.md) before citing this work. The [solution](../output/Solution.lean) proves both tests for every odd $q\ge5$ and all weights and lengths. [Lean’s output](verification/Final.txt) lists the full type and its three transitive axioms. The following account explains how the source is organized and which assumptions each theorem consumes.

The pinned [Comparator report](verification/comparator.json) accepts the original statement. It records successful statement comparison, axiom inspection and replay by the default Lean kernel. The two modules were built and exported separately. This macOS check ran without a sandbox, using incrementally compiled objects. No additional kernel or clean rebuild was used.

## Virasoro side

The [locked target](../input/comparator/Challenge.lean) has two conclusions on representatives in `List ℕ →₀ ℂ`. In the first, a representative in the plane radical of its own step must lie in the **full homogeneous radial radical**. In the second, a non-null representative that passes the strict earlier-step plane tests must have a strictly positive signed real diagonal. The strict test remains empty on letters at length zero, so only the zero linear combination is available there.

Write $x_u=L_{-2-u_1}\cdots L_{-2-u_r}\Omega$ and $\pi a=\sum_u a_u x_u$. The finite recursive computation in [Moment](../output/Atlas28/Moment.lean) proves the arbitrary-insertion identity by moving one nonnegative mode through a suffix. A crossing replaces two modes by one or zero modes. This gives the depth invariant in `vacuumMoment_go_eq`. The order of the accumulated prefix is preserved. The recursion is interpreted against a normalized bilinear form $\beta$ with $L_m$ adjoint to $L_{-m}$. In particular the plane matrix at separation $i$ has the exact word formula
$$
B_h(u,v)=\sum_{j=0}^{h}\frac{\beta(E^j x_u,E^j x_v)}{(j!)^2},
\qquad E=L_1 .
$$
For complex coefficients [State](../output/Atlas28/State.lean) and [Bridge](../output/Atlas28/Bridge.lean) recover $B_h(a,b)=\beta(T_h\pi a,\rho\pi b)$, where $T_h=\sum_{j=0}^hD^j E^j/(j!)^2$ and $D=L_{-1}$. The real structure fixes each word. No assertion of linear independence of the words occurs in this passage.

The [plane argument](../output/Atlas28/Plane.lean) works with finite-dimensional steps $F_{h,p}$ of an infinite-dimensional ambient space. It uses only the radial layer signs through the desired length at every weight. Both $D$ and $E$ preserve length bounds by [Shift](../output/Atlas28/Shift.lean), including the term $[L_1,L_{-2}]=3L_{-1}$ acting on the tail. Thus $T_h$ preserves each step. Radial orthogonality to earlier steps is stable under applying $E$ because its adjoint $D$ preserves those steps too. Consequently the signed plane diagonal is a sum of nonnegative numbers on each radial layer. Its constant term is strictly positive on a nonzero vector.

Surjectivity of $T_h$ on earlier steps now converts a plane test $\beta(T_hx,y)=0$ into a radial test $\beta(x,z)=0$ for every $z=T_h y$ there. If $T_h x=0$, the resulting radial layer sign forces $x=0$. Finite dimension gives surjectivity on the current step. This is induction on length, including zero and repeated steps. It yields `step_nondegenerate` and `layer_pos` without assuming nondegeneracy of the plane form. For the identification of the homogeneous kernel, every weight-$h$ word has length at most $h$. The forward direction uses all those tests, and the reverse direction is linearity.

The [actual quotient adapter](../output/Atlas28/Virasoro.lean) has been checked on the pinned toolchain. It uses the normalized simple form `Bsimp`, the quotient image of the sorted span and LeanVOA's length-preserving insertion theorem. In the comparison of layers, the conjugation appears on the first input in LeanVOA. Symmetry of the bilinear form identifies its signed diagonal with the diagonal used here. The formula for general complex representatives still has the conjugation on the second input.

## The length-two result

[ThroughTwo](../output/Atlas28/ThroughTwo.lean) instantiates the preceding argument with LeanVOA’s boundary real structure at $q=2n+1$, $n\ge2$. The upstream theorem supplies the radial signs at lengths zero, one and two for every weight. These signs suffice for both Atlas assertions in this range. [The checked types](verification/ThroughTwo.txt) include the original tests on representatives and their quotient formulation. The separate stabilization argument also settles all $p>\lfloor h/2\rfloor$. These cases cover every step up to weight five.

## A direct check of the first two steps

In [OneMoment](../output/Atlas28/OneMoment.lean) the recursive evaluator alone suffices for lengths zero and one. Write $B_{i,m,j}$ for the vacuum moment with $i$ copies of $1$, then $m$, then $j$ copies of $1$, ending with $-(i+m+j)$, where $i,m,j$ are natural numbers. Moving the first $1$ rightward gives
$$
B_{i+1,m,j}=(1-m)B_{i,m+1,j}+(i+m+j+2)B_{i,m,j}.
$$
For $i=j=0$ one has $B_{0,m,0}=c(m^3-m)/12$. A simultaneous induction on $j$ proves $B_{i+1,m,j}=0$ and $B_{0,m,j+1}=(m-1)B_{0,m+1,j}$. In the second identity the commutator terms after crossing the first $1$ have a leading $1$ and a shorter suffix. The remaining word containing only ones and their balancing mode vanishes by a separate induction. Thus no representation assumption is used to eliminate a leading $1$.

For $c=c_q<0$ every $B_{0,m,j}$ is nonpositive, including $m=0$ where the factor $m-1$ requires the separate vanishing at $m=1$. A leading pair $m+1,-1$ reduces to $m$ with coefficient $m+2$. Applying this $j$ times proves nonpositivity of each inserted diagonal in the plane sum. The $j=0$ term is strictly negative at every weight $n+2$. A complex state in the first step is supported on at most one word of its weight, so its diagonal is scaled by the squared norm of its coefficient. The radial test on that same word detects nonvanishing. For any repeated step, the representative itself is an earlier-step test. This proves the two Atlas conclusions for all $q\ge5$ with $p\le1$ at arbitrary weight, and for $h\le3$ at arbitrary step. The argument provides a separate check of the conventions and does not reach arbitrary length.

## Current side

Take $Q=2t+5$, $m=t+1$, $k=-2+2/(2m+1)$. The [transfer](../output/Atlas28/Transport.lean) applies the upstream socle-spectrum theorem at $m$ and proves its inputs separately. It requires the simple affine vacuum module with the corrected filtration counting a current and the Sugawara state as one factor each.

The [current induction](../output/Atlas28/Affine.lean) first derives separation at weight $h>0$. A vector in the radical of a restricted step has all its positive-current images in the same layer of strictly lower weights. The Sugawara sum paired with the vector is zero because its value preserves that step. The common signs of the lower images force every positive current to kill the vector. The joint kernel is trivial in positive weight by negative-current spanning and the simple quotient radical theorem.

There is now a self-adjoint projection $P$ onto the preceding step in weights at most $h$. Put $Q'=1-P$. In the Chevalley basis use the dual current family $N_a(n)=d_a J_{s(a)}(-n)$ with $s$ exchanging $e,f$ and $d=(1,1,1/2)$. For positive indices put $A=Q'J$, $B=PJ$, $E'=Q'N$. The real part of the signed layer form is used in [the square calculation](../output/Atlas28/Square.lean). With $X=\sum_u E'_u B_u$ and $F_{iu}=B_uA_i-B_iA_u$, the contraction $\sum_u E'_u F_{iu}=A_iX$ follows from the two projected commutators and a reindexing. The mixed commutator is evaluated after $B_u$. Keeping the entire rectangular summation range is essential because the terms obtained by exchanging the order can survive even when the original double image is zero. The resulting estimate is $\operatorname{Re}a(Xv,v)\le0$.

In [Lowest](../output/Atlas28/Lowest.lean) the positive auxiliary form $g=a+b$ makes a negative direction of $G$ into a negative generalized eigenvector $G(v,w)=\theta g(v,w)$ of lowest horizontal charge $r$. This only uses that $r$ is real. No decomposition into irreducible horizontal representations or prior evenness of the spectrum is needed. The [local sign argument](../output/Atlas28/Projected.lean) uses the Casimir gap $\lambda=2h/(2m+1)-r^2/4+r/2$. For $a(v,v)=0$ the actual nonzero singular symbol gives $r=-2j$ and a strict negative gap by the [degree bound](../output/Atlas28/Height.lean). For $b(v,v)=0$ the horizontal image lies in the span of negative-current images modulo the preceding step. The adjoint test gives $H_0v=0$, hence a positive gap. Both contradict $a-b=\lambda G$ on the given direction. In the remaining case,
$$
(-2\theta)Xv=(1-\lambda\theta)v,\qquad
1-\lambda\theta=\frac{2b(v,v)}{a(v,v)+b(v,v)}>0 .
$$
The square estimate contradicts the positivity of $a(v,v)$. This scaling also works at zero gap.

The required [symbol result](../output/Atlas28/Spectrum.lean) is built without assuming affine positivity. The rank bound counts labels whose degree is $j+\sum_{s=1}^{m-1}(c_s^2+c_s)+\mathrm{inv}$. A descending pair maps injectively to the pair with threshold the value of its first letter. The rectangle at threshold $s$ has $c_s(j-c_s)$ elements. This yields $h\le j+(m-1)j(j+1)$ and the required strict inequality for $h>0$.

## Attribution

The upstream library is [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965) by Fedor K. Popov and Leonardo Rastelli, under [Apache-2.0](../input/leanvoa/LICENSE). Its [paper](https://arxiv.org/abs/2611.06616v5) states the affine-to-Virasoro implication. The additional argument comes from the [fixed filtered-sign manuscript](../input/atlas/attempt/20261211-filtered-sign/proof.md) and its [independent review](../input/review/virasoro-proof.md). The distinction between these sources and the proven Lean statements is material. A proof of the implication alone leaves its premise open.

## An independent proof about the plane tests

[Mobius](../output/Atlas28/Mobius.lean) proves surjectivity on each step before any sign statement. It uses the tower identity from [LeanVOA](../output/VOA/Core/InvariantFormCanonicalVir.lean), proved here for the mode relations alone. For an eigenvector of $H=L_0$ of weight $w$ one has
$$
E^{r+1}D x = D E^{r+1}x + (r+1)(2w-r) E^r x.
$$
If $E^{r+1}x=0$ and $0\le r\le w$, then $E^{r+j+1} D^j x=0$ and $E^{r+j} D^j x$ is a nonnegative real multiple of $E^r x$. For $v$ of weight $h$ with $E^{k+1}v=0$, use this result at $x=E^j v$, $w=h-j$, $r=k-j$ when $j\le k$. For $j>k$ the term is zero. The coefficient of $E^k v$ in $E^k T_h v$ is therefore strictly positive because it includes the constant term. Starting at $E^{h+1}v=0$ and descending shows that $T_h v=0$ implies $v=0$. The step is finite dimensional and is preserved by $T_h$, so this proves surjectivity there.

[Tests](../output/Atlas28/Tests.lean) applies this to the right input of the pairing. The test vector for $b$ is exactly $\sum_v\overline{b_v} x_v$, even for a realization with no chosen conjugation on its ambient space. The radial test applies a linear functional to this vector, and the plane test applies the same functional after $T_h$. The individual words span the test space. The two annihilators thus agree on every step, with no hypothesis on the first input. Every weight-$h$ word has at most $\lfloor h/2\rfloor$ letters, so once this bound is reached the test is equivalent to the full radial radical test.

### Existence of a normalized model for the recursion

[Cyclic](../output/Atlas28/Cyclic.lean) starts from a nonzero vector $\Omega$ killed by $L_m$ for all $m\ge-1$. The span $U$ of the creation words is invariant under all integer modes. To see this, commute $L_m$ with the first creation mode and apply induction to the shorter word. The nonzero eigenspaces of $L_0$ span a space disjoint from its kernel, so there is a linear functional $f$ taking value one on $\Omega$ and vanishing on every nonzero eigenspace. On $U$ one has $fL_i=0$ for $i\le1$. In fact a nonempty word has weight at least two. After applying such a mode its weight stays positive. On the empty word the only remaining zero-weight case is $i=0$, which kills the vacuum.

On $U\oplus U^*$ use $\widehat L_m(x,g)=(L_m x,g\circ L_{-m})$, vacuum $(\Omega,f)$ and pairing $\beta((x,g),(y,b))=g(y)$. The central term is unchanged under the reversal $(m,n)\mapsto(-n,-m)$. The pairing is normalized and satisfies $\widehat L_m^*=\widehat L_{-m}$ in the bilinear sense. These are exactly the data needed to interpret the recursion. The possible degeneracy of the evaluation pairing causes no change to the numerical matrix entries or to the definition of the radial radical.

[The linear-dilaton action](../output/VOA/Examples/VirasoroFock.lean) provides these modes at charge $1-12\lambda^2$. [Existence of the parameter](../output/VOA/Examples/VirasoroNonvanishing.lean) holds over the complex numbers for every central charge in the evaluator. No positivity of the Fock form or identification of the Fock representation with a simple quotient enters the argument.

### Descent to a single homogeneous quotient

[Descent](../output/Atlas28/Descent.lean) treats the quotient using the literal Atlas matrices. Transposing the auxiliary normalized bilinear form preserves all four vacuum conditions, hence the two real word matrices are symmetric. With conjugation on the second coefficient this gives Hermitian symmetry. The full radial tests identify exactly the representatives annihilating every plane test at the same weight. Symmetry then permits either representative to be changed by a radial null vector. Both forms therefore descend to the same quotient. Coefficientwise conjugation also descends and fixes the class of each real word. The lifted filtration and its strict predecessor are their actual images. The theorem `quotient_iff` proves the two-way comparison with the original pair of statements.

### Comparison with the simple representation

[Model.equiv](../output/Atlas28/Realization.lean) applies the first isomorphism theorem to the homogeneous realization. The hypotheses are normalization, equality of the central charges, equality of the word steps and separation on the entire homogeneous component. Every word class maps to its creation vector. Both the current step and the strict predecessor are preserved, including the zero strict predecessor at length zero. The map carries coefficient conjugation to the chosen real structure. Since the words span, two such real structures necessarily act identically on each weight space. In particular the bounded and full transfers can choose their natural real structures independently.

The two conditional arrows are composed in `Model.from_current`. Its hypotheses include the input to the current induction and a transfer from the graded unitarity of exactly this current system to that of the target. The theorem checks the composition without treating either graded-unitarity statement as an available fact. The [source index](source.md) gives declaration links to the original upstream code.

## Removing the ordinary-module detour

In the proof of existence of a positive-current singular vector, take a nonzero graded subspace $Q$ stable under the currents. Its decomposition as a supremum of $Q \cap W_n$ gives a nonzero intersection. Negative grades vanish, so there is a least such $n$. A nonzero $v$ in that intersection has $u_{(m)}v$ in $Q \cap W_{n-m}$ for each weight-one current $u$. This space is zero for $m \ge 1$. [Bottom](../output/Atlas28/Bottom.lean) proves the argument without an ordinary-module structure on $Q$. The use at the specific affine singular quotient is in the [optional source reduction](narrow.py) and awaits compilation.

## The current vacuum and the actual quotient

[Separation](../output/Atlas28/Separation.lean) combines simplicity and Li’s homogeneous radical criterion directly in the target. Pair the proposed singular vector with a negative current image. Its positive current vanishes, so by adjunction the pairing is zero. Spanning of the positive grade then gives zero. This reasoning requires no comparison of the two canonical invariant forms along the quotient map.

[Compact](../output/Atlas28/Compact.lean) uses cyclic generation by the negative currents. Both vacuum matrix elements vanish on a nonempty creation word. Moving one current across the pairing proves symmetry by induction. In the conjugation calculation the two minus signs come from the compact action and adjunction. Interchanging the two root colours twice gives the identity. The [concrete calculation](../output/Atlas28/AffineStep.lean) applies these identities on the maximal graded ideal quotient. The [level and compact involution](../output/Atlas28/Conjugation.lean) and the [singular spectrum](verification/Spectrum.txt) supply the inputs used in [Actual](verification/Actual.txt).

## Converse comparison

[Quasi](../output/Atlas28/Quasi.lean) proves that the two plane tests through any fixed length, in all weights, are equivalent to the radial sign just on the quasi-primary vectors of those layers. Put $E=L_1$, $D=L_{-1}$. For a positive-weight vector $x$ one has $E^h x=0$, since no word has weight one. If $E^{r+1}x=0$ and $y=E^r x\ne0$ with $0<r<h$, then $E^rD^ry=ay$ for $a=r!(2(h-r))_r>0$. Both $y$ and $z=D^r(y/a)$ satisfy all the required earlier-step tests. The remainder $x-z$ has smaller depth, and the two cross terms vanish by adjunction. The diagonal of $z$ is $1/a$ times that of $y$. This proves the reduction by induction. In the other direction, a quasi-primary vector is fixed by the plane operator.

[Comparison](../output/Atlas28/Comparison.lean) recovers the full upstream predicate. Reality of every diagonal follows from the radial Hermitian form on the same quotient. Symmetry permits conjugation to move to the other slot on the diagonal. A nonzero radical vector of a step would have a zero pairing with its own conjugate in that step, contradicting the layer sign. The negative integer grades vanish. [The checked equivalence](verification/Comparison.txt) allows every choice of the real structure on the simple Virasoro VOA at the specified charge.

## Odd top weights and real vectors

[OddTop](../output/Atlas28/OddTop.lean) identifies the only sorted top word at weight $2p+1$ and length $p>0$. Modulo shorter words the derivative of the length-$p$ zero word equals $p$ times that word. Thus its quasi-primary layer is zero. On the full orthogonal layer [Top](../output/Atlas28/Top.lean) obtains $L_{-1}L_1=4p$ and transfers the even radial sign to the next odd weight. [RealLayer](../output/Atlas28/RealLayer.lean) shows that the signed norms of $x+\rho x$ and $i(x-\rho x)$ sum to four times that of $x$. Both are fixed by $\rho$ and satisfy the same quasi-primary and orthogonality constraints. The [combined equivalence](verification/Residual.txt) preserves arbitrary complex coefficients in the Atlas statement.

## The weight-six calculation

Use the images $a,b,c',t$ of the four universal basis elements for the partitions $(6),(4,2),(3,3),(2,2,2)$. Let $c$ denote the central charge. [The Gram calculation](../output/Atlas28/Six.lean) takes $z=-6(10c+13)a-3(42c+67)b+93c'+(70c+29)t$. Its first three pairings vanish, and $\beta(z,t)=\ell=3c(2c-1)(5c+22)(7c+68)/4$. For a real layer vector $x$, evaluating the functional $\ell\beta(x,-)-\beta(x,t)\beta(z,-)$ on the four spanning elements makes it zero. Hence $\ell\beta(x,x)=(70c+29)\beta(x,t)^2$. The last pairing cannot vanish for a nonzero layer vector by separation. The right side is strictly negative, while $\ell\ge0$. This covers both exceptional charges without cancellation of a zero factor. [The actual Lean proof](verification/Six.txt) then extends through weight seven by the preceding translation argument.

## Compact real structure and singular rank

[ConjugationSource](../output/Atlas28/ConjugationSource.lean) uses the universal vacuum representation to construct the Chevalley map and the conjugate representation. Their composite $C$ fixes the vacuum and the stress vector and acts on the current generators by $(E,F,H)\mapsto(-F,-E,-H)$. For the maximal graded ideal $I$, $C^{-1}I$ is an ideal missing the vacuum. Maximality gives $C^{-1}I\subseteq I$. Applying this inclusion to $Cx$ for $x\in I$ and using $C^2=1$ proves stability. [Conjugation](../output/Atlas28/Conjugation.lean) descends this semilinear map to the simple quotient. Cyclicity determines its additive map uniquely for the stated action on the currents.

For $r=p+1$ let $F_r$ be the supremum over all weights of the corrected step. [Rank](../output/Atlas28/Rank.lean) works on $F_r/(F_p\cap F_r)$ and takes the image of the degree-$d$ subspace in that quotient. Independence of the grading identifies the kernel on degree $d$. Each image is finite dimensional, so a nonzero singular class implies positive rank. An upper bound by the number of socle labels at the same degree and charge then gives a label and the strict Sugawara inequality. Only the rank clause is used in this implication. [Spectrum](verification/Spectrum.txt) certifies the rank estimate on this quotient. [Transport](verification/Transport.txt) also takes the full spectrum into the coset transfer.

## Level indexing and the arrangement argument

[Link](verification/Link.txt) uses the actual level tuple at $m=t+1$, including the Lee–Yang presentation at $m=1$. The affine denominator is $2m+1$, whereas the Atlas parameter is $2m+3$. The equality of the compact additive maps follows from the current law. Rewriting the diagonal value transports signed positivity to the real structure expected by the transfer. The rank premise is on exactly this quotient. Both the rank premise and the transfer premise remain explicit in the checked result.

[Arrangement](verification/Arrangement.txt) obtains the full polynomial inclusion for every positive $n$. Popov's argument gives it for $n\ge2$. At $n=1$ and positive variable count, collapse on a singleton is the identity. Therefore the vanishing condition forces the polynomial to be zero. With no variables, the ideal generated by the powers of the variables is zero even at cutoff zero. This removes the degree-window restriction in the singleton case.

## The all-slot Poincaré lemma

In $\mathbb C[T_0,T_1,\dots]$ let $J_n$ be the ideal generated by every coefficient of $(\sum_{i\ge0}T_i z^i)^n$. Fix the ordinary degree $k$ and the weight $E$ for $\mathrm{wt}(T_i)=i+1$. If each derivative of $F$ with respect to $T_i$ for $i\ge N$ belongs to $J_n$, then $F$ modulo $J_n$ lies in the span of products of $k$ letters of the same weight with all indices $<N$. [Poincare](verification/Poincare.txt) holds for all $n\ge1$ and all $N,k,E\ge0$. The polarization proof is Popov’s, with [the full arrangement input](verification/Arrangement.txt) supplying the singleton case as well.

The proof constructs the actual spectrum once. Only the rank component enters the current proof. The coset step invokes the original `twoSeries_gradedUnitary_of_socleSpectrum`, which takes the complete spectrum, including transversality. No implication from rank alone to the transfer is assumed.

## Length in the simple quotient

Let $q=2n+3$, $n\ge1$. For a Gordon word $w$ of length $p$, the condition $w_i\ge w_{i+n}+2$ implies $w_i\ge2s$ whenever $i+ns<p$. Summing the lower bounds gives $2p(s+1)\le h+ns(s+1)$ for each $s\ge0$. [Gordon.energy](verification/Gordon.txt) proves this by induction on $s$ and the word. Taking $s=\lfloor p/n\rfloor$ and using $(p-ns)(n(s+1)-p)\ge0$ yields $p(p+n)\le nh$.

The boundary singular-vector recursion gives all the jet relations. The Gordon spanning theorem then exhausts the simple weight space before length $p$ whenever one of the inequalities fails. Hence all plane tests of strictly smaller length already detect the full homogeneous radical. This proves both assertions there. A failure at $p+1$ suffices for nondegeneracy at $p$. This application requires neither a lower character estimate nor independence of the spanning family.

## Counting in the quotient

[Count](verification/Count.txt) checks the definitional equality of the label cardinalities in the local affine rank bound and in LeanVOA. Popov's length-refined identity expresses the number of Gordon words at weight $h$ and length $r$ as the sum of the gap-two counts over the socle labels of size $r$. Its sum over $0\le r\le h$ equals the finite alternating Rocha–Caridi coefficient.

Transport along the actual realization identifies the dimensions of the homogeneous Atlas quotient and its steps with the corresponding VOA dimensions. Spanning gives an upper bound by the cumulative count at every step. The converse requires only the lower bound for the **total** dimension in each weight. The checked equivalence `Count.refined_iff` spells out exactly this input. It is separate from both the combinatorial identity and positivity.

## The determinant and refined character

[Determinant.gram](verification/Determinant.txt) specializes the Kac determinant to $t=2/q$ with $q>0$, every complex highest weight and every level. The polynomial argument goes through the nonreal screening construction before evaluation. In particular it does not assume distinct roots at the rational point.

In the vacuum curve proof the nonvanishing complement and the shifted Verma determinant supply orders $a$ and $b$. The kernel dimension $k$ of the complement block contributes an additional determinant factor. If $b+k>a$, cancelling the common power away from $t_0$ leaves the nonzero factor equal to a continuous function times a positive power of $t-t_0$. Taking the limit gives a contradiction. The local extraction `order_of_curve` preserves this argument and supplies the actual determinants only after the continuous-function calculation.

The resulting rank bound gives the opposite inequality in [Count.refined_iff](verification/Count.txt). [ExactCount.original](verification/ExactCount.txt) counts a basis of the image of each Atlas step using precisely the sorted Gordon words of energy $h$ and length at most $p$. The proof works on the image of **all** ordered words by the previously verified realization. Dimension equality does not determine the signature.

## Identifying the first coset factor

[Factor](verification/Factor.txt) uses the translated action on the first factor of the BRST complex. The quotient defining the factor is the quotient by the maximal graded ideal of the noncritical universal affine VOA. The current state is the image of $J^a_{-1}\mathbf{1}$. At every coset level, its mode in the purely even super vertex algebra is definitionally the same endomorphism as the one used in the rank argument. The compact conjugation formula therefore holds on the factor itself, including the sign and the permutation interchanging the two root colours. This identifies the current action before taking the quotient of consecutive filtration pieces.

## The two real structures in the transfer

[Coset](verification/Coset.txt) verifies four definitional identities. The canonical form, the corrected current-and-stress flag and the compact involution on the actual simple affine factor agree with the three objects in the local induction. On the target the partition-basis real structure is precisely the one used to compare the plane form to the original pairing. The two implications are identified for the same successor index.

The auxiliary factor is a universal vacuum representation at a real level strictly below $-2$. The ordinary flag on this separate factor has graded unitarity by the unconditional below-critical theorem. The argument for this auxiliary representation does not provide the rank estimate needed at the boundary level of the simple factor.

## Two uses of the same spectrum

[Transport](verification/Transport.txt) identifies the graded piece, induced current action and lowest singular space by definitional equality. For the first factor at $m=t+1$ we use the rank bound only for steps $r=p+1$. The vacuum step is handled separately by the induction. The bound applies at every integral degree and every complex charge. The positivity proof obtains a label from a nonzero singular class, so no charge quantization hypothesis enters the theorem.

The second use involves every $r$, including zero. At degree $d$ and charge $-2N$, transversality separates the singular space from the sum of the Cartan ideal image, the other degrees and the image of $h_0+2N$. With the rank bound this gives separating duals, hence the invariant count. The Koszul embedding bounds the rank of the leading cohomology in bidegree $(2r,0)$ by the rank of the diagonal current invariants in $\operatorname{gr}_r L_k\otimes L_1$. The comparison uses cardinal rank, so an infinite invariant space cannot satisfy a finite bound by convention. The Gordon coefficient and the Virasoro character then supply the dimension comparison in the Hodge argument. The target uses the same real structure that fixes real Virasoro words.

## Detection, strictness and the two clauses of the spectrum

Let $m=t+1$. The slice targets the Virasoro algebra at **index $t$**. The coset giving the final answer is at **index $m$**. In particular the detection calculation uses $t=0$ when the Atlas parameter is $5$. In [Spectrum](verification/Spectrum.txt) the slice theorem sends every component of a vector of the maximal affine ideal to the maximal Virasoro ideal. Composing with the Virasoro symbol maps therefore annihilates this whole ideal. The evaluation functional detects the leading symbol at the Drinfeld–Sokolov point and proves that it descends to the simple quotient.

For a fixed conformal weight $H$, let $L_H$ denote the simple affine weight space, $S_{r,H}$ the degree-$r$ model image and $P_m$ the affine boundary product. The inequalities used in [the strict map](../output/VOA/Examples/TwoSeriesStrictEndpoint.lean) are
$$
 \dim L_H\ \le\ [z^H]P_m\ \le\
 \sum_{r=0}^H\dim S_{r,H}\ \le\
 \sum_{r=0}^H\dim (\operatorname{gr}_r L)_H\ \le\ \dim L_H .
$$
The first comparison comes from the Li filtration and the arc estimate. The second is the model character bound. The third follows from surjectivity on homogeneous images, and the last from the filtration. Equality forces injectivity on each piece in range. Further pieces vanish, and independence of the degree subspaces gives injectivity on the full symbol space. Thus the separate reverse bound on the affine character is unnecessary.

In [Membership](verification/Membership.txt), write $r=N+k$ when $N<r$. The good lift in the model ring has all tail derivatives in $J_m$. Apply the same jet lemma to every positive $k$ at weight $d-r$. The upstream reduction also handles negative $d-r$ by vanishing. The resulting inclusion in the span with all indices below $N$ and the box count bound the membership rank. The cases $N\ge r$ come from the zero-degree and empty cases of the upstream theorem. This proves the membership condition for every $r$. The model argument gives both rank and transversality. The strict map preserves degree, intertwines the current action and takes the Cartan ideal image into the corresponding image. Pullback then supplies both clauses on the actual affine quotient without using its graded unitarity.
