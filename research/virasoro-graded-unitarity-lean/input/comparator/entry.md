# 28. Graded unitarity of (2,q) Virasoro minimal VOAs (corrected parity)

[Main comparison table](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-28) · [Review record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/a-grade-review-2026-09-29.md)

Stable problem ID: 28. Reviewed 2026-09-29. **Well-posedness: Repaired. Precision: A. Open status: Supported open.**

Current significance reviewed 2026-10-08; [full review](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/full-current-significance-review-2026-10-08.md#problem-28).

**Specified proposition.** For every odd integer \(q\geq5\), let \(V_q=L(c_q,0)\) be the simple Virasoro vacuum VOA with \(c_q=13-12/q-3q\), vacuum \(\Omega\), and conformal vector \(T=L_{-2}\Omega\). Give all states internal degree \(d=0\), and let \(\rho\) be the unique antilinear VOA automorphism fixing \(\Omega,T\), so \(\rho^2=1\). For integers \(p\geq0\) set
\[
G_pV_q=\operatorname{span}_{\mathbb C}\{L_{-2-n_1}\cdots L_{-2-n_r}\Omega:\ n_i\in\mathbb Z_{\geq0},\ 0\leq r\leq p\},
\]
and put \(G_p=0\) for \(p<0\). This is the filtration on the even \(R\)-parity sector; the odd sector is zero. For \(V_{q,h}=\ker(L_0-h)\), define
\[
B_h(a,b)=\langle Y(a,i/2)Y(\rho b,-i/2)\rangle,\qquad a,b\in V_{q,h},
\]
using the normalized vacuum two-point function \(\langle\Omega\rangle=1\) and its rational continuation to these distinct positions. Prove that \(B_h\) restricts nondegenerately to every \(G_pV_q\cap V_{q,h}\). Then set
\[
W_{p,h}=(G_pV_q\cap V_{q,h})\cap(G_{p-1}V_q\cap V_{q,h})^{\perp_{B_h}},\qquad
\sigma|_{W_{p,h}}=(-1)^p.
\]
Prove that the Hermitian form \(H_h(a,b)=B_h(a,\sigma b)\) is positive definite for every integer \(h\geq0\). This uses the parity convention of Eq. (2.10) and the forms of Eqs. (2.30),(2.33) in the source; it expressly corrects the inconsistent exponent printed in Definition 2.2(i).

**Precision A.** All algebraic objects, integer indices, conjugation, parity, filtration, vacuum normalization, orthogonal splitting, and positivity quantifiers are fixed. Filtration nondegeneracy is part of the conclusion, so construction of \(\sigma\) does not assume what must be proved. The replacement repairs a contradictory parity exponent in the formerly imported definition; it specifies graded positivity, not ordinary Virasoro unitarity.

**Scope: corrected candidate formulation / subproblem.** The displayed parity-corrected graded-positivity statement in a family with a known AD correspondence. The literal imported source definition is inconsistent, as demonstrated below; no author-issued erratum is asserted.

**Existing baseline.** As of 2026-10-08, necessary central-charge restrictions and the physical AD correspondence support the expected positivity, but they do not prove nondegeneracy and positivity at every weight for the prescribed filtration. Arabi Ardehali–Beem–Lemos–Rastelli explicitly distinguish determinant restrictions from positivity of every state. Beem–Garner's preservation theorem starts with graded-unitary input, and Jiang's index proposal uses physical unitarity and checks examples. Neither supplies the missing all-q algebraic sufficiency theorem. No general proof or counterexample to the repaired proposition was located. [Arabi Ardehali–Beem–Lemos–Rastelli, v2, §3.3 after Eq. (3.22)](https://arxiv.org/html/2507.23781v2), [Beem–Garner, Introduction and Theorem 4.1](https://arxiv.org/html/2509.10364v1), [Jiang, Introduction, Eq. (5)](https://arxiv.org/html/2603.29829v1)

**Pure theoretical physics: Tier 3, upper.** Proves the specific manifestation of four-dimensional unitarity in the chiral algebras of the known AD series. The fixed filtration and positivity conclusion give focused new control; no new SCFT classification or general graded-unitarity principle follows.

**Mathematics: Tier 3, upper.** Establishes all-weight filtration nondegeneracy and positivity for an explicit Virasoro family. The infinite range of q does not itself yield a universal criterion for graded-unitary VOAs.

**Cross-field contribution.** Describes how four-dimensional unitarity is encoded in a two-dimensional VOA that is ordinarily nonunitary.

**Limits.** Does not count as a new classification of SCFTs. Determinant signs do not replace positivity of all eigenvalues, and known BRST/Lagrangian results do not automatically cover this family.

**Plausible range and confidence.** Physics: Tier 3 lower–upper, medium. Mathematics: Tier 3 upper–Tier 2 lower, medium.

## Well-posedness and open-status check

**WELL-POSEDNESS CHECK — REPAIRABLE; A after the displayed repair.** A serious defect lies in the definition imported by reference. [Arabi Ardehali–Beem–Lemos–Rastelli, v2, 21 April 2026](https://arxiv.org/html/2507.23781v2), Definition 2.2(i), prints \(s=(-1)^{h+d/2}\), whereas its earlier Eq. (2.10) defines \(s=(-1)^{2h+d}\). This discrepancy is present in both the HTML and the PDF text. With the intended \(d=0\), the former exponent conflicts with the requirement \(\rho^2=s\).

The inconsistency is concrete. An antilinear VOA automorphism fixing \(T\) fixes its real Virasoro descendants, hence squares to one on \(\partial T=L_{-3}\Omega\). The printed parity instead acts by minus one there because \(h=3\). This descendant is nonzero: \(L_1L_{-3}\Omega=4L_{-2}\Omega\), and \(T\neq0\) since \(c_q\neq0\). Thus the literal imported definition cannot be satisfied. This is a source-normalization defect, not a counterexample to the intended positivity conjecture.

The replacement explicitly uses Eq. (2.10), fixes \(d=0\), specifies the unique real conjugation, and supplies the parity-sector convention missing from the original filtration formula. Nondegeneracy is required before defining the orthogonal pieces; consequently positivity is not built into their definition. The vacuum normalization removes a possible overall-sign ambiguity. For example it gives \(H(T,T)=-c_q/2>0\), consistent with the intended convention.

**OPEN CHECK — repaired statement supported-open as of 2026-09-29; literal erroneous version refuted above.** [Beem–Garner, Introduction and Theorem 4.1](https://arxiv.org/html/2509.10364v1), published in [Journal of Algebra on 15 July 2026](https://doi.org/10.1016/j.jalgebra.2026.03.022), explicitly distinguish necessary Virasoro restrictions from existence of the complete structure. Their preservation theorem has graded-unitary input and does not automatically identify the prescribed filtration on this non-Lagrangian AD family. [Jiang, 31 March 2026](https://arxiv.org/html/2603.29829v1) derives an index proposal from physical unitarity and tests examples; it is not a universal algebraic proof of the required filtration restrictions and positivity.

Fresh searches included “graded unitarity Virasoro proof positivity 2026”, “graded unitarity minimal models 2026”, and checks of the original and follow-up papers. No all-\(q\), all-weight sufficiency proof or counterexample to the repaired statement was located. This is a bounded literature-search conclusion, not a certification that no counterexamples exist.

**Scope/significance impact.** Retain the subproblem label and existing ratings for the repaired intended proposition. Do not assign those ratings to the contradictory literal definition, or credit a positivity proof with a new classification of four-dimensional SCFTs.
