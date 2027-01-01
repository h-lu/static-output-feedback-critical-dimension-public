# A classification of generic stabilizability by real static output feedback at the critical dimension

[![Lean official verification](https://github.com/h-lu/static-output-feedback-critical-dimension-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/static-output-feedback-critical-dimension-public/actions/runs/52292832245)

**Formalization scope:** All three frozen V2 principal results passed official verification. This does not claim independent checking of every auxiliary or appendix statement. [official run](https://github.com/h-lu/static-output-feedback-critical-dimension-public/actions/runs/52292832245).

**Haibo Lu** · Shanghai Institute of Technology · 28 December 2026

[Read the complete paper (PDF, 56 pages)](paper.pdf) · [LaTeX source](article/manuscript/main.tex) · [Source archive with build script](article-source.zip) · [Exact manuscript source](article-source.tar.gz) · [Checksums](SHA256SUMS)

**Published complete preprint:** [Zenodo DOI 10.5281/zenodo.25698264 (version 2.0)](https://doi.org/10.5281/zenodo.25698264) · [Hexagon 2612.09199v2](https://hexagonmath.org/2612.09199v2).

**Complete classification.** At the critical dimension, stabilizability by real static output feedback is dense **if and only if** the Grassmannian Plücker degree is odd. Every even-degree pair admits an open set of plants for which *every* real constant feedback gain leaves a pole to the right of any prescribed positive real margin.

This integrated December 28 version extends and incorporates the [December 27 partial classification](https://github.com/h-lu/static-output-feedback-critical-dimension-public/tree/6c3d94ecd9fd3074e88f536f73673cdd730b368d), previously published at [Zenodo DOI 10.5281/zenodo.25679786](https://doi.org/10.5281/zenodo.25679786) and [Hexagon 2612.09199v1](https://hexagonmath.org/2612.09199v1).

## Lean formalization



All three frozen principal results of the complete V2 have been formally proved and independently checked locally by LeanChecker, Con-Ron and NanoDa. The proofs preserve the full quantifiers and exact types, use only the three standard axioms, and contain no proof placeholders. Of 269 active supporting statements, 223 were individually checked; the remaining 46 are alternative-proof and appendix statements that the principal results do not depend on. This is complete principal-theorem formalization, not individual proof of every auxiliary statement. The [official protected CI report](https://github.com/h-lu/static-output-feedback-critical-dimension-public/actions/runs/52292832245) passed on proof commit [`9eb2f99`](https://github.com/h-lu/static-output-feedback-critical-dimension-public/commit/9eb2f9908868534452e2956db11c7da438eb440d): all three principal statements were accepted by the default Lean kernel and the independent Con-Ron and NanoDa checkers, with no errors or warnings. Palomar registration is not yet complete.

[Formalization project and scope](formalization/README.md) · [Solution.lean](formalization/Solution.lean) · [Comparator targets](formalization/comparator.json) · [License scope](LICENSE-SCOPE.md).

## The problem and its significance

Consider real continuous-time linear plants with $p$ inputs, $m$ outputs, and $n=mp$ states:

$$
\dot x=Ax+Bu,\qquad y=Cx,\qquad u=Ky.
$$

Here $A\in\mathbb{R}^{n\times n}$, $B\in\mathbb{R}^{n\times p}$, $C\in\mathbb{R}^{m\times n}$, and $K\in\mathbb{R}^{p\times m}$. Let

$$
\begin{aligned}
\alpha(L)&=\max_{\lambda\in\sigma(L)}\mathrm{Re}(\lambda),\\
\mathcal P_{m,p}&=\mathbb{R}^{n\times n}\times\mathbb{R}^{n\times p}\times\mathbb{R}^{m\times n},\\
S_{m,p}&=\lbrace(A,B,C)\in\mathcal P_{m,p}:\exists K,\ \alpha(A+BKC)\lt 0\rbrace.
\end{aligned}
$$

[Eremenko's problem](https://www.math.purdue.edu/~eremenko/dvi/gpolep.pdf) asks when this set is dense in the real plant space. The dimension $n=mp$ is critical because the number of feedback-gain entries equals the number of free coefficients in a monic characteristic polynomial of degree $n$. Brockett and Byrnes gave the classical complex pole-assignment degree; over the reals failure of pole assignment does not alone establish failure of stabilization. Ferudun's [Problem 6.1](https://doi.org/10.5281/zenodo.23127063) asks whether density is exactly determined by the parity of this degree. The paper answers that question affirmatively for all positive integer channel counts.

## Main theorem (Theorem 1.1)

Define the Plücker degree of the complex Grassmannian $\mathrm{Gr}(m,\mathbb C^{m+p})$:

$$
d(m,p)=(mp)!\prod_{i=0}^{m-1}\frac{i!}{(p+i)!}.
$$

Then

$$
\boxed{\overline{S_{m,p}}=\mathcal P_{m,p}\quad\Longleftrightarrow\quad d(m,p)\text{ is odd}.}
$$

Equivalently, with $s=\min(m,p)$ and $q=\max(m,p)$:

| Channel counts (up to exchange) | Are stabilizable plants dense? |
|---|---|
| $s=1$ | Yes |
| $s=2$, $q=2^j-1$ for an integer $j\ge 2$ | Yes |
| All other pairs | No |

**Odd degree: universal real pole assignment on a single dense open set.** There is a dense open set $G\subset\mathcal P_{m,p}$ such that

$$
\begin{gathered}
\forall(A,B,C)\in G,\quad
\forall h(t)\in\mathbb R[t]\text{ monic of degree }n,\\
\exists K\in\mathbb R^{p\times m}:\qquad
\det(tI_n-A-BKC)=h(t).
\end{gathered}
$$

These positive cases are classical.

**Even degree: robust failure of stabilization, with arbitrary margin.**

$$
\begin{gathered}
\forall M\gt 0,\quad
\exists\ \mathcal U\subset\mathcal P_{m,p}\text{ nonempty and open}:\\
\forall(A,B,C)\in\mathcal U,\quad
\forall K\in\mathbb R^{p\times m},\qquad
\alpha(A+BKC)\gt M.
\end{gathered}
$$

Thus the negative result covers every real constant gain, with no norm bound. The open set may depend on $M$. Stable open sets also exist; the classification is about density, not whether any plant at all can be stabilized.

For example, $(m,p)=(3,4)$ gives $n=12$ and is part of a complete negative family; $(2,7)$ is positive; $(5,6)$ is negative despite its odd sum of channel counts. The theorem concerns $n=mp$, not arbitrary state dimensions, dynamic controllers, or time-varying gains.

## Grassmannian consequence (Corollary 1.2)

Given a real polynomial matrix $V(t)$ of size $m\times(m+p)$ with maximal minors of greatest common divisor one and maximum degree $n$, put

$$
F_X(t)=\det(V(t)X),\qquad X\in\mathbb{R}^{(m+p)\times m},\quad \mathrm{rank}(X)=m.
$$

If the Plücker degree is odd, every such $V$ with no real base point realizes every nonzero real polynomial of degree at most $n$ up to nonzero scale. If it is even, there is such a $V$ with **no complex base point** for which

$$
F_X(t)\notin\mathbb R t^n\qquad\text{for every real full-rank frame }X.
$$

This settles both real and complex base-point versions of Eremenko's polynomial-matrix criterion. The excluded line contains zero, which is essential for controlling sequences of gains escaping to the boundary of the compactified gain chart.

## How the complete proof works

1. The classical parity criterion gives the positive cases. The plant-level negative assertion reduces to the determinant exclusion above.
2. For two channels, alternating-determinant descent reduces the problem to polynomials in a squared variable. For two even counts, realification and an incidence dimension count control the largest complex subspace of a real plane.
3. For the other higher-channel residue pairs, a dilation on the double cover $u=t-t^{-1}$ reduces the problem to two adjacent determinants, differing in one row. Reflection, normalized exterior identities, a moving dilation center, two vanishing moments and a further coefficient at infinity yield contradictions via positive-weight sums of squares. This is the new step completing previously unresolved residue families.
4. For three channels with the larger count congruent to three modulo four, finite and reciprocal charts control roots escaping to infinity; the paper gives the detailed divisibility and root-separation argument (Figure 1).
5. A compactness and state-space realization argument translates the determinant exclusion into the robust instability margin for every gain. Appendix A gives rational witnesses and open boxes for the even-degree cases.

![Figure 1 of the complete paper: finite and reciprocal equations for Proposition 16.1](figures/proof-roadmap.png)

Table 1 of the paper assigns a proof to every channel pair. The integrated manuscript presents the prior partial results and the missing high-channel families together, with a self-contained proof.

## Research background

- A. Eremenko, [Stabilizability by static output feedback](https://www.math.purdue.edu/~eremenko/dvi/gpolep.pdf) and [open-problem list](https://www.math.purdue.edu/~eremenko/uns1.html).
- R. W. Brockett and C. I. Byrnes, [Multivariable Nyquist criteria, root loci, and pole placement](https://doi.org/10.1109/TAC.1981.1102571).
- C. I. Byrnes and B. D. O. Anderson, [Output feedback and generic stabilizability](https://doi.org/10.1137/0322024).
- J. Rosenthal and F. Sottile, [Some remarks on real and complex output feedback](https://doi.org/10.1016/S0167-6911(97)00122-9), Conjecture 2.5.
- A. Eremenko and A. Gabrielov, [Pole placement by static output feedback for generic linear systems](https://doi.org/10.1137/S0363012901391913).
- A. Ferudun, [Open sets of linear systems with n = mp that are not stabilizable by static output feedback](https://doi.org/10.5281/zenodo.23127063), Problem 6.1.
- Z. Hao, [Failure of static output feedback stabilization in dimension twelve with three inputs and four outputs](https://arxiv.org/abs/2612.25952).

The paper distinguishes the classical positive cases, the previous negative examples and families, the earlier partial classification, and the new complete classification.

## Reproduce the manuscript

The source contains the complete article, bibliography, TikZ figure, classification table and rational construction parameters. The [build guide](article/README.md) describes the LaTeX environment.

~~~sh
sha256sum -c SHA256SUMS
cd article
sha256sum -c checks/SOURCE.sha256
sh build.sh
~~~

The final manuscript was independently reviewed and its source and PDF checked. The reference PDF is in `paper.pdf`; different TeX and font versions may affect byte reproducibility.

## Citation and license

Haibo Lu (2026). *A classification of generic stabilizability by real static output feedback at the critical dimension*. Complete integrated version, 28 December 2026.

The manuscript, LaTeX source and original scholarly figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper includes its AI use disclosure.
