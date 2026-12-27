# Real static output-feedback stabilizability at the critical dimension

### Two- and three-channel classifications and even channel pairs

**Haibo Lu** · Shanghai Institute of Technology, Shanghai, China · 27 December 2026

[Read the paper (PDF, 38 pages)](paper.pdf) · [LaTeX source](article/manuscript/main.tex) · [Source archive](article-source.zip) · [Checksums](SHA256SUMS)

**Published preprint:** [Zenodo DOI 10.5281/zenodo.25679786](https://doi.org/10.5281/zenodo.25679786) · [Hexagon 2612.09199v1](https://hexagonmath.org/2612.09199v1)

**Main result.** We classify density of real static-output-feedback stabilizability at the critical dimension whenever the smaller channel count is at most three, and prove failure of density whenever both channel counts are even. Every negative case has a robust instability obstruction that holds for all real gains, however large.

## The original problem

Consider a real continuous-time linear plant with $p$ inputs, $m$ outputs and $n=mp$ states:

$$
\dot{x}=Ax+Bu,\qquad y=Cx,\qquad u=Ky.
$$

Here $A\in\mathbb{R}^{n\times n}$, $B\in\mathbb{R}^{n\times p}$, $C\in\mathbb{R}^{m\times n}$ and $K\in\mathbb{R}^{p\times m}$. The closed-loop state matrix is $A+BKC$. Its spectral abscissa is

$$
\alpha(L)=\max_{\lambda\in\sigma(L)}\mathrm{Re}\lambda .
$$

A plant is stabilizable by real static output feedback if some constant real gain makes $\alpha(A+BKC)\lt 0$. Write

$$
\mathcal{P}_{m,p}=\mathbb{R}^{n\times n}\times\mathbb{R}^{n\times p}\times\mathbb{R}^{m\times n},
$$

$$
\mathcal{S}_{m,p}=\lbrace (A,B,C)\in\mathcal{P}_{m,p}:\exists K\in\mathbb{R}^{p\times m},\ \alpha(A+BKC)\lt 0\rbrace .
$$

[Eremenko's problem](https://www.math.purdue.edu/~eremenko/uns1.html) asks for which input/output counts this open set is **dense** in the Euclidean plant space. The dimension $n=mp$ is critical because the number of scalar gain parameters equals the number of coefficients of a monic characteristic polynomial of degree $n$. Complex generic pole assignment has a classical enumerative answer, but real stabilization is different: failure to assign some polynomial need not rule out assignment of a stable one.

## Main theorem (Theorem 1.1)

Put $s=\min(m,p)$, $q=\max(m,p)$, and $n=mp$.

**Positive cases.** If $s=1$, or $s=2$ and $q+1$ is a power of two, there exists a single dense open subset $G\subset\mathcal{P}_{m,p}$ such that

$$
\begin{gathered}
\forall(A,B,C)\in G,\quad
\forall h(t)\in\mathbb{R}[t]\text{ monic of degree }n,\\
\exists K\in\mathbb{R}^{p\times m}:
\quad \det(tI_n-A-BKC)=h(t).
\end{gathered}
$$

In particular, $\mathcal{S}_{m,p}$ is dense. These positive cases are classical.

**Negative cases.** Suppose $s=3$, or both $m$ and $p$ are even, or $s=2$ with $q+1$ not a power of two. Then

$$
\begin{gathered}
\forall M\gt 0,\quad \exists\,U\subset\mathcal{P}_{m,p}\text{ nonempty and open}:\\
\forall(A,B,C)\in U,\quad
\forall K\in\mathbb{R}^{p\times m},\qquad \alpha(A+BKC)\gt M.
\end{gathered}
$$

Thus $\mathcal{S}_{m,p}$ is not dense. The obstruction persists on an open neighborhood and has an arbitrarily prescribed positive instability margin. It does not restrict the norm of the feedback gain.

| Channel counts (up to transposition) | Density of stabilizable plants |
| --- | --- |
| One channel on either side | Yes |
| Smaller count 2; larger count plus 1 is a power of 2 | Yes |
| Smaller count 2; larger count plus 1 is not a power of 2 | No |
| Smaller count 3 (all larger counts at least 3) | No |
| Both counts even | No |

The case of three inputs and four outputs (or the reverse) therefore belongs to an entire negative family, rather than being an isolated dimension-twelve example. The remaining classification problem concerns pairs with both counts at least four and at least one odd.

## What is new relative to previous results?

The paper explicitly distinguishes the established positive cases and earlier counterexamples from the additional negative families (and their transposes):

$$
\begin{gathered}
(2,p),\qquad p\ge9,\ p\text{ odd},\ p+1\text{ not a power of two},\\
(3,p),\qquad p\ge5,\\
(2a,2b),\qquad a,b\ge3.
\end{gathered}
$$

This gives the complete two-channel and three-channel classifications and the both-even obstruction. The result addresses density of real **stabilizability**, not merely non-surjectivity of the real pole-placement map.

## How the proof works

The generic complex pole-placement degree is the Plücker degree of the Grassmannian:

$$
d(m,p)=(mp)!\frac{\prod_{i=0}^{m-1}i!}{\prod_{i=0}^{m-1}(p+i)!}.
$$

Its oddness gives the classical positive cases. For the negative cases, the key is to construct polynomial determinant maps on real Grassmannians. For a polynomial matrix $V(z)$ and each real full-rank frame $X$ representing an $m$-plane in $\mathbb{R}^{m+p}$, the proof achieves an exclusion of the form

$$
\det(V(z)X)\notin\mathbb{R} z^n .
$$

The excluded line includes the zero polynomial. Consequently the compactified proof controls real gain subspaces approaching the boundary, not only finite gains. The state-space realization and compactness argument yield a robust eigenvalue bound; translating the state matrix supplies the prescribed instability margin.

The constructions use alternating-determinant descent for two channels, a realification and quotient-bundle dimension argument for even counts, and four-point cofactor/moment identities or a near-reflection perturbation for three channels. In the latter, both finite and reciprocal charts are needed to control roots escaping to infinity.

![Figure 1 of the paper: proof roadmap showing determinant exclusions, Grassmannian realization and the instability conclusion](figures/proof-roadmap.png)

## Research background

- A. Eremenko, [problem note on stabilization by static output feedback](https://www.math.purdue.edu/~eremenko/dvi/gpolep.pdf).
- R. W. Brockett and C. I. Byrnes, [Multivariable Nyquist criteria, root loci, and pole placement: a geometric viewpoint](https://doi.org/10.1109/TAC.1981.1102571).
- C. I. Byrnes and B. D. O. Anderson, [Output feedback and generic stabilizability](https://doi.org/10.1137/0322024).
- A. Eremenko and A. Gabrielov, [Pole placement by static output feedback for generic linear systems](https://doi.org/10.1137/S0363012901391913).
- A. Ferudun, [Open sets of linear systems with critical dimension that are not stabilizable by static output feedback](https://doi.org/10.5281/zenodo.23127063).
- Z. Hao, [Failure of static output feedback stabilization in dimension twelve with three inputs and four outputs](https://arxiv.org/abs/2612.25952).

The paper gives the precise prior-result comparison and references, including the classical parity criterion and the other earlier special cases.

## Reproduce the manuscript

The archived source contains the complete LaTeX article, bibliography, both vector diagrams, exact rational construction parameters (Appendix B), and a three-pass build script. No external artwork or data are necessary.

On a machine with the TeX Live packages specified in [the source build guide](article/README.md):

~~~sh
sha256sum -c SHA256SUMS
cd article
sha256sum -c checks/SOURCE.sha256
sh build.sh
~~~

The reference TeX Live 2025 build produces the exact published PDF in `article/build/main.pdf`. The frozen manuscript was independently rebuilt byte for byte. The accompanying [checksums](SHA256SUMS) apply to the released files; different TeX/font versions can change PDF bytes even when the source is unchanged.

## Citation and license

Haibo Lu (2026). *Real static output-feedback stabilizability at the critical dimension: Two- and three-channel classifications and even channel pairs.*

The manuscript, LaTeX source and original scholarly figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper includes its AI use disclosure.
