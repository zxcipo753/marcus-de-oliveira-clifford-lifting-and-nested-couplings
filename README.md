# Clifford Obstructions to Orthogonal Squared-Minor Lifting and Nested Plücker Couplings for the Marcus–de Oliveira Conjecture

**Authors:** Peiwei Wu, Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)

## Overview

This repository contains the LaTeX source, compiled PDF, and standalone exact symbolic/rational verification suite for our preprint on the squared-minor polytope hierarchy and determinantal convexity for the Marcus–de Oliveira conjecture (Marcus 1973, de Oliveira 1982).

### Main Results

1. **Exact Failure of Orthogonal Squared-Minor Lifting for All $n \ge 5$:**
   Using a real Clifford-algebra Bessel inequality for pairwise anticommuting minor operators, we prove that the five-term cyclic second-minor functional $L(U) = \sum_{m \in \mathbb{Z}/5} |\det U[\{m-1,m+1\},\{m-2,m+2\}]|^2$ satisfies $\max_{O \in O(n)} L(O) = 1$ for every $n \ge 5$, whereas the explicit unitary circulant $V_5 = F_5 \operatorname{diag}(1, \omega, \omega^2, \omega^2, \omega) F_5^*$ ($\omega = e^{2\pi i/3}$) achieves $L(V_5) = L^{\mathrm{t}}(V_5) = 27/25 > 1$. Together with Dongzhe Zheng's October 2026 order-four lifting theorem, this establishes $\operatorname{conv} v(O(n)) = \operatorname{conv} v(U(n))$ if and only if $n \le 4$, resolving the order-five question left open by Lluis Eriksson (December 8, 2026). We further prove $L(U) = L^{\mathrm{t}}(U)$ on $U(5)$, classify all maximizing complex circulants ($27/25$ sharp), show all $U(n)$ ($n \ge 5$) and $5 \times 5$ contractions share a common maximum $M$, and establish the strict unrestricted bound $27/25 \le M < 5/4$.
2. **Sharp Quantitative Tao $S_6$ Bounds, Equality Locus on $O(6)$, and $S_n$-Rank Obstructions:**
   For Tao's $6 \times 6$ complex Hadamard matrix $S_6$, we prove the universal identity $Z(U) + D(U) = 5$ on $U(6)$ and the sharp real-orthogonal bounds $1 \le Z(O) \le 5 \iff 0 \le D(O) \le 4$ on $O(6)$ (whereas $Z(S_6) = 0, D(S_6) = 5$). We characterize the equality locus $Z(O) = 1$ algebraically as a rank-two condition on a signed alternating $10 \times 10$ matrix of the 45 selected second minors, exhibit a smooth 8-dimensional transverse stratum containing full-support orthogonal matrices, prove singularity at signed transpositions, and prove $L^2(S_n)$ representation-theoretic rank obstructions ($\ge 2/\sqrt{3}$ at $n=6$, $\ge 1/(3\sqrt{5})$ at $n=5$) against single determinant support directions.
3. **Unconditional All-$n$ Marcus–de Oliveira Theorem for Multiplicities $(r, s, 1)$:**
   Via a nested Plücker coupling lemma and rank-one affine interpolation, we prove unconditionally that the Marcus–de Oliveira conjecture holds in every dimension $n \ge 3$ whenever one normal matrix has eigenvalue multiplicities $(r, s, 1)$ and the other is arbitrary normal, with a single spectrum-independent distribution on eigenvalue assignments. In particular, this settles every order-five case where either matrix has at most three distinct eigenvalues (including $(2,2,1)$). We also give clean finite Shitov eliminations yielding unconditional all-$n$ containment for two generalized circles and (using Zheng's order-four base) for at most four eigenvalues off a generalized circle.
4. **Static Determinantal Thinning for Three Eigenspaces and an Open Set in $U(6)$:**
   For arbitrary multiplicity triples $(r,s,t)$, we characterize universal spectrum-independent weights as independent $x$-thinning of a static coloring (equivalently fair $x = 1/2$ thinning and sign-moment matching $\mathbb{E}\prod_{i \in S} \lambda_{c(i)} = \det(\Pi_R - \Pi_P)_{S,S}$), compute the exact affine hull dimension, connect the problem to Russell Lyons's disjoint-coupling Question 10.1 (IHÉS 2003), prove static thinning for coordinates meeting at most two eigenspaces and for arbitrary-multiplicity $3 \times 3$ block mixing, exhibit a rational $1/12$ obstruction to preserving common eigendirections in three-branch coordinate conditioning, and construct explicit strictly positive weights on all 90 colorings for a Pauli–Fourier $6 \times 6$ unitary, proving feasibility on a nonempty open subset of $U(6)$.
5. **Variational Support Hessian and Order-Three Local-Maxima Classification:**
   We derive the exact Riemannian Hessian at every rank on $U(n)$ and $O(n)$, prove that generically every local maximum of $\sum_{i,j} W_{ij}|U_{ij}|^2$ on both $U(3)$ and $O(3)$ is monomial/signed-permutation, exhibit an explicit order-three determinant saddle defeating every two-row/two-column curvature, the Laplacian, and every pivot disk, and prove local-maxima rigidity for two-eigenvalue spectra in all orders.

## Repository Contents

- `main.tex`: Complete LaTeX source of the preprint.
- `main.pdf`: Compiled 33-page preprint (built with Tectonic, zero warnings).
- `verification/verify_all.py`: Standalone exact symbolic/rational verification script (Python 3 standard library + SymPy only; zero `assert` statements; verified byte-identical under `python3 -I -B` and `python3 -O -I -B`).
- `verification/verification_summary.json`: Output of `verification/verify_all.py`.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`: Structured bibliographic and licensing metadata.

## Reproducing the Verification and PDF

```bash
python3 -I -B verification/verify_all.py
tectonic main.tex
```

## Author Contributions and Use of AI

Peiwei Wu and Qian Peng conceived the research program, posed the problems, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
