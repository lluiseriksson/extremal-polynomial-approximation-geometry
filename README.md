# Exact Extremal Polynomial & Approximation Geometry: Chebyshev–Lobatto Markov Deficits, All-Order $L^2$ Nikolskii–Markov Laws, Tridiagonal-Inverse $L^2$ Markov Gram Matrices, Non-Asymptotic Schmidt–Markov Spectral Sandwiches, and Ultraspherical Turán Geometry

[![Verify Extremal Polynomial Approximation Geometry](https://github.com/lluiseriksson/extremal-polynomial-approximation-geometry/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/extremal-polynomial-approximation-geometry/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Licenses:** Manuscript `CC-BY-4.0`, Code & Lean 4 formalization `MIT`

## Main Results

1. **Theorem 2.1 (Chebyshev–Lobatto Markov–Duffin–Schaeffer Deficit & Quantitative Stability):** Establishes the exact Rolle-sign nonnegative deficit identity $M T_n^{(k)}(x) \mp P^{(k)}(x) = \sum_{j=0}^n |\ell_j^{(k)}(x)|(M \mp (-1)^j P(x_j)) \ge 0$ ($x_j = \cos(j\pi/n)$, $M = \max_j |P(x_j)|$) for all $k \in \{0,\dots,n\}$ and $x \ge 1$ ($x > 1$ for $k=0$), simultaneously certifying Chebyshev exterior growth, the boundary/exterior regime ($|x| \ge 1$) of V. A. Markov's derivative law and Duffin–Schaeffer's discrete-extrema refinement, exact equality rigidity ($P = \pm M T_n$), and the $k=1$ quantitative boundary stability floor $n^2 M \mp P'(1) \ge \frac{1}{2}\sum_{j=0}^n (M \mp (-1)^j P(x_j))$ via the exact trigonometric identity $\sum_{j=1}^{n-1}\frac{1}{1-\cos(j\pi/n)} = \frac{n^2-1}{3}$.
2. **Theorem 3.1 (All-Order $L^2([-1,1])$ Nikolskii–Markov Law & Reproducing-Kernel Deficit):** Proves the exact closed-form telescoping law $\mathcal{N}_{n,r} = \sup_{\deg P \le n} \|P^{(r)}\|_{L^\infty([-1,1])}^2 / \|P\|_{L^2([-1,1])}^2 = \frac{1}{2(2r+1)}\bigl[\frac{(n+r+1)!}{2^r r! (n-r)!}\bigr]^2$ for all $0 \le r \le n$, driven by $(n+r+1)^2 - (n-r)^2 = (2r+1)(2n+1)$, together with its exact nonnegative interior reproducing-kernel deficit $\mathcal{N}_{n,r} - K_{n,r}(x,x) \ge 0$ on $[-1, 1]$.
3. **Theorem 4.1 (Green Structure, Tridiagonal Inverses, Traces & Determinants of Legendre and Chebyshev $L^2$ Markov Matrices):** Proves that both the Legendre $L^2([-1,1])$ Markov Gram matrix $H^{(n)}$ and the Chebyshev $L^2_w$ Markov Gram matrix $G^{(n)}$ split into parity Green matrices with explicit closed-form tridiagonal inverses, exact traces $\Tr(H^{(n)}) = \frac{n(n+1)^2(n+2)}{4}$ and $\Tr(G^{(n)}) = \frac{n^2(n+1)^2}{2}$, exact determinants $\det(H^{(n)}) = (2n+1)((2n-1)!!)^2$ and $\det(G^{(n)}) = 2^{2n-1}(n!)^2$, and exact telescoping inverse trace $\Tr((H^{(n)})^{-1}) = \frac{2}{3} - \frac{2n}{4n^2-1}$ ($n \ge 2$; $\frac{1}{3}$ at $n=1$).
4. **Theorem 5.1 (Non-Asymptotic Schmidt–Markov & Chebyshev $L^2_w$ Spectral Sandwiches):** Proves exact parity-invariant closed-form lower (Rayleigh) and upper (Frobenius) bounds for Schmidt's $L^2([-1,1])$ Markov constant $M_2^2(n)$ bracketing $\lim_{n\to\infty} M_2^2(n)/n^4 = 1/\pi^2$ inside $[\frac{1}{10}, \frac{\sqrt{6}}{24}]$ (within $1.31\%$, relative half-width $1.02\%$, exact equality at $n=1,2$), together with the Chebyshev $L^2_w$ sandwich bracketing $\liminf_{n\to\infty} M_w^2(n)/n^4 \le \limsup_{n\to\infty} M_w^2(n)/n^4$ inside $[\frac{2}{9}, \frac{\sqrt{5}}{10}]$ ($\pm 0.31\%$), strict parity-block dominance for all $n \ge 2$, and the unconditional weight-amplification law $\liminf_{n\to\infty} M_w^2(n)/M_2^2(n) \ge \frac{8\sqrt{6}}{9} > 2$.
5. **Theorem 6.1 (Ultraspherical Turán Boundary Universality, Normalized-$U_n$ Extremality & Shifted-Index Chebyshev Laws):** Proves the $n$-independent boundary slope law $\lim_{x\to\pm 1}\Delta_n^{(\lambda)}(x)/(1-x^2) = \frac{1}{2\lambda+1}$ and exact weighted integral for all $\lambda > 0$, the exact normalized-$U_n$ identity $\Delta_n^{(1)}(x) = \frac{1-\tilde{U}_n(x)^2}{n(n+2)} \in [0, \frac{1}{n(n+2)}]$, and the $n$-independent shifted-index Chebyshev identities $T_n^2 - T_{n-m}T_{n+m} = (1-x^2)U_{m-1}^2$ and $U_n^2 - U_{n-m}U_{n+m} = U_{m-1}^2$.

## Independent Machine Verification

- **Standalone Zero-Mathlib Lean 4.36.0** (`lean/ExtremalPolynomialGeometry.lean`, `lean/AuditAxioms.lean`): `26/26` substantive exact `Int`/`Nat`-scaled algebraic, explicit all-9-entry $3\times 3$ Green-matrix tridiagonal-inverse, Chebyshev Pell-and-addition shifted Turán, and 16 direct structural list/$\mathbb{N}$-inductive certificates (18 including the two Chebyshev Pell-addition inductions), `-DwarningAsError=true`, `0 sorry`, core axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **AST-Audited Zero-Float SymPy Suite** (`scripts/verify_extremal_polynomial_geometry.py`, `tests/test_extremal_polynomial_geometry.py`): `ZERO_FLOAT_AST_CLEAN`, `6/6` pytest checks verifying Chebyshev–Lobatto Lagrange deficits and weights, all-order $L^2$ Nikolskii–Markov integrals, direct $H^{(n)}/G^{(n)}$ integrals and tridiagonal inverses, Schmidt–Markov spectral sandwiches, and Gegenbauer/Chebyshev Turán identities.

```bash
# Lean 4.36.0 build & axiom audit
cd lean && lake build ExtremalPolynomialGeometry && lake env lean -DwarningAsError=true AuditAxioms.lean

# Zero-float SymPy & pytest suite
pytest -v tests/test_extremal_polynomial_geometry.py
```
