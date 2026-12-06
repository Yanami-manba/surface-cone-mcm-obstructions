# Sharp Local Cohen–Macaulay Obstructions and Boundary Ulrich Equivalence on Completed Section Rings

This repository contains the LaTeX source (`main.tex`), a one-page mathematical summary (`expert_summary.tex`), and an exact-arithmetic standard-library Python check script (`verify.py`) for the preprint:

> **Sharp Local Cohen–Macaulay Obstructions and Boundary Ulrich Equivalence on Completed Section Rings**

## Main Results

Let $X$ be a smooth connected complex projective variety of dimension $m \ge 2$, and let $H$ be an ample globally generated Cartier divisor on $X$. Write $T_H = \bigoplus_{n \ge 0} H^0(X, \mathcal{O}_X(nH))$ (not assumed generated in degree one), $R_H = \widehat{(T_H)_{\mathfrak{m}_T}}$, $d = H^m$, and $I(X, H) = (K_X^2 - 2c_2(X)) \cdot H^{m-2} - (m+1)H^m$.

1. **Sharp local obstruction (`Theorem 1.1(1)`)**: The existence of any nonzero finitely generated maximal Cohen–Macaulay (MCM) module over $R_H$ (or $(T_H)_{\mathfrak{m}_T}$), with no grading, algebraization, or canonical-slope hypothesis, forces $I(X, H) \le 0$ (for surfaces $m = 2$, $\sigma(X) \le H^2$). This resolves the sharp-local-obstruction questions in Questions 1 and 5 in Section 12 of C. Anghel's survey (`arXiv:2610.30027v1`) and complements the combined signature–slope lim Cohen–Macaulay obstructions of C. Anghel and F. Chindea (`arXiv:2611.41725v1`).
2. **Boundary Ulrich equivalence (`Theorem 1.1(2)`)**: When $I(X, H) = 0$, for each fixed rank $r \ge 1$, rank-$r$ MCM existence over $R_H$, rank-$r$ MCM existence over $(T_H)_{\mathfrak{m}_T}$, and rank-$r$ $H$-Ulrich vector-bundle existence on $X$ are equivalent.
3. **Positive-surplus replacement bands (`Corollaries 1.2–1.3`)**: On $0 \le -I(X, H) < 24/r$ and $0 \le -I(X, H) < 12(d-1)/(rd)$ ($d \ge 2$), rank-$r$ local MCM existence is equivalent to rank-$r$ $H$-ACM and $H$-Ulrich vector-bundle existence, respectively.
4. **Applications (`Section 6`)**: Settles small Cohen–Macaulay nonexistence on Segre products $Y \times \mathbf{P}^{m-2}$ whenever $\sigma(Y) > (m-1)^2 H_Y^2$ (including the Hesse threefold $Y_4 \times \mathbf{P}^1$ and complete-quadrangle products for $m \ge 6$) and on explicit smooth complete-quadrangle Kummer surfaces with $H^2 < \sigma(X) < 2H^2$ and $5 < K_X \cdot H / H^2 \le 6$.

## Files

- `main.tex` — Self-contained LaTeX manuscript.
- `expert_summary.tex` — Concise 1-page summary of the main theorems and proof mechanism.
- `verify.py` — Auxiliary standard-library Python 3 script checking the finite integer packing identities, Riemann–Roch expansions, endpoint counterexamples, and Kummer/product invariants.
- `.github/workflows/build-pdf.yml` — Automated `pdflatex` compilation and `verify.py` check.
