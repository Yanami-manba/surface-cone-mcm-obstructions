# Local Cohen–Macaulay Obstructions, Boundary Ulrich Bundles, and Quantitative Cohomological Deficiency on Surface Cones

Preprint source, concise expert summary, and auxiliary exact-arithmetic verifier.

## Main Results

Let $X$ be a smooth integral complex projective surface and let $H$ be an ample globally generated Cartier divisor on $X$. Write $h = H^2$, $\Theta = K_X^2 - 2c_2(X) = 3\sigma(X)$, $\lambda = K_X H / h$, and $\delta = (\Theta - 3h)/24$. Let $R_H$ be the completed local ring at the vertex of the full section ring $T_H = \bigoplus_{n \ge 0} H^0(X, \mathcal{O}_X(nH))$ (without assuming degree-one generation).

1. **Sharp Local Obstruction & Boundary Ulrich Equivalence (Theorem 1.1):** Any nonzero finitely generated maximal Cohen–Macaulay (MCM) $R_H$-module (with no grading or algebraization hypothesis) forces the sharp bound $\Theta \le 3h$, resolving the factor-of-two gap between the graded ($\Theta \le 3h$) and arbitrary-local ($\Theta \le 6h$) obstructions noted in Anghel (`arXiv:2610.30027v1`, §12(1)). When $\Theta = 3h$, existence of a rank-$r$ MCM module over $R_H$ is equivalent, separately for each $r \ge 1$, to existence of a rank-$r$ $H$-Ulrich vector bundle $\mathcal{U}$ on $X$ (automatically $\mu_H$-semistable with $\Delta(\mathcal{U}) = 0$ and $c_1(\mathcal{U})/r \equiv (K_X + 3H)/2$).
2. **Positive-Surplus Replacement Bands (Corollaries 5.1–5.2):** On $0 \le 3h - \Theta < 24/r$, rank-$r$ local MCM existence is equivalent to rank-$r$ $H$-ACM vector-bundle existence. For $h \ge 2$ on $0 \le 3h - \Theta < 12(h-1)/(rh)$, it is equivalent to rank-$r$ $H$-Ulrich existence, and $(\mathbf{P}^2, \mathcal{O}(2), r=1)$ shows that the right endpoint cannot uniformly be included.
3. **Quantitative Cohomological Deficiency (Theorem 1.2, Proposition 6.4, Corollary 7.1):** For every nonzero finitely generated reflexive $R_H$-module $M$ of rank $r$, the deficiency $\operatorname{def}(M) = \dim_{\mathbf{C}} H^2_{\mathfrak{m}}(M)$ satisfies
   - $\operatorname{def}(M) \ge \max\{0, \lceil r\delta \rceil\}$ whenever $\lambda < 5$ (removing the numerical proportionality hypothesis $K_X \equiv 4H$ of Liang Chen, `arXiv:2609.24142v1`, and retaining explicit nonnegative Harder–Narasimhan, Bogomolov, and orthogonal Hodge defects);
   - $\operatorname{def}(M) \ge \max\{0, \lceil r(\delta - 2) \rceil\}$ at the boundary $\lambda = 5$;
   - $\operatorname{def}(M) \ge \max\{0, \lceil dr(\Theta - 3d^2 h)/24 \rceil\}$ via Veronese restriction of scalars whenever $5d > \lambda$ (subtracting $2dr$ inside the ceiling when $5d = \lambda$).
4. **Explicit Examples & Counterexamples (Section 8):** Complete-quadrangle Kummer-cover surfaces $X_n$ give explicit nonproportional examples in $\lambda < 5$ (e.g., $X_7$ with $H = J_7 + 2C_7$, $\lambda = 35/9$, $\operatorname{def}(M) \ge \lceil 343r/2 \rceil$) and at $\lambda = 5$ ($\operatorname{def}(M) \ge 341r$); a smooth degree-$13$ hypersurface in $\mathbf{P}^3$ shows why unconditional two-section tail domination fails for $\lambda \ge 5$.

## Repository Contents

- `main.tex` — Complete self-contained English manuscript (PDF compiled automatically by GitHub Actions and attached to Releases).
- `expert_summary.tex` — Concise summary highlighting the main theorems, proof engines, and key referee verification checkpoints.
- `verify.py` — Zero-dependency Python 3 script (exact `int` / `fractions.Fraction`) verifying the integer lattice-packing identities, Euler minima, Riemann–Roch/variance identities, Kummer-cover invariant tables, Veronese bounds, and hypersurface tail counts.
- `.zenodo.json` — Metadata for Zenodo archival and DOI minting.

## Reproducing the Arithmetic Checks

```bash
python3 verify.py
```

Expected final line: `VERIFIED_OK`. Note that `verify.py` certifies finite arithmetic identities and numerical examples only; all geometric and universal-rank statements are proved in `main.tex`.

## Building the PDF Locally

```bash
pdflatex main.tex && pdflatex main.tex
pdflatex expert_summary.tex && pdflatex expert_summary.tex
```

## Roadmap

- **`v1.0.0`**: Preprint source, compiled PDFs, and exact Python arithmetic verifier (Zenodo archival release).
- **`v1.1.0` (planned)**: Lean 4 kernel formalization of the algebraic/combinatorial proof engine (fractional-part lattice packing, Euler nonnegativity, master defect identity, replacement bands, two-section Koszul recursions, and explicit numerical examples) with explicit geometric-input interfaces.

## License

- Manuscript text (`main.tex`, `expert_summary.tex`, and compiled PDFs): **CC BY 4.0**.
- Auxiliary verification scripts (`verify.py`): **MIT License**.
