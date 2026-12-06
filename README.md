# Sharp Local Cohen–Macaulay Obstructions and Boundary Ulrich Equivalence on Completed Section Rings

Let $X$ be a smooth connected complex projective variety of dimension $m \ge 2$, let $H$ be an ample globally generated Cartier divisor on $X$, and let $R_H = \widehat{(T_H)_{\mathfrak{m}_T}}$ be the completed vertex ring of $T_H = \bigoplus_{n \ge 0} H^0(X, \mathcal{O}_X(nH))$ (not assumed generated in degree one), with $d = H^m$ and $I(X, H) = (K_X^2 - 2c_2(X)) \cdot H^{m-2} - (m + 1)H^m$.

We prove that the existence of any nonzero finitely generated maximal Cohen–Macaulay (MCM) module over $R_H$ (or $(T_H)_{\mathfrak{m}_T}$), with no grading, algebraization, or canonical-slope hypothesis, forces the sharp inequality $I(X, H) \le 0$ (for surfaces $m = 2$, $\sigma(X) \le H^2$). This resolves the sharp-local-obstruction questions in Questions 1 and 5 in Section 12 of C. Anghel's survey (`arXiv:2610.30027v1`) and complements the combined signature–slope lim Cohen–Macaulay obstructions of C. Anghel and F. Chindea (`arXiv:2611.41725v1`). At $I(X, H) = 0$, rank-$r$ MCM existence over $R_H$, rank-$r$ MCM existence over $(T_H)_{\mathfrak{m}_T}$, and rank-$r$ $H$-Ulrich vector-bundle existence on $X$ are equivalent for each $r \ge 1$; on the positive-surplus bands $0 \le -I(X, H) < 24/r$ and $0 \le -I(X, H) < 12(d - 1)/(rd)$ ($d \ge 2$), rank-$r$ local MCM existence is equivalent to rank-$r$ $H$-ACM and $H$-Ulrich vector-bundle existence, respectively.

This repository holds the LaTeX paper (`paper.tex`), a one-page summary (`expert_summary.tex`), an auxiliary Python check script (`verify.py`), and a machine-checked **Lean 4** formalization in the [Palomar](https://palomar-registry.org/) `Statement` / `Challenge` / `Solution` verification layout.

## Paper

- **`paper.tex`** (compiled in CI to `paper.pdf`): Full self-contained manuscript, including Section 7 (*Formalization in Lean 4*).
- **`expert_summary.tex`** (compiled in CI to `expert_summary.pdf`): Concise one-page summary of the main theorems, proof mechanism, uncovered examples, and Lean 4 scope.

## Lean 4 formalization

**1. Read the statements.** [`Statement.lean`](Statement.lean) states all sixteen headline definitions and theorems importing `Mathlib` alone; [`Solution.lean`](Solution.lean) proves every declaration of [`Challenge.lean`](Challenge.lean) from the modules in [`SurfaceConeMCM/`](SurfaceConeMCM/). Twelve of the sixteen theorems—covering the exact fractional-part divisor-lattice identity and evenness (sharpening `OAI.SmallCM.Arithmetic.layer_square_le` in `openai/math`), the $\mathbf{P}^2$ Riemann–Roch quadratic minimum, finite-layer defect vanishing and DVR Smith-exponent multiplicities, the Remark 4.2 truncated Chern-character identities, elementary-transform window termination on $\mu_{\min}(t)<\alpha$, Reynolds and free-module regular-sequence transfers, formal Todd/Riemann–Roch and the master defect identity, and the Segre product and complete-quadrangle Kummer intersection, Euler, and $\forall\,q\ge 1$ exclusion formulas—are proved unconditionally from `Mathlib`. Because `Mathlib v4.34.1` does not yet formalize higher Chern characters/Hirzebruch–Riemann–Roch on smooth projective varieties, Bogomolov's inequality, the surface Hodge index theorem, or codimension-two reflexive extension on schemes, the main obstruction, module/bundle existence equivalences, numerical boundary defect vanishings, and endpoint arithmetic of Theorem 1.1 and Corollaries 1.2–1.3 are proved without custom axioms over the explicit classical-geometry record `Statement.PolarizedConePackage` (which includes the preliminary lattice twist $a\in\mathbf{Z}$ and assumes no bound on $I(X, H)$). [`DEVIATIONS.md`](DEVIATIONS.md) itemizes every place where the Lean development differs in scope or formulation from `paper.tex`.

**2. Check the proofs.** With [`elan`](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

`lake build` prints `sorry` warnings from `Challenge.lean` alone (which states the sixteen theorems with placeholder proofs for external comparison). `scripts/PrintAxioms.lean` names no axiom other than `propext`, `Classical.choice`, and `Quot.sound`.

The full dual-kernel Palomar check run in CI (`.github/workflows/build-pdf.yml`, Linux) executes:

```bash
bash .github/scripts/comparator-check.sh
```

which compares `Solution` against `Challenge` via `leanprover/comparator` + `lean4export` inside `landrun` and replays the exported proofs in the independent Rust kernel `nanoda`.

**Versions:** Lean `4.34.1` (`leanprover/lean4:v4.34.1`); Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (tag `v4.34.1`), with dependency pins in [`lake-manifest.json`](lake-manifest.json).

## How the files follow the paper

| Paper section / result | Lean file | Main declarations |
|---|---|---|
| §2 & §5: regular-sequence transfers (Reynolds invariant subring & finite free modules) | [`SurfaceConeMCM/CommutativeAlgebra.lean`](SurfaceConeMCM/CommutativeAlgebra.lean) | `IsMRegularSequence`, `Solution.reynolds_summand_regular_sequence`, `Solution.free_module_regular_sequence` |
| §3, Lemma 3.1: finite alignment to a prescribed unit window | [`SurfaceConeMCM/WindowAlignment.lean`](SurfaceConeMCM/WindowAlignment.lean) | `WindowAlignmentTerminationProp`, `Solution.window_alignment_termination` |
| §4, Lemma 4.1(1)–(3) & Remark 4.2: fractional-part lattice identity, $\mathbf{P}^2$ Euler minimum, layer/Smith multiplicities, truncated Chern characters | [`SurfaceConeMCM/LatticePacking.lean`](SurfaceConeMCM/LatticePacking.lean) | `LayerProfile`, `Solution.layer_packing_identity`, `Solution.fractional_part_lattice_bound`, `Solution.plane_euler_minimum`, `Solution.layer_and_smith_rigidity`, `Solution.remark_4_2_counterexamples` |
| §5, Lemma 5.1 & eqs. (5.4)–(5.5): formal Todd mod $h^3$, per-factor RR algebra, $1/4$ variance cancellation, master defect identity | [`SurfaceConeMCM/PushforwardRR.lean`](SurfaceConeMCM/PushforwardRR.lean) | `TruncPoly2`, `Solution.todd_and_pushforward_rr`, `Solution.master_defect_identity` |
| §1 & §5, Theorem 1.1 & Corollaries 1.2–1.3: sharp local obstruction, boundary Ulrich equivalence, ACM & Ulrich bands, endpoint arithmetic | [`SurfaceConeMCM/MainTheorems.lean`](SurfaceConeMCM/MainTheorems.lean) | `PolarizedConePackage`, `cone_master_identity`, `Solution.sharp_local_obstruction`, `Solution.boundary_ulrich_equivalence`, `Solution.acm_replacement_band`, `Solution.ulrich_replacement_band_and_endpoints` |
| §6, Corollary 6.1 & Examples 6.2–6.3: Segre product identity, Hesse $Y_4\times\mathbf{P}^1$, quadrangle products, Kummer intersection/Euler formulas, $5<\lambda\le 6$ gap bounds | [`SurfaceConeMCM/Examples.lean`](SurfaceConeMCM/Examples.lean) | `PriorAC2611Applies`, `bl4Dot`, `Solution.segre_products_and_uncovered_cones`, `Solution.kummer_quadrangle_surfaces_and_gap_cones` |
