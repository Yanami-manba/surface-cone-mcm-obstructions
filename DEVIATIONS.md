# DEVIATIONS — where the Lean 4 development differs from `paper.tex`

"The paper" is *Sharp Local Cohen–Macaulay Obstructions and Boundary Ulrich Equivalence on Completed Section Rings* (`paper.tex`); section, theorem, lemma, corollary, remark, example, and equation numbers below refer to `paper.tex`.

This file records every place where the Lean 4 formalization (`Statement.lean`, `Challenge.lean`, `Solution.lean`, and `SurfaceConeMCM/`) differs in scope, statement formulation, or proof route from the human-readable paper, so that a specialist reader can weigh what is proved unconditionally from `Mathlib` against what is packaged in the explicit projective-geometry interface `Statement.PolarizedConePackage`.

The development declares **no custom `axiom`s** and contains **no `sorry`** outside the trusted comparator challenge template `Challenge.lean`. Every theorem in `Solution.lean` depends solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and is re-checked by both Lean 4.34.1's kernel and the independent Rust kernel `nanoda` via `leanprover/comparator` (`comparator.json`).

---

## Summary of unconditional vs. interface-relative theorems

1. **Twelve of the sixteen theorems in `Solution.lean` are proved unconditionally from `Mathlib` alone** (no geometric interface):
   - `Solution.layer_packing_identity` (Lemma 4.1(1), eq. (4.6)),
   - `Solution.fractional_part_lattice_bound` (Lemma 4.1(1), eq. (4.1)),
   - `Solution.plane_euler_minimum` (Lemma 4.1(2), eq. (4.7)),
   - `Solution.layer_and_smith_rigidity` (Lemma 4.1(3), layer vanishing & DVR Smith-exponent multiplicities),
   - `Solution.remark_4_2_counterexamples` (Remark 4.2(1)–(2), truncated Chern characters in all `m ≥ 2`),
   - `Solution.window_alignment_termination` (Lemma 3.1, termination bound `t ≤ ⌊r(α + 1 - μ_0)⌋₊`),
   - `Solution.reynolds_summand_regular_sequence` (Corollary 1.3 Veronese endpoint, Reynolds regular-sequence descent),
   - `Solution.free_module_regular_sequence` (Section 5, regular-sequence preservation on `Fin N → A`),
   - `Solution.todd_and_pushforward_rr` (Lemma 5.1, formal Todd mod `h^3` for all `m ∈ ℕ` & algebraic HRR equations (5.3)),
   - `Solution.master_defect_identity` (Section 5, `1/4` variance cancellation & master defect identity (5.5)),
   - `Solution.segre_products_and_uncovered_cones` (Corollary 6.1 & Example 6.2, product identity for all `m ≥ 2`, Hesse `Y_4 × P^1`, and quadrangle products `m = 6, 20 ≤ n ≤ 24`, including non-applicability of `arXiv:2611.41725v1` for all integers `q ≥ 1`),
   - `Solution.kummer_quadrangle_surfaces_and_gap_cones` (Section 6.2 & Example 6.3, blowup pairing, Hurwitz `K_{X_n}^2`, stratified Euler `c_2(X_n)`, `Θ(X_n) = n^3(n^2 - 10)`, `3 ∣ Θ(X_n)`, and `H_{p,b}` intersections for all `n ≥ 2`, plus `(X_10, J_10 + 4 C_10)` and `(X_14, 4 J_14 + C_14)` for all `q ≥ 1`).

2. **Four global projective-cone theorems (`Solution.sharp_local_obstruction`, `Solution.boundary_ulrich_equivalence`, `Solution.acm_replacement_band`, `Solution.ulrich_replacement_band_and_endpoints`) are proved without custom axioms over the explicit structure `Statement.PolarizedConePackage`.**

---

## Item-by-item deviations and interface audit

### D1. Classical projective-geometry interface (`Statement.PolarizedConePackage`)

As of `Mathlib v4.34.1` (commit `d13f23b7`), `Mathlib` does not formalize higher Chern characters (`ch_2`) or Hirzebruch–Riemann–Roch for coherent sheaves on smooth projective varieties, Bogomolov's discriminant inequality `Δ(G) · H^{m-2} ≥ 0` for `μ_H`-semistable torsion-free sheaves in characteristic zero, the Hodge index theorem on smooth projective surfaces, or reflexive sheaf extension across codimension-two subsets on Noetherian normal schemes. (For the same reason, the `openai/math` formalization `lean/docs/195.md` of OpenAI (2026) verified only the ring-theoretic properties of a candidate completed surface cone and left the numerical obstruction and small-CM nonexistence outside its formal scope.)

Rather than introducing unverified global `axiom` declarations, `Statement.lean` defines a single record `PolarizedConePackage` representing a smooth connected complex projective variety `(X, H)` of dimension `m ≥ 2` and top self-intersection `d = H^m ≥ 1`. **No inequality or constraint on `I(X, H) = twoCh2_TX - (m + 1) d` is assumed anywhere in `PolarizedConePackage`.** Its fields correspond to the classical inputs proved or cited in Sections 2–5 of `paper.tex` as follows:

- `completeMCM`: faithful flatness of completion `(T_H)_{m_T} → R_H` preserves rank-`r` MCM modules (§5, opening of Proof of Theorem 1.1).
- `sectionModule`: graded section-module functor `E ↦ N(E)_{m_T}` sends rank-`r` `H`-ACM vector bundles to rank-`r` MCM `(T_H)_{m_T}`-modules (Lemma 2.1).
- `ulrichToACM`: every `H`-Ulrich vector bundle is `H`-ACM (§1 & Proof of Theorem 1.1(2), `(iii) ⇒ (ii)`).
- `alignMCM`, `latticeOf`, `hlattice_rank`: Auslander–Buchsbaum over `A = C[[x_0, …, x_m]]`, reflexive extension to `W`, and finite window alignment produce an aligned torsion-free restriction `P = E / J E` whose pushforward `F = f_* P = L' / I L'` on `D = P^m` has rank `N = r d` and admits a finite graded-layer profile `LayerProfile` after an integral twist by `I^a` (Lemmas 2.2, 3.1, and 4.1(1)).
- `hnFactors`, `hhn_ranks`, `hhn_deg`, `hhn_variance`: Harder–Narasimhan filtration of `P` on `X` in `[(λ + m + 1)/2, (λ + m + 3)/2)` (Huybrechts–Lehn, Theorem 1.6.7; Lemma 3.1), where each semistable factor `G_i` of rank `u_i ≥ 1` has pushforward integer degree `0 ≤ b_i < u_i d`, Bogomolov pairing `delta_pair = Δ(G_i) · H^{m-2} ≥ 0` (Huybrechts–Lehn, Theorems 3.4.1 & 7.3.1), Hodge-orthogonal self-intersection `z_sq_pair = Z_{G_i}^2 · H^{m-2} ≤ 0` (Hartshorne, Theorem V.1.9), and pushforward variance expansion `hhn_variance` (Lemma 5.1 & eq. (5.4)). Notice that `hhn_variance` itself is algebraically justified in `Solution.todd_and_pushforward_rr`.
- `promoteACM`, `promoteUlrich`: when `ε_lat(F) = 0` (resp. `ε_lat(F) = 0` and `deg F = 0`), Lemma 4.1(3) gives `f_* P ≃ O_D^{rd - s} ⊕ O_D(1)^s` (resp. `O_D^{rd}`) after undoing the preliminary twist (since `m(F) ∈ [0, 1)` forces untwisted `q = 0`), and local parameter regularity (`Solution.free_module_regular_sequence`) plus Auslander–Buchsbaum and the projection formula show that `P` is locally free and `H`-ACM (resp. `H`-Ulrich).
- `ulrichAligned`, `hulrich_single`: Castelnuovo–Mumford `0`-regularity (Mumford, Lecture 14) identifies `f_* U ≃ O_D^{rd}` for any `H`-Ulrich bundle `U`, which in particular forces `μ_H`-semistability of `U` (single HN factor of rank `r` with `b_deg = 0` and `epsLat = 0`; Proof of Theorem 1.1(2), `(iii) ⇒ (ii)`). From this, `Solution.boundary_ulrich_equivalence` deduces `Δ(U) · H^{m-2} = 0` and `Z_U^2 · H^{m-2} = 0` at `I(X, H) = 0` via the master defect identity rather than assuming those vanishings in `hulrich_single`.

### D2. Preliminary twist and scheme-theoretic reflexive extension in Lemma 4.1 (`SurfaceConeMCM/LatticePacking.lean`)

- In `paper.tex`, Lemma 4.1 begins with an arbitrary torsion-free sheaf `L'` trivialized off `D` and twists `L'` by `I^a` so that `I^{2a} L ⊆ L' ⊆ L` (`L = O_Z^N`), leaving `{m(F)}`, `v(F)`, and `ε_lat(F)` invariant. In `Statement.lean`, `LayerProfile` starts directly from the post-twist finite layer sequences `n j` and `c j` (`j < L`) together with eq. (4.4) (`degF = ∑ n_j`, `twoCh2 = ∑ (2 c_j + n_j)`). Invariance of `v(F)` and `ε_lat(F)` under integral twists `F ↦ F(a)` is elementary rational arithmetic; in the main proof (`§5`), `m(F) ∈ [0, 1)` for the untwisted aligned pushforward `F = f_* P`, so untwisting shifts the rigid splitting `O_D(a)^{N - s} ⊕ O_D(a + 1)^s` back to `O_D^{N - s} ⊕ O_D(1)^s` (`q = 0`).
- For Lemma 4.1(3), `Solution.layer_and_smith_rigidity` proves unconditionally:
  1. vanishing of all three defect sums (`c_j = j n_j`, `n_j = N` for `j < q`, `n_q = s`, `n_j = 0` for `j > q`), and
  2. for any finite DVR Smith exponent tuple `a : Fin N_nat → ℕ` (`a ν < L`) with `n_j = #{ν : a_ν > j}`, every exponent `a_ν` equals `q` or `q + 1`, with exact multiplicities `N - s` and `s`.
  The remaining global geometric step of Lemma 4.1(3)—height-one determination of reflexive submodules on `Z` (Stacks `0AVB`) and codimension-three singularity locus / codimension-two reflexive extension of `(C')**` on `P^m` (Stacks `0B3N`, `0EBJ`)—is not formalized on `AlgebraicGeometry.Scheme` and enters Theorem 1.1 / Corollaries 1.2–1.3 through `promoteACM` and `promoteUlrich` as noted in D1.

### D3. Truncated Chern-character and Todd polynomials (`Remark 4.2` & `Lemma 5.1`)

- `Solution.remark_4_2_counterexamples` verifies the degree-`≤ 2` Chern-character components in `ℚ[h]/(h^3)` of both counterexamples in Remark 4.2 (`0 → κ(z) → F → I_{z,D} → 0` where `ch(κ(z)) = h^m` has zero component in degrees `≤ 2` for `m ≥ 2`, and `F_0 = O(1) ⊕ I_Λ(-1)` from `0 → O(-2) → O(-1)^2 → I_Λ → 0`); non-local-freeness of `F` at `z` and of `F_0` along `Λ` is proved in the text of Remark 4.2.
- `Solution.todd_and_pushforward_rr` proves `(1 + h/2 + h^2/12)^{m+1} ≡ 1 + ((m+1)/2) h + ((m+1)(3m+2)/24) h^2 (mod h^3)` in `TruncPoly2` (`ℚ[h]/(h^3)`) for all `m ∈ ℕ` by induction on `m`, and proves universally over `ℚ` that equating the `t^{m-1}/(m-1)!` and `t^{m-2}/(m-2)!` Riemann–Roch expressions yields `b = μ(G) - (λ + m + 1)/2` and `v = -I(X,H)/(12d) - D_G`. Identifying `h / (1 - e^{-h}) ≡ 1 + h/2 + h^2/12 (mod h^3)` is a three-term rational Taylor calculation stated directly in `paper.tex`.

### D4. Rational vs. real window parameter in Lemma 3.1 (`SurfaceConeMCM/WindowAlignment.lean`)

In `paper.tex`, Lemma 3.1 states window alignment for an arbitrary real number `α ∈ ℝ`. In `Statement.WindowAlignmentTerminationProp`, `α` and the slope sequences `μ, μmax : ℕ → ℚ` are typed in `ℚ`, which matches all applications in `paper.tex` (`α = (λ + m + 1)/2 ∈ ℚ` since `λ = (K_X · H^{m-1})/H^m ∈ ℚ`). The sheaf-theoretic elementary-modification exact sequence `0 → G(H) → P' → P_0 → 0` and `(S_2)` preservation are proved in §3 of `paper.tex`, while `Solution.window_alignment_termination` proves the exact termination bound `∃ t ≤ ⌊r(α + 1 - μ_0)⌋₊, α ≤ μ t ∧ μmax t < α + 1`.

### D5. Submodule formulation of regular sequences (`SurfaceConeMCM/CommutativeAlgebra.lean`)

`Statement.IsMRegularSequence` formalizes Matsumura's textbook definition directly via prefix submodules `(x_0, …, x_{i-1}) M = Ideal.span {r | r ∈ xs.take i} • ⊤`: `(x_0, …, x_{n-1}) M ≠ M` and `x_i • m ∈ (x_0, …, x_{i-1}) M ⇒ m ∈ (x_0, …, x_{i-1}) M`. `Solution.reynolds_summand_regular_sequence` proves regular-sequence descent for any commutative `R`-algebra `S` admitting an `R`-linear retraction `ρ : S →ₗ[R] R` of `algebraMap R S`, and `Solution.free_module_regular_sequence` proves preservation on `Fin N → A` (`N ≥ 1`), without constructing formal power-series rings `C[[z_0, z_1, z_2]]` in Lean.

### D6. Right-endpoint examples in Corollary 1.3 (`SurfaceConeMCM/MainTheorems.lean`)

`Solution.ulrich_replacement_band_and_endpoints` proves the full replacement equivalence on `0 ≤ -I(X, H) < 12(d - 1)/(rd)` (`d ≥ 2`), including the discrete integer-degree bound `b_i(u_i d - b_i)/(r u_i d^2) ≥ (d - 1)/(r d^2)` for `1 ≤ b_i ≤ u_i d - 1`, and verifies for `(P^2, O(2), r=1)` and `(Q_m, O(1), r=1)` (`m ≥ 3`) both `-I = 12(d - 1)/d` and the integer non-divisibility `2 ∤ ((K_X + (m+1)H) · H^{m-1}) / 2`. That `Pic(P^2) = ℤ ℓ` and `Pic(Q_m) = ℤ H` (`m ≥ 3`, via Nagata's UFD lemma) is proved in §5 of `paper.tex`.

### D7. Segre products and complete-quadrangle Kummer surfaces (`SurfaceConeMCM/Examples.lean`)

- `Solution.segre_products_and_uncovered_cones` proves the general product identity `I(Y × P^{m-2}, H) = 3(σ(Y) - (m-1)^2 d_Y)` for every `m ≥ 2` and arbitrary rational `(d_Y, σ_Y)`, and proves for Hesse `Y_4 × P^1` and complete-quadrangle products `X_n × P^4` (`20 ≤ n ≤ 24`) that `I > 0`, `¬(σ_{X,H} > 2d)`, and `¬ PriorAC2611Applies d σ_{X,H} λ_{X,H}` (quantified over **all** integers `q ≥ 1`).
- `Solution.kummer_quadrangle_surfaces_and_gap_cones` formalizes the Minkowski-signature `(1, -1, -1, -1, -1)` intersection form `bl4Dot` on `ℤ^5 = Pic(Bl_4 P^2)` and proves for **all** integers `n ≥ 2` and **all** `p, b ∈ ℤ` the Hurwitz pullback class, `J_n^2 = n^3`, `J_n · C_n = 2n^3`, `C_n^2 = 0`, `K_{X_n}^2 = 5(n-2)^2 n^3`, `c_2(X_n) = 2n^5 - 10n^4 + 15n^3`, `Θ(X_n) = n^3(n^2 - 10)`, `3 ∣ Θ(X_n)`, `H_{p,b}^2 = (p^2 + 4pb)n^3`, and `K_{X_n} · H_{p,b} = (n-2)(3p + 2b)n^3`, together with the explicit gap bounds and `∀ q ≥ 1` exclusion of `arXiv:2611.41725v1` on `(X_10, J_10 + 4 C_10)` and `(X_14, 4 J_14 + C_14)`. Smoothness of `X_n` via strict-henselization Kummer charts, global generation of `J_n` and `C_n`, and Nakai–Moishezon ampleness of `H_{p,b}` are proved in §6.2 of `paper.tex`.
