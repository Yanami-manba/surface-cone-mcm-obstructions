/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Definitions and Main Theorem Statements (`Statement.lean`)

This file states the definitions and headline theorems of:
  *Sharp Local Cohen–Macaulay Obstructions and Boundary Ulrich Equivalence on Completed Section Rings*,
importing `Mathlib` alone so that a reader can audit every statement independently of the proof files
in `SurfaceConeMCM/`. All proofs are assembled in `Solution.lean`.
-/

namespace Statement

universe u v

/-! ## 1. Divisor-lattice layer profiles and invariants (Paper, §4, Lemma 4.1 & Remark 4.2) -/

/-- Finite graded-layer numerical data of a punctured-trivial lattice inclusion
`I^L O_Z^N ⊆ L' ⊆ O_Z^N` along an effective Cartier divisor `D ≃ P^m` with conormal bundle `O_D(1)`:
`n j = rk_{O_D}(C_j)` and `c j = deg_{O_D}(C_j)` satisfy `0 ≤ n j ≤ N` and `j * n j ≤ c j`. -/
structure LayerProfile where
  N : ℤ
  hN : 0 < N
  L : ℕ
  n : ℕ → ℤ
  c : ℕ → ℤ
  hn_nonneg : ∀ j < L, 0 ≤ n j
  hn_le : ∀ j < L, n j ≤ N
  hc_ge : ∀ j < L, (j : ℤ) * n j ≤ c j

namespace LayerProfile

/-- First Chern degree `deg F = ∑_{j < L} n_j` (Paper, eq. (4.4)). -/
def degF (P : LayerProfile) : ℤ :=
  ∑ j ∈ Finset.range P.L, P.n j

/-- Twice the second Chern character Pairing `2 ch_2(F) · h^{m-2} = ∑_{j < L} (2 c_j + n_j)` (eq. (4.4)). -/
def twoCh2 (P : LayerProfile) : ℤ :=
  ∑ j ∈ Finset.range P.L, (2 * P.c j + P.n j)

/-- Normalized slope `m(F) = (deg F) / N` on `P^m`. -/
def mF (P : LayerProfile) : ℚ :=
  (P.degF : ℚ) / (P.N : ℚ)

/-- Normalized Chern variance `v(F) = (2 ch_2(F) · h^{m-2}) / N - m(F)^2`. -/
def vF (P : LayerProfile) : ℚ :=
  (P.twoCh2 : ℚ) / (P.N : ℚ) - P.mF ^ 2

/-- Fractional-part lattice defect `ε_lat(F) = v(F) - {m(F)}(1 - {m(F)})` (Paper, §4). -/
def epsLat (P : LayerProfile) : ℚ :=
  P.vF - Int.fract P.mF * (1 - Int.fract P.mF)

/-- Integral part `q = ⌊m(F)⌋`. -/
def qFloor (P : LayerProfile) : ℤ :=
  Int.floor P.mF

/-- Euclidean remainder `s = deg F - N q ∈ {0, …, N - 1}`. -/
def sRem (P : LayerProfile) : ℤ :=
  P.degF - P.N * P.qFloor

/-- Integer packing defect sum on the right-hand side of Paper, eq. (4.6). -/
def packingRHS (P : LayerProfile) : ℤ :=
  2 * ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j)
    + 2 * ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
        (P.qFloor - (j : ℤ)) * (P.N - P.n j)
    + 2 * ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
        ((j : ℤ) - P.qFloor) * P.n j

end LayerProfile

/-- Twisted Euler characteristic polynomial `χ(P^2, F(t))` on `D = P^2` (Paper, eq. (4.7)). -/
def planeEuler (N : ℤ) (mF vF : ℚ) (t : ℤ) : ℚ :=
  (N : ℚ) * (1 + (3 / 2 : ℚ) * (mF + (t : ℚ)) + (vF + mF ^ 2) / 2
    + mF * (t : ℚ) + (t : ℚ) ^ 2 / 2)

/-- Layer profile attached to DVR Smith exponents `a : Fin N_nat → ℕ` bounded by `L`
with minimal layer degrees `c_j = j n_j` (Paper, proof of Lemma 4.1(3)). -/
def smithLayerProfile (N_nat : ℕ) (hN : 0 < N_nat) (L : ℕ)
    (a : Fin N_nat → ℕ) : LayerProfile where
  N := (N_nat : ℤ)
  hN := Int.natCast_pos.mpr hN
  L := L
  n := fun j => ((Finset.univ.filter (fun ν : Fin N_nat => j < a ν)).card : ℤ)
  c := fun j => (j : ℤ) * ((Finset.univ.filter (fun ν : Fin N_nat => j < a ν)).card : ℤ)
  hn_nonneg := fun _ _ => Nat.cast_nonneg _
  hn_le := fun j _ => by
    have hcard :
        (Finset.univ.filter (fun ν : Fin N_nat => j < a ν)).card ≤ N_nat := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N_nat))
        (fun ν : Fin N_nat => j < a ν)
    exact_mod_cast hcard
  hc_ge := fun _ _ => le_rfl

/-- Exact integer divisor-lattice packing identity (Paper, Lemma 4.1(1), eq. (4.6)). -/
def LayerPackingIdentityProp : Prop :=
  ∀ P : LayerProfile, (P.N : ℚ) * P.epsLat = (P.packingRHS : ℚ)

/-- Fractional-part variance lower bound and evenness of `N ε_lat(F)` (Paper, Lemma 4.1(1)). -/
def FractionalPartLatticeBoundProp : Prop :=
  ∀ P : LayerProfile,
    0 ≤ P.epsLat ∧
    Int.fract P.mF * (1 - Int.fract P.mF) ≤ P.vF ∧
    ∃ k : ℕ, (P.N : ℚ) * P.epsLat = 2 * (k : ℚ)

/-- Twisted Euler characteristic nonnegativity and exact minimum on `P^2` (Paper, Lemma 4.1(2)). -/
def PlaneEulerMinProp : Prop :=
  ∀ P : LayerProfile,
    (∀ t : ℤ, (P.N : ℚ) * P.epsLat / 2 ≤ planeEuler P.N P.mF P.vF t ∧
      0 ≤ planeEuler P.N P.mF P.vF t) ∧
    planeEuler P.N P.mF P.vF (-P.qFloor - 2) = (P.N : ℚ) * P.epsLat / 2

/-- Vanishing of layer defects and two-adjacent Smith-exponent rigidity when `ε_lat(F) = 0`
(Paper, Lemma 4.1(3)). -/
def LayerAndSmithRigidityProp : Prop :=
  (∀ P : LayerProfile, P.epsLat = 0 →
    (∀ j < P.L, P.c j = (j : ℤ) * P.n j) ∧
    (∀ j < P.L, (j : ℤ) < P.qFloor → P.n j = P.N) ∧
    (∀ j < P.L, P.qFloor < (j : ℤ) → P.n j = 0) ∧
    (P.qFloor < (P.L : ℤ) → P.n P.qFloor.toNat = P.sRem)) ∧
  (∀ (N_nat : ℕ) (hN : 0 < N_nat) (L : ℕ) (a : Fin N_nat → ℕ),
    (∀ ν : Fin N_nat, a ν < L) →
    (smithLayerProfile N_nat hN L a).epsLat = 0 →
      let P := smithLayerProfile N_nat hN L a
      (∀ ν : Fin N_nat, (a ν : ℤ) = P.qFloor ∨ (a ν : ℤ) = P.qFloor + 1) ∧
      ((Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor)).card : ℤ) =
        (N_nat : ℤ) - P.sRem ∧
      ((Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor + 1)).card : ℤ) =
        P.sRem)

/-- Truncated degree-`≤ 2` Chern characters `ch_0 + ch_1 h + ch_2 h^2` in `ℚ[h]/(h^3)` of the two
non-locally-free counterexamples in Paper, Remark 4.2(1)–(2), in every dimension `m ≥ 2`. -/
def Remark42CounterexamplesProp : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    -- (1) Point ideal sheaf extension `0 → κ(z) → F → I_{z,D} → 0` on `P^m`:
    -- since `ch(κ(z)) = (1 - e^{-h})^m = h^m + O(h^{m+1})`, its degree-`≤ 2` truncation is
    -- `(0, 0, 1)` when `m = 2` and `(0, 0, 0)` when `m ≥ 3`, while `[F] = [O_D]` in all `m ≥ 2`:
    let ch_kz_deg2 : ℚ × ℚ × ℚ := if m = 2 then (0, 0, 1) else (0, 0, 0)
    let ch_Iz_deg2 : ℚ × ℚ × ℚ := if m = 2 then (1, 0, -1) else (1, 0, 0)
    let ch_F1 : ℚ × ℚ × ℚ :=
      (ch_kz_deg2.1 + ch_Iz_deg2.1, ch_kz_deg2.2.1 + ch_Iz_deg2.2.1, ch_kz_deg2.2.2 + ch_Iz_deg2.2.2)
    -- (2) Codimension-2 Koszul resolution `0 → O(-2) → O(-1)^2 → I_Λ → 0`, `F_0 = O(1) ⊕ I_Λ(-1)`:
    let ch_O_neg1 : ℚ × ℚ × ℚ := (1, -1, 1 / 2)
    let ch_O_neg2 : ℚ × ℚ × ℚ := (1, -2, 2)
    let ch_ILambda : ℚ × ℚ × ℚ :=
      (2 * ch_O_neg1.1 - ch_O_neg2.1,
       2 * ch_O_neg1.2.1 - ch_O_neg2.2.1,
       2 * ch_O_neg1.2.2 - ch_O_neg2.2.2)
    let ch_ILambda_twist : ℚ × ℚ × ℚ :=
      (ch_ILambda.1,
       ch_ILambda.2.1 - ch_ILambda.1,
       ch_ILambda.2.2 - ch_ILambda.2.1 + ch_ILambda.1 / 2)
    let ch_F0 : ℚ × ℚ × ℚ :=
      (1 + ch_ILambda_twist.1, 1 + ch_ILambda_twist.2.1, (1 / 2 : ℚ) + ch_ILambda_twist.2.2)
    ch_F1 = (1, 0, 0) ∧ ch_ILambda = (1, 0, -1) ∧ ch_F0 = (2, 0, 0)

/-! ## 2. Window alignment termination & commutative-algebraic regular sequences (§2, §3, §5) -/

/-- Finite termination of elementary modifications into `[α, α + 1)` in at most
`⌊r (α + 1 - μ_0)⌋₊` steps (Paper, Lemma 3.1): as long as the minimum HN slope `μmin t` lies
below `α`, the average slope `μ t` increases by at least `1 / r` while `μmax` stays `< α + 1`. -/
def WindowAlignmentTerminationProp : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (α : ℚ) (μmin μ μmax : ℕ → ℚ),
    (∀ t : ℕ, μmin t ≤ μ t ∧ μ t ≤ μmax t) →
    μmax 0 < α + 1 →
    (∀ t : ℕ, μmin t < α → μ t + 1 / (r : ℚ) ≤ μ (t + 1) ∧ μmax (t + 1) < α + 1) →
    ∃ t ≤ Nat.floor ((r : ℚ) * (α + 1 - μ 0)), α ≤ μmin t ∧ μmax t < α + 1

/-- Prefix submodule `(x_0, …, x_{i-1}) M` generated by the first `i` elements of `xs`. -/
def prefixSubmodule (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (xs : List R) (i : ℕ) : Submodule R M :=
  (Ideal.span {r : R | r ∈ xs.take i}) • (⊤ : Submodule R M)

/-- Standard textbook `M`-regular sequence condition (Matsumura, §16):
`(x_1, …, x_n) M ≠ M` and each `x_i` is a nonzerodivisor modulo `(x_1, …, x_{i-1}) M`. -/
def IsMRegularSequence (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (xs : List R) : Prop :=
  prefixSubmodule R M xs xs.length ≠ ⊤ ∧
    ∀ (i : Fin xs.length) (m : M),
      xs[i.val] • m ∈ prefixSubmodule R M xs i.val →
        m ∈ prefixSubmodule R M xs i.val

/-- Reynolds direct-summand transfer of regular sequences: if `S` is an `R`-algebra admitting an
`R`-linear retraction `ρ : S →ₗ[R] R` of `algebraMap R S`, any `S`-regular sequence in `R` is
`R`-regular (Paper, Proof of Corollary 1.3, Veronese endpoint). -/
def ReynoldsDirectSummandRegularProp : Prop :=
  ∀ (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (ρ : S →ₗ[R] R), (∀ r : R, ρ (algebraMap R S r) = r) →
    ∀ xs : List R, IsMRegularSequence R S xs → IsMRegularSequence R R xs

/-- Regularity on `A` transfers to every nonzero finite free module `Fin N → A`
(Paper, Proof of Theorem 1.1(2), local parameter regularity on `F_y = O_{D,y}^{rd}`). -/
def FreeModuleRegularSequenceProp : Prop :=
  ∀ (A : Type) [CommRing A] (N : ℕ), 0 < N →
    ∀ xs : List A, IsMRegularSequence A A xs → IsMRegularSequence A (Fin N → A) xs

/-! ## 3. Formal Todd expansion, pushforward Riemann–Roch, and master identity (§5) -/

/-- Truncated degree-`≤ 2` polynomial `(a_0, a_1, a_2)` representing `a_0 + a_1 h + a_2 h^2` mod `h^3`. -/
abbrev TruncPoly2 := ℚ × ℚ × ℚ

/-- Multiplication modulo `h^3` on `ℚ[h] / (h^3)`. -/
def truncMul2 (p q : TruncPoly2) : TruncPoly2 :=
  (p.1 * q.1,
   p.1 * q.2.1 + p.2.1 * q.1,
   p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1)

/-- Power modulo `h^3` on `ℚ[h] / (h^3)`. -/
def truncPow2 : TruncPoly2 → ℕ → TruncPoly2
  | _, 0 => (1, 0, 0)
  | p, k + 1 => truncMul2 (truncPow2 p k) p

/-- Formal Todd series mod `h^3` and universal pushforward Riemann–Roch slope/variance formulas
(Paper, Lemma 5.1, eq. (5.3)). -/
def ToddAndPushforwardRRProp : Prop :=
  -- (a) `(1 + h/2 + h^2/12)^{m+1} ≡ 1 + ((m+1)/2) h + ((m+1)(3m+2)/24) h^2 (mod h^3)` for all `m ∈ ℕ`:
  (∀ m : ℕ,
    truncPow2 (1, 1 / 2, 1 / 12) (m + 1) =
      (1, ((m : ℚ) + 1) / 2, ((m : ℚ) + 1) * (3 * (m : ℚ) + 2) / 24)) ∧
  -- (b) Universal algebraic equivalence of HRR top coefficients on `X` and `P^m` (eq. (5.3)):
  (∀ (m d K_H K2 c2 u c1_H nu_K z_sq delta_G b v : ℚ),
    d ≠ 0 → u ≠ 0 →
    let lam := K_H / d
    let mu_G := c1_H / (u * d)
    let a_G := mu_G - lam / 2
    let I_XH := (K2 - 2 * c2) - (m + 1) * d
    let D_G := delta_G / (u ^ 2 * d) - z_sq / d
    let nu_sq := a_G ^ 2 * d + z_sq + nu_K - K2 / 4
    let ch2_over_u := nu_sq / 2 - delta_G / (2 * u ^ 2)
    -- Equating `t^{m-1}/(m-1)!` and `t^{m-2}/(m-2)!` coefficients of `(1/(ud)) χ`:
    b + (m + 1) / 2 = (c1_H / u - K_H / 2) / d →
    v / 2 + (b + (m + 1) / 2) ^ 2 / 2 - (m + 1) / 24 =
      (ch2_over_u - nu_K / 2 + (K2 + c2) / 12) / d →
    b = mu_G - (lam + m + 1) / 2 ∧ v = -I_XH / (12 * d) - D_G)

/-- Weighted HN factor data over `ℚ` for the master defect identity (Paper, §5, eq. (5.5)). -/
structure WeightedFactor where
  u : ℚ
  m_i : ℚ
  D_i : ℚ

/-- Exact cancellation of the `1/4` variance loss and universal master defect identity
(Paper, Proof of Theorem 1.1, eqs. (5.4)–(5.5)). -/
def MasterDefectIdentityProp : Prop :=
  ∀ (r d I_XH v_F : ℚ) (factors : List WeightedFactor),
    r ≠ 0 → d ≠ 0 →
    (factors.map WeightedFactor.u).sum = r →
    (∀ f ∈ factors, 0 ≤ f.u ∧ 0 ≤ f.m_i ∧ f.m_i < 1) →
    let m_F := (factors.map (fun f => (f.u / r) * f.m_i)).sum
    v_F = -I_XH / (12 * d)
      - (factors.map (fun f => (f.u / r) * f.D_i)).sum
      + (factors.map (fun f => (f.u / r) * (f.m_i - m_F) ^ 2)).sum →
    let eps_lat := v_F - Int.fract m_F * (1 - Int.fract m_F)
    Int.fract m_F = m_F ∧
    -I_XH / (12 * d) =
      eps_lat + (factors.map (fun f => (f.u / r) * (f.m_i * (1 - f.m_i) + f.D_i))).sum

/-! ## 4. Projective-cone structural interface & Theorem 1.1, Corollaries 1.2–1.3 (§1, §5) -/

/-- Numerical Harder–Narasimhan factor record of an aligned torsion-free restriction `P = E / J E`
in the unit slope window `[(λ + m + 1)/2, (λ + m + 3)/2)` (Paper, §3 & §5). -/
structure AlignedHNFactor (d : ℕ) where
  /-- Positive integer rank `u_i = rk(G_i) ≥ 1`. -/
  u : ℕ
  hu_pos : 0 < u
  /-- Integer degree `b_i = deg_{P^m}(f_* G_i)` on `P^m`; window alignment gives `0 ≤ b_i < u_i d`. -/
  b_deg : ℤ
  hb_nonneg : 0 ≤ b_deg
  hb_lt : b_deg < (u : ℤ) * (d : ℤ)
  /-- Bogomolov discriminant pairing `Δ(G_i) · H^{m-2} ≥ 0` (Huybrechts–Lehn, Thms. 3.4.1 & 7.3.1). -/
  delta_pair : ℚ
  hdelta_nonneg : 0 ≤ delta_pair
  /-- Hodge-orthogonal self-intersection `Z_{G_i}^2 · H^{m-2} ≤ 0` (Hartshorne, Thm. V.1.9). -/
  z_sq_pair : ℚ
  hz_nonpos : z_sq_pair ≤ 0

namespace AlignedHNFactor

/-- Pushforward slope `m_i = b_i / (u_i d) ∈ [0, 1)` on `P^m`. -/
def slope {d : ℕ} (f : AlignedHNFactor d) : ℚ :=
  (f.b_deg : ℚ) / ((f.u : ℚ) * (d : ℚ))

/-- Combined Bogomolov and Hodge-index defect `D_{G_i} = Δ / (u_i^2 d) - Z^2 / d ≥ 0` (eq. (5.2)). -/
def defect {d : ℕ} (f : AlignedHNFactor d) : ℚ :=
  f.delta_pair / ((f.u : ℚ) ^ 2 * (d : ℚ)) - f.z_sq_pair / (d : ℚ)

end AlignedHNFactor

/-- Transparent, axiom-free structural interface packaging the classical projective-geometric
inputs on a smooth polarized complex variety `(X, H)` of dimension `m ≥ 2` and degree `d = H^m ≥ 1`
(see `DEVIATIONS.md` for the item-by-item correspondence with `paper.tex` §§2–5).
Importantly, no inequality on `I_XH` is assumed in this structure. -/
structure PolarizedConePackage where
  /-- Dimension `m = dim X ≥ 2`. -/
  m : ℕ
  hm : 2 ≤ m
  /-- Top self-intersection `d = H^m ≥ 1`. -/
  d : ℕ
  hd : 0 < d
  /-- Intersection pairing `(K_X^2 - 2 c_2(X)) · H^{m-2} ∈ ℤ`. -/
  twoCh2_TX : ℤ
  /-- Rank-`r` maximal Cohen–Macaulay modules over `R_H` (`r ≥ 1`). -/
  LocalMCM : ℕ → Type
  /-- Rank-`r` maximal Cohen–Macaulay modules over `(T_H)_{m_T}` (`r ≥ 1`). -/
  PuncturedMCM : ℕ → Type
  /-- Rank-`r` `H`-ACM vector bundles on `X` (`r ≥ 1`). -/
  ACMBundle : ℕ → Type
  /-- Rank-`r` `H`-Ulrich vector bundles on `X` (`r ≥ 1`). -/
  UlrichBundle : ℕ → Type
  /-- Aligned torsion-free restrictions `P = E / J E` of rank `r` on `X` (`r ≥ 1`). -/
  AlignedRestriction : ℕ → Type
  /-- Faithful flatness of completion `(T_H)_{m_T} → R_H` preserves rank-`r` MCM modules (§5). -/
  completeMCM : ∀ r : ℕ, 0 < r → PuncturedMCM r → LocalMCM r
  /-- Section-module functor `E ↦ N(E)_{m_T}` from `H`-ACM bundles to `(T_H)_{m_T}`-MCM modules (Lemma 2.1). -/
  sectionModule : ∀ r : ℕ, 0 < r → ACMBundle r → PuncturedMCM r
  /-- Every `H`-Ulrich bundle is `H`-ACM (§1 & §5). -/
  ulrichToACM : ∀ r : ℕ, 0 < r → UlrichBundle r → ACMBundle r
  /-- Lemmas 2.2 & 3.1 produce an aligned torsion-free restriction `P` from any rank-`r` MCM `R_H`-module. -/
  alignMCM : ∀ r : ℕ, 0 < r → LocalMCM r → AlignedRestriction r
  /-- Preliminary integer twist `a ∈ ℤ` embedding `L' ⊗ I^a ⊆ O_V^N` (Lemma 4.1(1)), shifting the
  pushforward degree by `N a = r d a` and slope by `a` while leaving `vF` and `epsLat` invariant. -/
  latticeTwist : ∀ (r : ℕ), 0 < r → AlignedRestriction r → ℤ
  /-- Post-twist divisor-lattice layer profile of `(f_* P)(a)` of rank `N = r d` on `P^m` (Lemma 2.2 & §4). -/
  latticeOf : ∀ (r : ℕ), 0 < r → AlignedRestriction r → LayerProfile
  hlattice_rank : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    (latticeOf r hr P).N = (r : ℤ) * (d : ℤ)
  /-- Harder–Narasimhan factors of `P` in the aligned unit window (Lemma 3.1 & §5). -/
  hnFactors : ∀ (r : ℕ), 0 < r → AlignedRestriction r → List (AlignedHNFactor d)
  hhn_ranks : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    ((hnFactors r hr P).map AlignedHNFactor.u).sum = r
  /-- Additivity of degree `deg((f_* P)(a)) = ∑_i b_i + r d a` across the HN filtration (§4 & §5). -/
  hhn_deg : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    (latticeOf r hr P).degF =
      ((hnFactors r hr P).map AlignedHNFactor.b_deg).sum +
        (r : ℤ) * (d : ℤ) * latticeTwist r hr P
  /-- Pushforward variance decomposition across the HN filtration centered at the untwisted mean
  slope `m(f_* P) = F.mF - a` (Lemma 5.1 & eq. (5.4), since `v(F(a)) = v(F)`). -/
  hhn_variance : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    let F := latticeOf r hr P
    let a := latticeTwist r hr P
    let fs := hnFactors r hr P
    let I_q : ℚ := (twoCh2_TX : ℚ) - ((m : ℚ) + 1) * (d : ℚ)
    F.vF = -I_q / (12 * (d : ℚ))
      - (fs.map (fun f => ((f.u : ℚ) / (r : ℚ)) * f.defect)).sum
      + (fs.map (fun f => ((f.u : ℚ) / (r : ℚ)) * (f.slope - (F.mF - (a : ℚ))) ^ 2)).sum
  /-- Adjacent-splitting rigidity + local parameter regularity promote `ε_lat(F) = 0` to `H`-ACM
  (Lemma 4.1(3) & Proof of Corollary 1.2). -/
  promoteACM : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    (latticeOf r hr P).epsLat = 0 → ACMBundle r
  /-- Trivial untwisted pushforward `ε_lat(F) = 0 ∧ ∑_i b_i = 0` (`f_* P ≃ O_{P^m}^{rd}`) promotes `P`
  to `H`-Ulrich (Lemma 4.1(3) & Proof of Theorem 1.1(2)). -/
  promoteUlrich : ∀ (r : ℕ) (hr : 0 < r) (P : AlignedRestriction r),
    (latticeOf r hr P).epsLat = 0 →
    ((hnFactors r hr P).map AlignedHNFactor.b_deg).sum = 0 →
    UlrichBundle r
  /-- Castelnuovo–Mumford `0`-regularity identifies `f_* U ≃ O_{P^m}^{rd}` for any `H`-Ulrich bundle `U`,
  giving an aligned single-factor restriction with `b_deg = 0` and `epsLat = 0` (Proof of Thm. 1.1(2), (iii)⇒(ii)). -/
  ulrichAligned : ∀ (r : ℕ), 0 < r → UlrichBundle r → AlignedRestriction r
  hulrich_single : ∀ (r : ℕ) (hr : 0 < r) (U : UlrichBundle r),
    ∃ f : AlignedHNFactor d,
      hnFactors r hr (ulrichAligned r hr U) = [f] ∧
      f.u = r ∧ f.b_deg = 0 ∧ (latticeOf r hr (ulrichAligned r hr U)).epsLat = 0

namespace PolarizedConePackage

/-- Characteristic invariant `I(X, H) = (K_X^2 - 2 c_2(X)) · H^{m-2} - (m + 1) H^m ∈ ℤ` (eq. (1.2)). -/
def I_int (C : PolarizedConePackage) : ℤ :=
  C.twoCh2_TX - ((C.m : ℤ) + 1) * (C.d : ℤ)

/-- Rational cast of `I(X, H)`. -/
def I_rat (C : PolarizedConePackage) : ℚ :=
  (C.twoCh2_TX : ℚ) - ((C.m : ℚ) + 1) * (C.d : ℚ)

end PolarizedConePackage

/-- Theorem 1.1(1): Sharp local small-CM obstruction `I(X, H) ≤ 0` over `PolarizedConePackage`
in all dimensions `m ≥ 2`, surface specialization `σ(X) ≤ H^2`, and boundary arithmetic identity
`((m + 1) - (m + 1) · 1 = 0)` for `(P^m, O_{P^m}(1))`. -/
def SharpLocalObstructionProp : Prop :=
  (∀ (C : PolarizedConePackage) (r : ℕ), 0 < r →
    (Nonempty (C.LocalMCM r) ∨ Nonempty (C.PuncturedMCM r)) → C.I_int ≤ 0) ∧
  -- Surface specialization (`m = 2`, `twoCh2_TX = 3 σ`): `σ ≤ d = H^2`:
  (∀ (C : PolarizedConePackage) (σ : ℤ) (r : ℕ), 0 < r →
    C.m = 2 → C.twoCh2_TX = 3 * σ → Nonempty (C.LocalMCM r) → σ ≤ (C.d : ℤ)) ∧
  -- Boundary arithmetic identity for `(P^m, O_{P^m}(1))` (`2 ch_2(T_{P^m}) · h^{m-2} = m + 1`, `d = 1`):
  (∀ m : ℕ, 2 ≤ m → ((m : ℤ) + 1) - ((m : ℤ) + 1) * 1 = 0)

/-- Theorem 1.1(2): Same-rank three-way equivalence at the boundary `I(X, H) = 0`, together with
vanishing of `epsLat`, untwisted pushforward degree `∑_i b_i`, and all numerical factor slopes and
Bogomolov/Hodge defect pairings. -/
def BoundaryUlrichEquivalenceProp : Prop :=
  ∀ (C : PolarizedConePackage), C.I_int = 0 → ∀ (r : ℕ) (hr : 0 < r),
    ((Nonempty (C.LocalMCM r) ↔ Nonempty (C.PuncturedMCM r)) ∧
     (Nonempty (C.LocalMCM r) ↔ Nonempty (C.UlrichBundle r))) ∧
    (∀ P : C.AlignedRestriction r,
      (C.latticeOf r hr P).epsLat = 0 ∧
      ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum = 0 ∧
      (C.latticeOf r hr P).degF = (r : ℤ) * (C.d : ℤ) * C.latticeTwist r hr P ∧
      ∀ f ∈ C.hnFactors r hr P, f.b_deg = 0 ∧ f.delta_pair = 0 ∧ f.z_sq_pair = 0) ∧
    (∀ U : C.UlrichBundle r, ∃ f : AlignedHNFactor C.d,
      C.hnFactors r hr (C.ulrichAligned r hr U) = [f] ∧
      f.delta_pair = 0 ∧ f.z_sq_pair = 0)

/-- Corollary 1.2: Positive-surplus `H`-ACM replacement band `0 ≤ -I(X, H) < 24 / r`, together with
vanishing lattice defect `epsLat = 0` and integer untwisted degree `s ∈ {0, …, r d - 1}` on aligned MCM modules. -/
def ACMReplacementBandProp : Prop :=
  ∀ (C : PolarizedConePackage) (r : ℕ) (hr : 0 < r),
    0 ≤ -C.I_rat → -C.I_rat < 24 / (r : ℚ) →
    (Nonempty (C.LocalMCM r) ↔ Nonempty (C.ACMBundle r)) ∧
    (∀ M : C.LocalMCM r,
      let P := C.alignMCM r hr M
      let s := ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum
      (C.latticeOf r hr P).epsLat = 0 ∧ 0 ≤ s ∧ s < (r : ℤ) * (C.d : ℤ))

/-- Corollary 1.3: Positive-surplus `H`-Ulrich replacement band `0 ≤ -I(X, H) < 12(d - 1)/(rd)` (`d ≥ 2`),
together with numerical right-endpoint equalities and integer non-divisibility checks for `(P^2, O(2), r=1)` (`m = 2`)
and `(Q_m, O(1), r=1)` (`m ≥ 3`). -/
def UlrichReplacementBandProp : Prop :=
  (∀ (C : PolarizedConePackage) (r : ℕ), 0 < r → 2 ≤ C.d →
    0 ≤ -C.I_rat → -C.I_rat < 12 * ((C.d : ℚ) - 1) / ((r : ℚ) * (C.d : ℚ)) →
    (Nonempty (C.LocalMCM r) ↔ Nonempty (C.UlrichBundle r))) ∧
  -- Numerical right-endpoint data used in the `m = 2` non-inclusion argument (`(P^2, O(2), r=1)`):
  -- `d = 4`, `-I = 9 = 12(d-1)/d`, and `((K_{P^2} + 3H) · H) / 2 = 3` is not divisible by `2`:
  (let d : ℚ := 4
   let neg_I : ℚ := 3 * d - (9 - 2 * 3)
   neg_I = 9 ∧ neg_I = 12 * (d - 1) / d ∧ ¬ ((2 : ℤ) ∣ ((-3 + 3 * 2) * 2 / 2))) ∧
  -- Numerical right-endpoint data used in the `m ≥ 3` non-inclusion argument (`(Q_m ⊂ P^{m+1}, O(1), r=1)`):
  -- `d = 2`, `-I = 6 = 12(d-1)/d`, and `((K_{Q_m} + (m+1)H) · H^{m-1}) / 2 = 1` is not divisible by `d = 2`:
  (∀ m : ℕ, 3 ≤ m →
    let d : ℚ := 2
    let twoCh2_Q : ℚ := ((m : ℚ) - 2) * d
    let neg_I : ℚ := ((m : ℚ) + 1) * d - twoCh2_Q
    neg_I = 6 ∧ neg_I = 12 * (d - 1) / d ∧ ¬ ((2 : ℤ) ∣ ((-(m : ℤ) + ((m : ℤ) + 1)) * 2 / 2)))

/-! ## 5. Segre products & complete-quadrangle Kummer surfaces (Paper, §6, Corollary 6.1 & Examples 6.2–6.3) -/

/-- Combined signature–slope criterion of Anghel–Chindea (`arXiv:2611.41725v1`, Thms. 1.2 & 7.5):
there exists an integer `q ≥ 1` with `(λ < 5q ∧ q^2 d < σ)` or `(λ = 5q ∧ q^2 d + 16 < σ)`. -/
def PriorAC2611Applies (d σ lam : ℚ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧
    ((lam < 5 * (q : ℚ) ∧ (q : ℚ) ^ 2 * d < σ) ∨
     (lam = 5 * (q : ℚ) ∧ (q : ℚ) ^ 2 * d + 16 < σ))

/-- Corollary 6.1 & Example 6.2: Universal Segre product formula `I(Y × P^{m-2}, H) = 3(σ(Y) - (m-1)^2 d_Y)`
for all `m ≥ 2`, together with numerical gap inequalities and `∀ q ≥ 1` exclusion of `PriorAC2611Applies`
computed from the stated surface invariants of `Y_4 × P^1` and `X_n × P^4` (`20 ≤ n ≤ 24`). -/
def SegreProductsAndUncoveredConesProp : Prop :=
  -- (a) Universal product identity in `Q[h_Y, h_P]/(h_Y^3, h_P^{m-1})` for every `m ≥ 2`:
  (∀ (m : ℕ), 2 ≤ m → ∀ (d_Y sig_Y : ℚ),
    let d_prod : ℚ := (Nat.choose m 2 : ℚ) * d_Y
    let twoCh2_Hm2 : ℚ := 3 * sig_Y + ((m : ℚ) - 1) * (Nat.choose (m - 2) 2 : ℚ) * d_Y
    let I_prod : ℚ := twoCh2_Hm2 - ((m : ℚ) + 1) * d_prod
    I_prod = 3 * (sig_Y - ((m : ℚ) - 1) ^ 2 * d_Y)) ∧
  -- (b) Hesse threefold `Y_4 × P^1` (`m = 3, n = 4`):
  (let u4 : ℚ := (4 : ℚ) ^ 9
   let d : ℚ := 21 * u4
   let I_XH : ℚ := 3 * (37 * u4 - 4 * (7 * u4))
   let sig : ℚ := d + I_XH / 3
   let lam : ℚ := (2 * (51 / 7 : ℚ) + 1) / 3
   0 < I_XH ∧ sig = 30 * u4 ∧ lam = 109 / 21 ∧ ¬ (2 * d < sig) ∧ ¬ PriorAC2611Applies d sig lam) ∧
  -- (c) Complete-quadrangle products `X_n × P^4` (`m = 6`, `20 ≤ n ≤ 24`):
  (∀ n : ℕ, 20 ≤ n → n ≤ 24 →
    let u : ℚ := (n : ℚ) ^ 3
    let d_Y : ℚ := 5 * u
    let sig_Y : ℚ := ((n : ℚ) ^ 2 - 10) / 3 * u
    let d6 : ℚ := 15 * d_Y
    let I6 : ℚ := 3 * (sig_Y - 25 * d_Y)
    let sig6 : ℚ := d6 + I6 / 3
    let lam6 : ℚ := (2 * ((n : ℚ) - 2) + 4) / 6
    0 < I6 ∧ ¬ (2 * d6 < sig6) ∧ ¬ PriorAC2611Applies d6 sig6 lam6)

/-- Intersection pairing on `Pic(Bl_4 P^2) = ℤ^5` with basis `(l, e_1, e_2, e_3, e_4)` and signature `(1,-1,-1,-1,-1)`. -/
def bl4Dot (v w : Fin 5 → ℤ) : ℤ :=
  v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3 - v 4 * w 4

/-- Section 6.2 & Example 6.3: Intersection-algebraic Hurwitz and branch-stratum Euler formulas for
`K_{X_n}^2`, `c_2(X_n)`, `Θ(X_n) = n^3(n^2 - 10)` (`3 ∣ Θ(X_n)`), and `H_{p,b}` for all `n ≥ 2`,
together with the numerical gap inequalities and `∀ q ≥ 1` exclusion of `arXiv:2611.41725v1` on
`(X_10, J_10 + 4 C_10)` and `(X_14, 4 J_14 + C_14)`. -/
def KummerQuadrangleAndSurfaceGapProp : Prop :=
  let l_vec : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
  let C_vec : Fin 5 → ℤ := ![2, -1, -1, -1, -1]
  let K_bl : Fin 5 → ℤ := ![-3, 1, 1, 1, 1]
  let delta_div : Fin 5 → ℤ := ![6, -2, -2, -2, -2]
  -- Topological Euler characteristics of the three branch strata on `Bl_4 P^2` (`e = 3 + 4 = 7`,
  -- `10` smooth rational components each with `3` crossings, `15` crossing points):
  let e_branch_open : ℤ := 10 * (2 - 3)
  let e_cross : ℤ := 15
  let e_base_open : ℤ := (3 + 4) - (e_branch_open + e_cross)
  -- (a) Universal Kummer intersection and Euler formulas for every integer `n ≥ 2` and all `p, b ∈ ℤ`:
  (∀ n : ℤ, 2 ≤ n →
    let deg_pi : ℤ := n ^ 5
    let K_pull_num : Fin 5 → ℤ := fun i => n * K_bl i + (n - 1) * delta_div i
    let K_sq : ℤ := bl4Dot K_pull_num K_pull_num * n ^ 3
    let c2_Xn : ℤ := n ^ 5 * e_base_open + n ^ 4 * e_branch_open + n ^ 3 * e_cross
    let Theta_n : ℤ := K_sq - 2 * c2_Xn
    (∀ i : Fin 5, K_pull_num i = (n - 2) * (l_vec i + C_vec i)) ∧
    deg_pi * bl4Dot l_vec l_vec = n ^ 2 * (n ^ 3) ∧
    deg_pi * bl4Dot l_vec C_vec = n ^ 2 * (2 * n ^ 3) ∧
    deg_pi * bl4Dot C_vec C_vec = 0 ∧
    K_sq = 5 * (n - 2) ^ 2 * n ^ 3 ∧
    c2_Xn = 2 * n ^ 5 - 10 * n ^ 4 + 15 * n ^ 3 ∧
    Theta_n = n ^ 3 * (n ^ 2 - 10) ∧
    (3 : ℤ) ∣ Theta_n ∧
    (∀ p b : ℤ,
      let H_pb : Fin 5 → ℤ := fun i => p * l_vec i + b * C_vec i
      bl4Dot H_pb H_pb * n ^ 3 = (p ^ 2 + 4 * p * b) * n ^ 3 ∧
      bl4Dot K_pull_num H_pb * n ^ 3 = (n - 2) * (3 * p + 2 * b) * n ^ 3)) ∧
  -- (b) `(X_10, J_10 + 4 C_10)` (`d = 17000, σ = 30000, λ = 88/17`):
  (let d10 : ℚ := ((1 : ℚ) ^ 2 + 4 * 1 * 4) * (10 : ℚ) ^ 3
   let sig10 : ℚ := (10 : ℚ) ^ 3 * ((10 : ℚ) ^ 2 - 10) / 3
   let lam10 : ℚ := ((10 : ℚ) - 2) * (3 * 1 + 2 * 4) / ((1 : ℚ) ^ 2 + 4 * 1 * 4)
   d10 = 17000 ∧ sig10 = 30000 ∧ lam10 = 88 / 17 ∧
   d10 < sig10 ∧ sig10 < 2 * d10 ∧ (5 : ℚ) < lam10 ∧ lam10 ≤ 6 ∧
   ¬ PriorAC2611Applies d10 sig10 lam10) ∧
  -- (c) `(X_14, 4 J_14 + C_14)` (`d = 87808, σ = 170128, λ = 21/4`):
  (let d14 : ℚ := ((4 : ℚ) ^ 2 + 4 * 4 * 1) * (14 : ℚ) ^ 3
   let sig14 : ℚ := (14 : ℚ) ^ 3 * ((14 : ℚ) ^ 2 - 10) / 3
   let lam14 : ℚ := ((14 : ℚ) - 2) * (3 * 4 + 2 * 1) / ((4 : ℚ) ^ 2 + 4 * 4 * 1)
   d14 = 87808 ∧ sig14 = 170128 ∧ lam14 = 21 / 4 ∧
   d14 < sig14 ∧ sig14 < 2 * d14 ∧ (5 : ℚ) < lam14 ∧ lam14 ≤ 6 ∧
   ¬ PriorAC2611Applies d14 sig14 lam14)

end Statement
