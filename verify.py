#!/usr/bin/env python3
"""
Auxiliary exact-arithmetic verification script for:
  "Sharp Local Cohen-Macaulay Obstructions and Boundary Ulrich Equivalence
   on Completed Section Rings"

Uses only the Python standard library (fractions, math, json).
Verifies exact rational/polynomial identities and numerical invariants on the
following finite test suites:
  1. Exact integer divisor-lattice packing identity (Lemma 4.1(1)), evenness of
     N * eps_lat(F), and minimum of twisted Euler characteristic on P^2 (Lemma 4.1(2))
     across N = 1..5, layer rank profiles (n_0, n_1, n_2, n_3) in {0..N}^4, and
     degree offsets extra in {0, 1, 3}.
  2. Truncated Chern-character invariants of the non-locally-free counterexamples
     in Remark 4.2(1)-(2) across dimensions m = 2..7.
  3. Formal Todd series and projective-space Riemann-Roch coefficient checks for
     m = 2..8, and evaluations of the general pushforward Riemann-Roch formulas
     (Lemma 5.1, eq. (5.3)) and the multi-factor master defect identity (eq. (5.5))
     on three fixed sets of formal rational intersection data in dimensions 2, 3, and 5.
  4. Sharp right-endpoint numerical invariants for Corollary 1.3: (P^2, O(2), r=1) and
     smooth quadrics (Q_m in P^{m+1}, O(1), r=1) for m = 3..8.
  5. Product intersection evaluations of I(Y x P^{m-2}, H) = 3(sigma(Y) - (m-1)^2 d_Y)
     and lambda_{X,H} for m = 2..10 on four fixed surface-invariant triples, and
     verification that Hesse Y_4 x P^1 and quadrangle products for m = 6, 20 <= n <= 24
     lie outside both I > 3 H^m (arXiv:2610.30027v1) and the combined signature-slope
     criterion (arXiv:2611.41725v1).
  6. Blowup-intersection, Hurwitz, and branch-stratum Euler arithmetic for the
     complete-quadrangle Kummer invariants (J_n^2, J_n.C_n, C_n^2, K_{X_n}^2, c_2(X_n),
     Theta(X_n)) for n = 2..20, H_{p,b}^2 and K_{X_n}.H_{p,b} for (p,b) = (1,1),
     (1,4), and (4,1), and verification of the explicit surface cones
     (X_10, J_10 + 4 C_10) and (X_14, 4 J_14 + C_14) in 5 < lambda <= 6 with d < sigma < 2d.
"""

from fractions import Fraction
import json
import math
import sys


def poly_mul(a, b, deg_limit):
    out = [Fraction(0)] * (deg_limit + 1)
    for i, ai in enumerate(a):
        if ai == 0 or i > deg_limit:
            continue
        for j, bj in enumerate(b):
            if bj == 0 or i + j > deg_limit:
                continue
            out[i + j] += ai * bj
    return out


def poly_inv(a, deg_limit):
    assert a[0] != 0
    inv0 = Fraction(1, 1) / a[0]
    out = [Fraction(0)] * (deg_limit + 1)
    out[0] = inv0
    for k in range(1, deg_limit + 1):
        s = sum(a[i] * out[k - i] for i in range(1, k + 1) if i < len(a))
        out[k] = -inv0 * s
    return out


def poly_pow(a, exp, deg_limit):
    res = [Fraction(0)] * (deg_limit + 1)
    res[0] = Fraction(1)
    base = a[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, deg_limit)
        e >>= 1
        if e:
            base = poly_mul(base, base, deg_limit)
    return res


def exp_series(coeff, deg_limit):
    return [
        Fraction(coeff ** k, math.factorial(k)) if coeff != 0 or k == 0 else Fraction(0)
        for k in range(deg_limit + 1)
    ]


def todd_pm(m):
    # Compute td(P^m) = (h / (1 - exp(-h)))^{m+1} in Q[h]/(h^{m+1})
    # h / (1 - exp(-h)) = 1 / (sum_{k>=0} (-1)^k h^k / (k+1)!)
    denom = [Fraction((-1) ** k, math.factorial(k + 1)) for k in range(m + 1)]
    factor = poly_inv(denom, m)
    return poly_pow(factor, m + 1, m)


def verify_lattice_packing():
    checked = 0
    for N in range(1, 6):
        vals = range(0, N + 1)
        for n0 in vals:
            for n1 in vals:
                for n2 in vals:
                    for n3 in vals:
                        ns = (n0, n1, n2, n3)
                        for extra in (0, 1, 3):
                            cs = tuple(j * ns[j] + (extra if j == 1 else 0) for j in range(4))
                            c_F = sum(ns)
                            two_ch2 = sum(2 * cs[j] + ns[j] for j in range(4))
                            q = c_F // N
                            s = c_F % N
                            m_F = Fraction(c_F, N)
                            frac_m = Fraction(s, N)
                            v_F = Fraction(two_ch2, N) - m_F * m_F
                            eps_lat = v_F - frac_m * (1 - frac_m)
                            N_eps = N * eps_lat

                            rhs = (
                                2 * sum(cs[j] - j * ns[j] for j in range(4))
                                + 2 * sum((q - j) * (N - ns[j]) for j in range(4) if j < q)
                                + 2 * sum((j - q) * ns[j] for j in range(4) if j > q)
                            )
                            assert N_eps == rhs, f"Mismatch: {N_eps} != {rhs}"
                            assert N_eps.denominator == 1 and int(N_eps) >= 0 and int(N_eps) % 2 == 0

                            # Check P^2 Euler minimum (Lemma 4.1(2))
                            chis = [
                                N * (Fraction(1, 1) + Fraction(3, 2) * (m_F + t)
                                     + Fraction(two_ch2, 2 * N) + m_F * t + Fraction(t * t, 2))
                                for t in range(-q - 5, -q + 3)
                            ]
                            min_chi = min(chis)
                            chi_star = N * (
                                Fraction(1, 1)
                                + Fraction(3, 2) * (m_F - q - 2)
                                + Fraction(two_ch2, 2 * N)
                                + m_F * (-q - 2)
                                + Fraction((-q - 2) ** 2, 2)
                            )
                            assert min_chi == chi_star == Fraction(int(N_eps), 2)
                            checked += 1
    return checked


def verify_remark_4_2():
    for m in range(2, 8):
        # Remark 4.2(1): 0 -> k(z) -> F -> I_{z,D} -> 0 on D = P^m
        # Koszul resolution of k(z) by m hyperplanes gives ch(k(z)) = (1 - exp(-h))^m
        one_minus_emh = [Fraction(0)] + [
            -Fraction((-1) ** k, math.factorial(k)) for k in range(1, m + 1)
        ]
        ch_kz = poly_pow(one_minus_emh, m, m)
        assert ch_kz == [Fraction(0)] * m + [Fraction(1)]
        ch_Iz = [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(-1)]
        ch_F = [ch_kz[k] + ch_Iz[k] for k in range(m + 1)]
        assert ch_F[0] == 1 and ch_F[1] == 0 and ch_F[2] == 0

        # Remark 4.2(2): 0 -> O_D(-2) -> O_D(-1)^2 -> I_{Lambda,D} -> 0, F_0 = O(1) + I_Lambda(-1)
        ch_ILambda = [
            2 * exp_series(-1, m)[k] - exp_series(-2, m)[k] for k in range(m + 1)
        ]
        assert ch_ILambda[0] == 1 and ch_ILambda[1] == 0 and ch_ILambda[2] == -1
        ch_F0 = [
            exp_series(1, m)[k] + poly_mul(ch_ILambda, exp_series(-1, m), m)[k]
            for k in range(m + 1)
        ]
        rk_F0 = ch_F0[0]
        deg_F0 = ch_F0[1]
        ch2_F0 = ch_F0[2]
        assert rk_F0 == 2 and deg_F0 == 0 and ch2_F0 == 0


def verify_rr_and_master():
    # 1. Formal Todd series td(P^m) and HRR polynomial coefficients on P^m
    for m in range(2, 9):
        td = todd_pm(m)
        assert td[0] == 1
        assert td[1] == Fraction(m + 1, 2)
        assert td[2] == Fraction((m + 1) * (3 * m + 2), 24)

        # Cross-check O_{P^m}(a) against binomial(t + a + m, m)
        for a in range(-3, 5):
            roots = [Fraction(a + k, 1) for k in range(1, m + 1)]
            s1 = sum(roots)
            s2 = sum(roots[i] * roots[j] for i in range(m) for j in range(i + 1, m))
            c_m1 = s1 / m
            c_m2 = s2 / Fraction(m * (m - 1), 1)
            assert c_m1 == a + Fraction(m + 1, 2)
            assert c_m2 == Fraction(1, 2) * (a + Fraction(m + 1, 2)) ** 2 - Fraction(m + 1, 24)

        # Check general (f_* G) HRR top three coefficients vs (5.3)
        for u, d, b, v in ((2, 3, Fraction(3, 5), Fraction(7, 15)), (3, 4, Fraction(-1, 3), Fraction(2, 9))):
            ud = u * d
            e = Fraction(1, 2) * (v + b * b)
            # In (1/ud) * integral_{P^m} ch(f_*G) * exp(t*h) * td(P^m):
            # coeff of t^{m-1}/(m-1)! comes from h^1 term of (1 + b h + e h^2) * td(P^m)
            # coeff of t^{m-2}/(m-2)! comes from h^2 term of (1 + b h + e h^2) * td(P^m)
            prod = poly_mul([Fraction(1), b, e] + [Fraction(0)] * (m - 2), td, m)
            assert prod[1] == b + Fraction(m + 1, 2)
            assert prod[2] == Fraction(1, 2) * v + Fraction(1, 2) * (b + Fraction(m + 1, 2)) ** 2 - Fraction(m + 1, 24)

    # 2. General pushforward RR (Lemma 5.1, eq. (5.3)) and master identity (eq. (5.5))
    # Test formal rational intersection data and three weighted factor inputs
    # (formal algebraic test; inputs need not be geometrically realizable)
    test_varieties = [
        # (m, d, K_H, K2_Hm2, c2_Hm2)
        (2, Fraction(5), Fraction(11), Fraction(29), Fraction(7)),
        (3, Fraction(6), Fraction(-7), Fraction(19), Fraction(13)),
        (5, Fraction(12), Fraction(25), Fraction(83), Fraction(17)),
    ]
    for m, d, K_H, K2_Hm2, c2_Hm2 in test_varieties:
        lam = K_H / d
        I_XH = (K2_Hm2 - 2 * c2_Hm2) - (m + 1) * d

        # Evaluate three weighted factor inputs with decreasing pushforward slopes in [0, 1)
        factors = []
        for u_i, target_mi, z_sq, delta_g in (
            (3, Fraction(3, 4), Fraction(0), Fraction(12)),
            (2, Fraction(1, 2), Fraction(-5), Fraction(8)),
            (1, Fraction(1, 6), Fraction(-2), Fraction(3)),
        ):
            mu_i = target_mi + Fraction(lam + m + 1, 2)
            c1_H = u_i * d * mu_i
            a_G = mu_i - lam / 2
            # Let nu_H = c1_H / u_i; choose nu_K = (c1/u_i) . K_X . H^{m-2} arbitrarily
            # and set nu_sq = (c1/u_i)^2 . H^{m-2} so (nu - K/2)^2 . H^{m-2} = a_G^2 d + z_sq:
            nu_K = Fraction(7, 3)
            nu_sq = a_G * a_G * d + z_sq + nu_K - K2_Hm2 / 4
            c1_sq = (u_i * u_i) * nu_sq
            # Delta(G) = 2 u c_2(G) - (u - 1) c_1(G)^2 => ch_2(G)/u = nu^2/2 - Delta/(2 u^2)
            ch2_over_u = nu_sq / 2 - Fraction(delta_g, 2 * u_i * u_i)

            # Compute HRR coefficients of (1/(u_i d)) chi(X, G_i(t H)) directly from ch(G_i) * exp(t H) * td(X):
            # coeff of t^{m-1}/(m-1)! is (1/d) * (c1/u - K/2) . H^{m-1}
            coeff_X_m1 = (c1_H / u_i - K_H / 2) / d
            # coeff of t^{m-2}/(m-2)! is (1/d) * (ch_2(G)/u - (c1/u)*(K/2) + (K^2 + c2)/12) . H^{m-2}
            coeff_X_m2 = (ch2_over_u - nu_K / 2 + (K2_Hm2 + c2_Hm2) / 12) / d

            # Equate with P^m coefficients b_i + (m+1)/2 and (1/2) v_i + (1/2)(b_i + (m+1)/2)^2 - (m+1)/24:
            b_i = coeff_X_m1 - Fraction(m + 1, 2)
            v_i = 2 * (coeff_X_m2 - Fraction(1, 2) * coeff_X_m1 ** 2 + Fraction(m + 1, 24))
            D_Gi = Fraction(delta_g, u_i * u_i) / d - z_sq / d

            assert b_i == target_mi == mu_i - Fraction(lam + m + 1, 2)
            assert v_i == -I_XH / (12 * d) - D_Gi
            factors.append((u_i, b_i, v_i, D_Gi))

        # Assemble total pushforward invariants across the weighted factor inputs
        r_tot = sum(f[0] for f in factors)
        N = r_tot * d
        deg_F = sum(u_i * d * b_i for u_i, b_i, _, _ in factors)
        two_ch2_F = sum(u_i * d * (v_i + b_i * b_i) for u_i, b_i, v_i, _ in factors)
        m_F = deg_F / N
        assert 0 <= m_F < 1
        v_F = two_ch2_F / N - m_F * m_F
        eps_lat_F = v_F - m_F * (1 - m_F)

        rhs_master = eps_lat_F + sum(
            (Fraction(u_i, r_tot)) * (b_i * (1 - b_i) + D_Gi)
            for u_i, b_i, _, D_Gi in factors
        )
        assert -I_XH / (12 * d) == rhs_master


def verify_endpoints():
    # m = 2: (P^2, O(2), r=1)
    d_p2 = 4
    K2_p2, c2_p2 = 9, 3
    neg_I_p2 = 3 * d_p2 - (K2_p2 - 2 * c2_p2)
    assert neg_I_p2 == 9 == Fraction(12 * (d_p2 - 1), d_p2)
    ulrich_deg_p2 = Fraction((-3 + 3 * 2) * 2, 2)
    assert ulrich_deg_p2 == 3 and ulrich_deg_p2 % 2 != 0

    # m >= 3: smooth quadric Q_m in P^{m+1} with H = O_{Q_m}(1), r=1
    for m in range(3, 9):
        d_q = 2
        # Euler + normal bundle sequence: ch(T_{Q_m}) = (m+2) exp(h) - 1 - exp(2h)
        ch_TQ = [
            (m + 2) * exp_series(1, m)[k] - (Fraction(1) if k == 0 else Fraction(0)) - exp_series(2, m)[k]
            for k in range(m + 1)
        ]
        assert ch_TQ[0] == m
        K_coeff = -ch_TQ[1]  # K_{Q_m} = K_coeff * H
        two_ch2_coeff = 2 * ch_TQ[2]  # (K^2 - 2 c_2) = 2 ch_2(T_{Q_m}) = two_ch2_coeff * H^2
        assert K_coeff == -m and two_ch2_coeff == m - 2
        neg_I_q = (m + 1) * d_q - two_ch2_coeff * d_q
        assert neg_I_q == 6 == Fraction(12 * (d_q - 1), d_q)
        ulrich_c1_Hm1 = Fraction((K_coeff + m + 1) * d_q, 2)
        assert ulrich_c1_Hm1 == 1 and ulrich_c1_Hm1 % d_q != 0


def ac_2611_applies(d, sigma, lam):
    if sigma <= d:
        return False
    max_q = int(math.isqrt(int(sigma // d))) + 2
    for q in range(1, max_q + 1):
        if lam < 5 * q and q * q * d < sigma:
            return True
        if lam == 5 * q and q * q * d + 16 < sigma:
            return True
    return False


def verify_products():
    # 1. Evaluate Segre product intersection formulas for m = 2..10 on four fixed triples
    for m in range(2, 11):
        for dY, KY_HY, sigY in ((1, 0, 0), (1, 1, 1), (7, 51, 37), (5, 18, Fraction(90, 3))):
            # H = h_Y + h_P; top intersection H^m selects h_Y^2 * h_P^{m-2} with coeff comb(m, 2)
            d_prod = math.comb(m, 2) * dY
            # K_X = K_Y - (m - 1) h_P; K_X . H^{m-1}:
            # (K_Y . h_Y) * comb(m-1, 1) - (m-1) * dY * comb(m-1, 2)
            KX_Hm1 = (m - 1) * KY_HY - (m - 1) * math.comb(m - 1, 2) * dY
            lam_XH = Fraction(KX_Hm1, d_prod) + (m - 2)
            assert lam_XH == Fraction(2 * Fraction(KY_HY, dY) + (m - 2), m)

            # 2 ch_2(T_X) = 2 ch_2(T_Y) + 2 ch_2(T_{P^{m-2}}) = 3 sigY [pt_Y] + (m-1) h_P^2
            # Intersect with H^{m-2} = sum_{j=0}^{m-2} comb(m-2, j) h_Y^j h_P^{m-2-j}:
            two_ch2_Hm2 = 3 * sigY + (m - 1) * math.comb(m - 2, 2) * dY
            I_prod = two_ch2_Hm2 - (m + 1) * d_prod
            assert I_prod == 3 * (sigY - (m - 1) ** 2 * dY)

    results = {}

    # 2. Hesse threefold Y_4 x P^1 (m = 3, n = 4)
    u4 = 4 ** 9
    dY = 7 * u4
    sigY = 37 * u4
    lamY = Fraction(51, 7)
    m = 3
    d = math.comb(m, 2) * dY
    I_XH = 3 * (sigY - (m - 1) ** 2 * dY)
    sig_XH = d + Fraction(I_XH, 3)
    lam_XH = Fraction(2 * lamY + (m - 2), m)
    assert d == 21 * u4 and sig_XH == 30 * u4 and lam_XH == Fraction(109, 21)
    assert I_XH > 0
    assert not (sig_XH > 2 * d)
    assert not ac_2611_applies(d, sig_XH, lam_XH)
    results["Hesse_Y4_x_P1"] = {
        "d_over_4pow9": 21,
        "sigma_XH_over_4pow9": 30,
        "lambda_XH": str(lam_XH),
        "prior_I_gt_3Hm_applies": False,
        "prior_AC2611_applies": False,
        "present_Thm1_1_excludes_MCM": True,
    }

    # 3. Quadrangle products X_n x P^4 (m = 6, 20 <= n <= 24)
    m6_gap = []
    for n in range(20, 25):
        u = n ** 3
        dY_q = 5 * u
        sigY_q = Fraction(n * n - 10, 3) * u
        lamY_q = Fraction(n - 2, 1)
        d6 = math.comb(6, 2) * dY_q
        I6 = 3 * (sigY_q - 25 * dY_q)
        sig6 = d6 + Fraction(I6, 3)
        lam6 = Fraction(2 * lamY_q + 4, 6)
        assert I6 > 0
        assert not (sig6 > 2 * d6)
        assert not ac_2611_applies(d6, sig6, lam6)
        m6_gap.append(n)
    results["Quadrangle_x_P4_gap_n"] = m6_gap
    return results


def verify_kummer_surfaces():
    # First-principles intersection theory on Bl_4(P^2) with basis (l, e_1, e_2, e_3, e_4)
    metric = (1, -1, -1, -1, -1)

    def dot(v, w):
        return sum(metric[i] * v[i] * w[i] for i in range(5))

    # 6 strict transforms of joining lines l - e_i - e_j and 4 exceptional curves e_i
    comps = []
    for i in range(1, 5):
        for j in range(i + 1, 5):
            v = [1, 0, 0, 0, 0]
            v[i] = -1
            v[j] = -1
            comps.append(tuple(v))
    for i in range(1, 5):
        v = [0, 0, 0, 0, 0]
        v[i] = 1
        comps.append(tuple(v))
    assert len(comps) == 10

    # Check SNC combinatorics: 10 smooth rational (-1)-curves, 15 transverse crossings, 3 per component
    crossings = 0
    for idx, c in enumerate(comps):
        assert dot(c, c) == -1
        inc = sum(dot(c, comps[j]) for j in range(10) if j != idx)
        assert inc == 3
        for j in range(idx + 1, 10):
            ij = dot(c, comps[j])
            assert ij in (0, 1)
            crossings += ij
    assert crossings == 15

    delta_div = tuple(sum(c[k] for c in comps) for k in range(5))
    K_bl = (-3, 1, 1, 1, 1)
    assert delta_div == (6, -2, -2, -2, -2) == tuple(-2 * x for x in K_bl)

    # Topological Euler characteristic of strata on Bl_4(P^2)
    e_bl = 3 + 4  # P^2 blown up at 4 points
    e_smooth_branch = 10 * (2 - 3)  # ten copies of P^1 minus 3 crossings
    e_open = e_bl - (10 * 2 - crossings)
    assert (e_open, e_smooth_branch, crossings) == (2, -10, 15)

    l_vec = (1, 0, 0, 0, 0)
    C_vec = (2, -1, -1, -1, -1)

    for n in range(2, 21):
        deg_pi = n ** 5
        # Pullback intersections: J_n = (1/n) pi^*(l), C_n = (1/n) pi^*(C)
        Jn_sq = Fraction(deg_pi * dot(l_vec, l_vec), n * n)
        Jn_Cn = Fraction(deg_pi * dot(l_vec, C_vec), n * n)
        Cn_sq = Fraction(deg_pi * dot(C_vec, C_vec), n * n)
        assert (Jn_sq, Jn_Cn, Cn_sq) == (n ** 3, 2 * (n ** 3), 0)

        # Hurwitz: K_{X_n} = pi^*(K_bl + ((n-1)/n) * delta_div)
        K_pull_num = tuple(n * K_bl[i] + (n - 1) * delta_div[i] for i in range(5))
        # Compare against (n - 2) * (l + C)
        target_num = tuple((n - 2) * (l_vec[i] + C_vec[i]) for i in range(5))
        assert K_pull_num == target_num
        K_sq = Fraction(deg_pi * dot(K_pull_num, K_pull_num), n * n)
        assert K_sq == 5 * ((n - 2) ** 2) * (n ** 3)

        # Stratified Euler characteristic: deg(U)=n^5, deg(branch_smooth)=n^4, deg(crossing)=n^3
        c2_Xn = (n ** 5) * e_open + (n ** 4) * e_smooth_branch + (n ** 3) * crossings
        assert c2_Xn == 2 * (n ** 5) - 10 * (n ** 4) + 15 * (n ** 3)

        Theta_n = K_sq - 2 * c2_Xn
        assert Theta_n == (n ** 3) * (n * n - 10)
        assert Theta_n.denominator == 1 and int(Theta_n) % 3 == 0

        for p, b in ((1, 1), (1, 4), (4, 1)):
            H_pb = tuple(p * l_vec[i] + b * C_vec[i] for i in range(5))
            H_sq = Fraction(deg_pi * dot(H_pb, H_pb), n * n)
            K_dot_H = Fraction(deg_pi * dot(K_pull_num, H_pb), n * n)
            assert H_sq == (p * p + 4 * p * b) * (n ** 3)
            assert K_dot_H == (n - 2) * (3 * p + 2 * b) * (n ** 3)

    # Explicit surface cones in 5 < lambda <= 6 with d < sigma < 2d
    d_10 = (1 + 16) * (10 ** 3)
    sig_10 = Fraction(100 - 10, 3) * (10 ** 3)
    lam_10 = Fraction(8 * (3 * 1 + 2 * 4), 17)
    assert (d_10, sig_10, lam_10) == (17000, 30000, Fraction(88, 17))
    assert d_10 < sig_10 < 2 * d_10 and Fraction(5, 1) < lam_10 <= Fraction(6, 1)
    assert not ac_2611_applies(d_10, sig_10, lam_10)

    d_14 = (16 + 16) * (14 ** 3)
    sig_14 = Fraction(196 - 10, 3) * (14 ** 3)
    lam_14 = Fraction(12 * (3 * 4 + 2 * 1), 32)
    assert (d_14, sig_14, lam_14) == (87808, 170128, Fraction(21, 4))
    assert d_14 < sig_14 < 2 * d_14 and Fraction(5, 1) < lam_14 <= Fraction(6, 1)
    assert not ac_2611_applies(d_14, sig_14, lam_14)

    return {
        "X10_J_plus_4C": {"d": d_10, "sigma": int(sig_10), "lambda": str(lam_10)},
        "X14_4J_plus_C": {"d": d_14, "sigma": int(sig_14), "lambda": str(lam_14)},
    }


def main():
    if not __debug__:
        raise RuntimeError("verify.py requires assertions to be enabled")
    n_lattice = verify_lattice_packing()
    verify_remark_4_2()
    verify_rr_and_master()
    verify_endpoints()
    prod_summary = verify_products()
    surf_summary = verify_kummer_surfaces()
    report = {
        "status": "ALL_CHECKS_PASSED",
        "lattice_profiles_checked": n_lattice,
        "products": prod_summary,
        "surface_gap_examples": surf_summary,
    }
    out_text = json.dumps(report, indent=2)
    with open("certificate.json", "w", encoding="utf-8") as fh:
        fh.write(out_text + "\n")
    print(out_text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
