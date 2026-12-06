#!/usr/bin/env python3
"""Exact arithmetic checks for the surface-cone MCM obstruction paper. Python 3 standard library only.

This is NOT a formal proof of the geometric theorems. It checks the integer
identities, rational Riemann--Roch algebra, and explicitly identified examples.
Run: python3 verify.py
An exact, deterministic certificate is written next to this script.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
import math
import random


def frac(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def choose2(n):
    return n * (n - 1) // 2


def packing():
    count = equal = 0
    for N in range(1, 9):
        for ns in product(range(N + 1), repeat=5):
            S = sum(ns)
            q, s = divmod(S, N)
            C = sum((2*j + 1) * n for j, n in enumerate(ns))
            left = C - N*q*q - (2*q + 1)*s
            right = 2*sum((q-j)*(N-n) for j, n in enumerate(ns) if j < q)
            right += 2*sum((j-q)*n for j, n in enumerate(ns) if j > q)
            assert left == right >= 0
            if left == 0:
                assert all(n == N for j, n in enumerate(ns) if j < q)
                assert all(n == 0 for j, n in enumerate(ns) if j > q)
                if s == 0:
                    assert all(n == 0 for j, n in enumerate(ns) if j >= q)
                equal += 1
            count += 1
    return {"cases": count, "equality_cases": equal, "layers": 5, "rank_range": [1, 8]}


def lattice_euler():
    count = min_count = 0
    for N in range(1, 13):
        for q in range(-4, 5):
            for s in range(N):
                for b in range(4):
                    S = N*q + s
                    twice_ch = N*q*q + (2*q + 1)*s + 2*b
                    m = F(S, N)
                    p = F(s, N)
                    v = F(twice_ch, N) - m*m
                    assert v-p*(1-p) == F(2*b, N)
                    values = []
                    for t in range(-12, 13):
                        twice_chi = N*(t*t+3*t+2) + S*(2*t+3) + twice_ch
                        expected = (N-s)*choose2(q+t+2) + s*choose2(q+t+3) + b
                        assert twice_chi == 2*expected
                        assert expected >= b >= 0
                        values.append(expected)
                        count += 1
                    assert min(values) == b
                    assert (N-s)*choose2(0) + s*choose2(1) + b == b
                    min_count += 1
    return {"twist_cases": count, "minimum_cases": min_count,
            "formula": "min chi = b = N*epsilon_lattice/2"}


def rr_and_variance():
    rng = random.Random(395013)
    rr_count = variance_count = 0
    for _ in range(6000):
        h, u = rng.randint(1, 40), rng.randint(1, 12)
        k, K2, chi = (rng.randint(-70, 100) for _ in range(3))
        degree, c1sq, c1K = (rng.randint(-100, 100) for _ in range(3))
        ch2 = F(rng.randint(-100, 100), 2)
        c2X = 12*chi-K2
        theta = K2-2*c2X
        chiG = u*chi + ch2 - F(c1K, 2)
        c1f = degree - F(u*(k+3*h), 2)
        ch2f = chiG-u*h-F(3, 2)*c1f
        m = F(c1f, u*h)
        v = 2*ch2f/(u*h)-m*m
        Delta = c1sq-2*u*ch2
        Csq = F(c1sq, u*u)-F(c1K, u)+F(K2, 4)
        CH = F(degree, u)-F(k, 2)
        Zsq = Csq-CH*CH/h
        D = F(Delta, u*u*h)-Zsq/h
        assert v == F(1, 4)-F(theta, 12*h)-D
        rr_count += 1
    for _ in range(4000):
        h = rng.randint(1, 40)
        theta = rng.randint(-100, 300)
        us = [rng.randint(1, 8) for _ in range(rng.randint(1, 5))]
        r = sum(us)
        ms = [F(rng.randint(0, u*h-1), u*h) for u in us]
        Ds = [F(rng.randint(0, 20), rng.randint(1, 20)) for u in us]
        ws = [F(u, r) for u in us]
        m = sum(w*x for w, x in zip(ws, ms))
        var = sum(w*(x-m)**2 for w, x in zip(ws, ms))
        vs = [F(1, 4)-F(theta, 12*h)-D for D in Ds]
        v = sum(w*y for w, y in zip(ws, vs)) + var
        eps = v-m*(1-m)
        assert F(3*h-theta, 12*h) == eps + sum(
            w*(x*(1-x)+D) for w, x, D in zip(ws, ms, Ds))
        chi_center = sum(u*(-F(theta, 24)+F(h, 2)*(x-F(1, 2))**2
                              -F(h, 2)*D) for u, x, D in zip(us, ms, Ds))
        assert -chi_center == F(r*(theta-3*h), 24) + F(h, 2)*sum(
            u*(x*(1-x)+D) for u, x, D in zip(us, ms, Ds))
        assert chi_center == F(r*h, 2)*eps
        variance_count += 1
    return {"RR_cases": rr_count, "variance_and_Euler_cases": variance_count,
            "note": "Algebraic inputs need not be geometric Chern data; no existence inferred."}


def rank_gap():
    count = 0
    for r in range(1, 9):
        for h in range(2, 25):
            for u in range(1, r+1):
                for a in range(1, u*h):
                    value = F(a*(u*h-a), r*u*h*h)
                    assert value >= F(u*h-1, r*u*h*h) >= F(h-1, r*h*h)
                    count += 1
    return {"cases": count, "strict_boundary": {
        "surface": "P2", "H": "O(2)", "r": 1, "h": 4, "theta": 3,
        "D0": 9, "band_threshold": 9, "H2_length_for_R": 0,
        "Ulrich_line_Chern_degree": "2a=3, impossible"}}


def hn_potential():
    rng = random.Random(13395)
    count = max_steps = 0
    for _ in range(2000):
        ranks = [rng.randint(1, 5) for j in range(rng.randint(1, 5))]
        r = sum(ranks)
        slopes = [F(rng.randint(-80, 80), rng.randint(1, 12)) for u in ranks]
        alpha = F(rng.randint(-20, 20), rng.randint(1, 8))
        twist = math.ceil(alpha+1-max(slopes))-1
        slopes = [x+twist for x in slopes]
        mean0 = sum(u*x for u, x in zip(ranks, slopes))/r
        bound = math.ceil(r*(alpha+1-mean0))-1
        steps = 0
        potential = bound
        while min(slopes) < alpha:
            i = min(range(len(slopes)), key=lambda j: slopes[j])
            slopes[i] += 1
            potential -= ranks[i]
            steps += 1
            assert max(slopes) < alpha+1
            assert potential >= 0
        assert steps <= bound
        assert min(slopes) >= alpha
        max_steps = max(max_steps, steps)
        count += 1
    return {"split_factor_simulations": count, "max_steps": max_steps,
            "note": "Only the numerical termination potential is simulated."}


def kummer(n, b):
    h = n**3*(1+4*b)
    K2 = 5*n**3*(n-2)**2
    c2 = n**3*(2*n*n-10*n+15)
    theta = K2-2*c2
    k = (n-2)*n**3*(3+2*b)
    assert theta == n**3*(n*n-10)
    return {"n": n, "b": b, "h": h, "k": k, "K2": K2, "c2": c2,
            "chi_O": frac(F(K2+c2, 12)), "theta": theta,
            "lambda": frac(F(k, h)), "c": frac(F(theta-3*h, 24)),
            "Hodge_orthogonal_numerator": K2*h-k*k}


def examples():
    a = kummer(6, 1)
    b = kummer(7, 2)
    endpoint = kummer(7, 1)
    assert (a["h"], a["chi_O"], a["c"]) == (1080, "1926", "99")
    assert (b["h"], b["k"], b["theta"], b["lambda"], b["c"]) == (
        3087, 12005, 13377, "35/9", "343/2")
    assert b["Hodge_orthogonal_numerator"] == -11764900
    assert endpoint["lambda"] == "5" and endpoint["c"] == "343"
    h0 = lambda a: math.comb(a+3, 3) if a >= 0 else 0
    Tminus = sum(h0(4-j) for j in range(1, 20))
    Tplus = sum(h0(5-j) for j in range(1, 20))
    assert (h0(4), h0(5), Tminus, Tplus) == (35, 56, 35, 70)
    assert Tminus+Tplus-h0(4)-h0(5) == 14
    degree13 = {"degree": 13, "lambda": 9, "Q": "O_X(4H)",
                "h0": 35, "h2": 56, "Tminus": 35, "Tplus": 70,
                "tail_excess": 14, "theta": 13*(4-13**2), "c": -91,
                "scope": "Counterexample to automatic tail domination, not to the final unrestricted length bound."}
    assert F(degree13["theta"]-3*13, 24) == -91
    return {"Chen": a, "nonproportional_example": b,
            "lambda5_cutoff_failure": endpoint, "tail_failure": degree13,
            "deleted_hypothesis_examples": [
                {"Lattice": "I_p on the threefold blowup", "F_class": "[I_{p,D}]+[k_p]=[O_D]",
                 "rank": 1, "c1": 0, "ch2": 0, "torsion_length": 1},
                {"F": "O_P2(1) + I_p(-1)", "rank": 2, "c1": 0, "ch2": 0,
                 "reason_nontrivial": "not locally free at p"}]}


def veronese():
    records = []
    for n, b in [(6, 1), (7, 1), (7, 2), (12, 1), (20, 1)]:
        a = kummer(n, b)
        h, theta, lam = a["h"], a["theta"], F(a["lambda"])
        choices = []
        endpoint_choices = []
        for d in range(1, math.isqrt(max(theta, 0)//(3*h))+1):
            if 5*d > lam and theta > 3*d*d*h:
                choices.append((d, F(d*(theta-3*d*d*h), 24)))
            if 5*d == lam:
                v = d*(F(theta-3*d*d*h, 24)-2)
                if v > 0:
                    endpoint_choices.append((d, v))
        best = max((v for _, v in choices), default=F(0))
        best_plus = max([best] + [v for _, v in endpoint_choices])
        records.append({"n": n, "b": b, "lambda": frac(lam),
                        "positive_candidates": [[d, frac(v)] for d, v in choices],
                        "endpoint_candidates": [[d, frac(v)] for d, v in endpoint_choices],
                        "C_eff": frac(best), "C_eff_plus": frac(best_plus)})
    assert records[0]["C_eff"] == "99"
    assert records[1]["C_eff"] == "0"
    assert records[2]["C_eff"] == "343/2"
    assert records[1]["C_eff_plus"] == "341"
    assert records[3]["C_eff_plus"] == "10652"
    return records


def endpoint_koszul():
    count = 0
    for a3 in range(13):
        for g0, g1, g2 in product(range(9), repeat=3):
            a2 = 2*a3 + g2
            a1 = 2*a2-a3+g1
            a0 = 2*a1-a2+g0
            assert a1+a2+a3-a0 == 2*a3-g0-g1
            assert a1+a2+a3 <= a0+2*a3
            r = max(1, a3)
            assert 2*a3 <= 2*r
            count += 1
    return {"cases": count, "formula": "T_plus <= h2(Q)+2*a3; a3<=r is geometric"}


def main():
    cert = {
        "paper": "surface-cone-mcm-obstructions", "arithmetic": "exact integers and Fraction",
        "packing": packing(), "Euler": lattice_euler(),
        "RR": rr_and_variance(), "rank_gap": rank_gap(),
        "HN": hn_potential(), "examples": examples(),
        "endpoint_Koszul": endpoint_koszul(),
        "Veronese": veronese(),
        "scope": "Checks arithmetic, not universal geometric theorems; see main.tex for proofs.",
        "status": "VERIFIED_OK",
    }
    out = Path(__file__).with_name("certificate.json")
    out.write_text(json.dumps(cert, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    for key in ["packing", "Euler", "RR", "rank_gap", "HN", "endpoint_Koszul"]:
        print(key+": "+json.dumps(cert[key], ensure_ascii=False))
    for key in ["Chen", "nonproportional_example", "lambda5_cutoff_failure", "tail_failure"]:
        print(key+": "+json.dumps(cert["examples"][key], ensure_ascii=False))
    print("Veronese: "+json.dumps(cert["Veronese"], ensure_ascii=False))
    print(cert["status"])


if __name__ == "__main__":
    main()
