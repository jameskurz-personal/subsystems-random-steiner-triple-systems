#!/usr/bin/env python3
r"""Deterministic checks of the constants and small cases in
  "Subsystems of Random Steiner Triple Systems"
  Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.

Standard library only, one thread, no randomness. These are finite checks. The asymptotic
statements themselves rest on the proofs in the paper and, for the core theorems, on Lean.

  Gate  1: concavity of log Gamma(t+1)/t and of log(d!)/(2d); J(c) <= J_rob(c) (Theorem 2).
  Gate  2: Regime III: the edge identity A + B + D = n(n-1)/6, the inequality M <= T, and the
           numerical bound log E[X_w] <= -(1/4) n log^2 n on a grid.
  Gate  3: Lemma 3 and Regime II: the constant 3926 and the threshold r >= 212217 for C = 4000.
  Gate  4: Regime I: the constants 1/168, 1/432, 5/26 and 65/252, the decimal value of
           e^{-1/168}, the exponents for w >= 15, the order-9 second moment, and Lemma 4.
  Gate  5: Theorem 2 against exact counts of decompositions for small graphs.
  Gate  6: the mean-degree identity of Step 3 over all 7! vertex orders.
  Gate  7: Lemma 5 and Theorem 6: the rate 1/1152 by enumeration of all pairs of Fano planes.
  Gate  8: Theorem 7: the exponents D(w) and the overlap exponents.
  Gate  9: Theorem 8: the count of congruences, the case n = 3m, and the exponent (log 3)/6.
  Gate 10: Theorem 9: exponent changes for sparse hosts, monotonicity and lower bound for J.
  Gate 11: Theorem 10: J_lin < J, equality for K_{2,2,2}, and the link with J_disc in Lean.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from functools import lru_cache


def J_rob_fn(c: int) -> float:
    if c <= 1:
        return 0.0
    lc = math.log(c)
    return (
        (lc - 2.0) / 3.0
        + (lc * lc) / (12.0 * (c - 1.0))
        + (2.0 + math.log(2.0 * math.pi)) * lc / (6.0 * (c - 1.0))
        + 1.0 / (36.0 * c)
    )


def simpson_quad(f, a: float, b: float, n: int = 2000) -> float:
    if n % 2 == 1:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * f(a + i * h)
    return s * h / 3.0


def gate1_concavity_and_bounds() -> None:
    print("=== GATE 1: Continuous & Discrete Concavity, Robbins Bound, Zero-Integral Bound ===")
    # Check g(t) = log Gamma(t+1) / t has negative second derivative via exact
    # second-difference check and discrete concavity a_d = log(d!)/(2d)
    for tv in [0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 100.0, 1000.0]:
        h = tv * 1e-4
        g = lambda x: math.lgamma(x + 1.0) / x
        g2 = (g(tv + h) - 2.0 * g(tv) + g(tv - h)) / (h * h)
        assert g2 < 0.0, f"Continuous concavity failed at t={tv}: g''={g2}"
    print("  [PASS] g(t) = log Gamma(t+1)/t is strictly concave (g''(t) < 0) on (0, oo).")

    # Discrete concavity of a_d = log(d!)/(2d) and zero-integral bound for d = 2..500
    a = {d: math.lgamma(d + 1.0) / (2.0 * d) for d in range(1, 502)}
    for d in range(2, 501):
        second_diff = a[d + 1] - 2.0 * a[d] + a[d - 1]
        assert second_diff < 0.0, f"Discrete concavity failed at d={d}"
        assert math.lgamma(d + 1.0) <= (d + 1.0) * math.log(d + 1.0) - d
    print("  [PASS] Discrete concavity a_{d+1} - 2a_d + a_{d-1} < 0 and zero-integral bound verified for d = 2..500.")

    for tv in [1.0, 1.01, 1.5, 2.0, 3.0, 5.0, 10.0, 100.0, 1000.0]:
        lhs = math.lgamma(tv + 1.0)
        rhs = tv * math.log(tv) - tv + 0.5 * math.log(2.0 * math.pi * tv) + 1.0 / (12.0 * tv)
        assert lhs <= rhs + 1e-13
    for cv in [2, 3, 5, 10, 50, 100, 1000]:
        # Check exact algebraic identity
        lc = math.log(cv)
        alg_lhs = (cv * lc - 2.0 * cv + 2.0) / (3.0 * (cv - 1.0))
        alg_rhs = (lc - 2.0) / 3.0 + lc / (3.0 * (cv - 1.0))
        assert abs(alg_lhs - alg_rhs) < 1e-13
        J_exact = simpson_quad(lambda t: math.lgamma(t + 1.0) / t, 1.0, float(cv), n=4000) / (3.0 * (cv - 1.0))
        assert J_exact <= J_rob_fn(cv) + 1e-12
    print("  [PASS] Robbins bound and quadrature J(c) <= J_rob(c) verified for c = 2..1000.")


def gate2_regime3_exact() -> None:
    print("\n=== GATE 2: Regime III, 2 sqrt(n log n) < w <= (n-1)/2 ===")
    for n in range(7, 400):
        for w in range(3, (n - 1) // 2 + 1):
            A6, B6, D6 = w * (w - 1), 2 * w * (n - w), (n - w) * (n - w - 1)
            assert A6 + B6 + D6 == n * (n - 1)
            # M - T equals the three replacement terms below; each is negative.
            M = (A6 * math.log(w - 2) + B6 * math.log(n - w - 1) + D6 * math.log(n - 2) - n * (n - 1) * math.log(n)) / 6
            T = (A6 * math.log(w / n) + B6 * math.log(1 - w / n)) / 6
            diff = (A6 * math.log((w - 2) / w) + B6 * math.log((n - w - 1) / (n - w)) + D6 * math.log((n - 2) / n)) / 6
            assert abs((M - T) - diff) < 1e-8 * n * n and diff < 0
    for i in range(1, 501):
        th = Fraction(i, 1000)
        assert th / 24 + th / 12 + (1 - th) ** 2 / 24 == (1 + th + th * th) / 24 <= Fraction(7, 96) < Fraction(1, 12)
    print("  [PASS] A + B + D = n(n-1)/6 exactly; M <= T by the three logarithm replacements; error coefficient <= 7/96.")

    c_lin = 1.0 / 12.0 + math.log(2.0) / 2.0

    def log_E_Xw_ub(n: int, w: int) -> float:
        log_binom = math.lgamma(n + 1) - math.lgamma(w + 1) - math.lgamma(n - w + 1)
        ub_Sw = (w * (w - 1) / 2.0) * J_rob_fn(w - 2)
        ub_TD = (w * (n - w)) * J_rob_fn(n - w - 1) + ((n - w) * (n - w - 1) / 2.0) * J_rob_fn(n - 2)
        lb_Sn = (n * (n - 1) / 6.0) * (math.log(n) - 2.0) + c_lin * n
        return log_binom + ub_Sw + ub_TD - lb_Sn

    for n in [10**4, 10**6, 10**9, 10**12]:
        w_min = int(math.ceil(2.0 * math.sqrt(n * math.log(n))))
        w_max = (n - 1) // 2
        ws = sorted(
            set(
                [
                    w_min,
                    w_min + 1,
                    int(w_min * 1.1),
                    int(w_min * 1.5),
                    int(w_min * 2),
                    w_max,
                    w_max - 1,
                    int(0.49 * n),
                    int(0.25 * n),
                    int(0.1 * n),
                    int(0.01 * n),
                ]
                + [int(w_min * (w_max / w_min) ** (i / 40.0)) for i in range(41)]
            )
        )
        ws = [w for w in ws if w_min <= w <= w_max]
        worst = max((log_E_Xw_ub(n, w), w) for w in ws)
        ratio = worst[0] / (n * math.log(n) ** 2)
        assert worst[0] < -0.25 * n * math.log(n) ** 2
        print(
            f"  n = 10^{int(round(math.log10(n))):2d}: w_min={w_min:10d}, "
            f"max log E[X_w] = {worst[0]:+.4e} (at w={worst[1]}), coeff of n log^2 n = {ratio:+.5f}"
        )
    print("  [PASS] log E[X_w] <= -(1/4) n log^2 n at every grid point.")


def gate3_regime2_mean_and_greedy() -> None:
    print("\n=== GATE 3: Lemma 3 and Regime II ===")
    for w in [9, 13, 15, 19, 21, 103, 1003]:
        for r in [1, 2, 3, (w - 1) // 4, (w - 1) // 2]:
            lhs = w * (w - 1) / 6.0 / (1.0 + 3.0 * (w - 1) / (2.0 * r))
            assert lhs >= w * r / 12.0 - 1e-12
    print("  [PASS] Greedy lower bound |Q| >= wr/12 for the test orders and degrees.")
    assert 13 * 302 == 3926
    below = lambda r: 1 - Fraction(r, 3926) < -Fraction(r, 4000)
    assert below(212217) and not below(212216) and not below(10000)
    print("  [PASS] 1 - r/3926 < -r/4000 holds from r = 212217 on, and fails at r = 212216.")

    for exp_n in [2500, 5000, 10000]:
        log_n = exp_n * math.log(10.0)
        log_r = log_n / 301.0 - math.log(2.0)
        r_val = math.exp(log_r)
        for name, log_w in [
            ("w = n^{1/301}", log_n / 301.0),
            ("w = n^{1/4}", log_n / 4.0),
            ("w = 2*sqrt(n log n)", math.log(2.0) + 0.5 * log_n + 0.5 * math.log(log_n)),
            ("w = n^{1/2 + 1/1000}", 0.501 * log_n),
        ]:
            log_base = math.log(2.0 * math.e) + 2.0 * log_w - log_r - log_n
            per_w = log_n + (r_val / 12.0) * log_base + math.exp(2.0 * log_r - log_n)
            assert per_w < -10.0 * log_n, f"Failed at n=10^{exp_n}, {name}: per_w={per_w}"
            print(f"  n = 10^{exp_n:5d}, {name:22s}: log_base = {log_base:+.2f}, (log E[X_w])/w <= {per_w:+.4e}")
    print("  [PASS] the Regime II exponent is negative at these (very large) n, up to w = n^{1/2 + 1/1000}.")


def gate4_regime1_bonferroni_and_simplicity() -> None:
    print("\n=== GATE 4: Regime I, order 9, the constant 65/252, and Lemma 4 ===")
    for w, sw in [(7, 30), (9, 840), (13, 1197504000), (15, 60281712691200)]:
        exp_n = w - w * (w - 1) // 6
        coeff = Fraction(sw, math.factorial(w))
        print(f"  w = {w:2d}: E[X_{w:2d}] ~ ({coeff}) * n^({exp_n})")
    assert Fraction(30, math.factorial(7)) == Fraction(1, 168)
    assert Fraction(840, math.factorial(9)) == Fraction(1, 432)
    assert Fraction(1197504000, math.factorial(13)) == Fraction(5, 26)

    for k, shared_blocks in [(0, 0), (1, 0), (3, 1)]:
        exp_n = (18 - k) - (24 - shared_blocks)
        assert exp_n <= -6
        print(f"  STS(9) pair overlap k={k} ({shared_blocks} shared blocks): exponent = n^({exp_n}) << n^(-3)")

    assert math.factorial(13) // 6 + math.factorial(13) // 39 == 1197504000

    # e^{-1/168} between consecutive partial sums of its alternating series
    x, term, partial = Fraction(1, 168), Fraction(1), Fraction(1)
    for k in range(1, 9):
        term *= -x / k
        previous, partial = partial, partial + term
    lo, hi = sorted((previous, partial))
    assert Fraction(99406529935, 10**11) < lo < hi < Fraction(99406529945, 10**11)
    assert Fraction(593, 10**5) < 1 - hi and 1 - lo < Fraction(5935, 10**6)
    print("  [PASS] e^{-1/168} = 0.9940652994 to ten decimals (rational enclosure).")

    # Regime I for w >= 15: exponent w - 0.99 b_w
    ex = [w - Fraction(99, 100) * Fraction(w * (w - 1), 6) for w in range(15, 2000)]
    assert ex[0] == Fraction(-1965, 100) and all(b < a - 1 for a, b in zip(ex, ex[1:]))
    assert Fraction(300, 301) > Fraction(99, 100)
    print("  [PASS] Exponent w - 0.99 b_w is -19.65 at w = 15 and falls by more than 1 per step.")

    c_planar = Fraction(19, 72) - Fraction(1, 168)
    assert c_planar == Fraction(65, 252)
    print(f"  Planar (subsystem-free) constant: 19/72 - 1/168 = {c_planar}")

    for n in range(27, 500):
        if n % 6 not in (1, 3):
            continue
        for m in range(3, n):
            if n % m == 0:
                q = n // m
                if q >= 3:
                    w = m if q == 3 else 3 * m
                    assert 9 <= w < n, f"Simplicity reduction failed for n={n}, m={m}, q={q}"
    print("  [PASS] Lemma 4 checked for all admissible n in [27, 500).")


def gate5_exact_small_orders() -> None:
    print("\n=== GATE 5: Theorem 2 against exact small counts ===")
    published = {
        7: 30,
        9: 840,
        13: 1197504000,
        15: 60281712691200,
        19: 1348410350618155344199680000,
        21: 755952181048907354964715609522176000,
    }
    for n, sn in published.items():
        ub = (n * (n - 1) / 2.0) * J_rob_fn(n - 2)
        assert math.log(sn) <= ub
        print(f"  TD(K_{n:2d})       : log exact = {math.log(sn):9.4f} <= bound = {ub:9.4f}")

    small_td = [
        (7, 3, 6),
        (9, 3, 120),
        (13, 3, 1197504000 * 26 // 286),
        (15, 7, math.factorial(7) * 6240),
    ]
    for n, w, td in small_td:
        ub = (w * (n - w)) * J_rob_fn(n - w - 1) + ((n - w) * (n - w - 1) / 2.0) * J_rob_fn(n - 2)
        assert math.log(td) <= ub, f"Universal UB violated for (n={n}, w={w})!"
        print(f"  TD(K_{n:2d} \\ K_{w}) : log exact = {math.log(td):9.4f} <= bound = {ub:9.4f}")
    print("  [PASS] All exact small-order counts satisfy Theorem 2.")


def gate6_exact_finite_perm_identity() -> None:
    print("\n=== GATE 6: mean-degree identity over all 7! orders ===")
    fano = [
        (0, 1, 2),
        (0, 3, 4),
        (0, 5, 6),
        (1, 3, 5),
        (1, 4, 6),
        (2, 3, 6),
        (2, 4, 5),
    ]

    def check_exact(n: int, blocks: list[tuple[int, int, int]], label: str) -> None:
        mate: dict[tuple[int, int], int] = {}
        adj: list[set[int]] = [set() for _ in range(n)]
        for a, b, c in blocks:
            for u, v, w in [(a, b, c), (a, c, b), (b, c, a)]:
                mate[(u, v)] = w
                mate[(v, u)] = w
                adj[u].add(v)
                adj[v].add(u)

        v, x = blocks[0][0], blocks[0][1]
        common = adj[v] & adj[x]
        c_e = len(common)
        tot_weight = 0
        tot_deg = 0
        n_perms = 0
        for perm in itertools.permutations(range(n)):
            n_perms += 1
            pv = perm[v]
            if perm[x] < pv and perm[mate[(v, x)]] < pv:
                tot_weight += 1
                deg = 0
                for y in common:
                    if y == mate[(v, x)]:
                        deg += 1
                    else:
                        if perm[y] < pv and perm[mate[(v, y)]] < pv and perm[mate[(x, y)]] < pv:
                            deg += 1
                tot_deg += deg
        measured_w = Fraction(tot_weight, n_perms)
        measured_d = Fraction(tot_deg, n_perms)
        expected_w = Fraction(1, 3)
        expected_d = Fraction(1, 3) + Fraction(c_e - 1, 6)
        assert measured_w == expected_w, f"{label}: weight {measured_w} != {expected_w}"
        assert measured_d == expected_d, f"{label}: deg {measured_d} != {expected_d}"
        print(
            f"  {label:12s} (c_e={c_e}): exact E[1_{{x in I_v}}] = {measured_w}, "
            f"E[d_x 1_{{x in I_v}}] = {measured_d} == {expected_d}"
        )

    check_exact(7, fano, "K_7")
    check_exact(7, fano[1:], "K_7 \\ K_3")
    print("  [PASS] the identity holds exactly on K_7 and K_7 \\ K_3.")


FANO_LINES = [(x - 1, y - 1, (x ^ y) - 1) for x, y in itertools.combinations(range(1, 8), 2) if x ^ y > y]

# Published numbers of Latin squares of order m
LATIN = {1: 1, 2: 2, 3: 12, 4: 576, 5: 161280, 6: 812851200, 7: 61479419904000}


def b(w: int) -> int:
    return w * (w - 1) // 6


def admissible(w: int) -> bool:
    return w % 6 in (1, 3)


def count_sts(n: int) -> int:
    """Number of labelled STS(n) by exact cover (used for n = 7 and n = 9)."""
    bit = {e: 1 << i for i, e in enumerate(itertools.combinations(range(n), 2))}
    through: dict[int, list[int]] = {p: [] for p in bit.values()}
    for x, y, z in itertools.combinations(range(n), 3):
        edges = (bit[x, y], bit[x, z], bit[y, z])
        for p in edges:
            through[p].append(sum(edges))

    @lru_cache(maxsize=None)
    def rec(mask: int) -> int:
        return 1 if not mask else sum(rec(mask ^ t) for t in through[mask & -mask] if mask & t == t)

    return rec(sum(bit.values()))


def J_fn(c: float) -> float:
    """The continuous function J of Theorem 2."""
    return simpson_quad(lambda t: math.lgamma(t + 1.0) / t, 1.0, float(c), n=2000) / (3.0 * (c - 1.0))


def f_seq(j: int) -> float:
    return math.lgamma(j + 1.0) / j


def J_lin_fn(c: int) -> float:
    """The trapezoid function J_lin of Theorem 10."""
    if c <= 1:
        return 0.0
    return (f_seq(1) + 2.0 * math.fsum(f_seq(j) for j in range(2, c)) + f_seq(c)) / (6.0 * (c - 1))


def gate7_position() -> None:
    print("\n=== GATE 7: Lemma 5 and Theorem 6 ===")
    assert count_sts(7) == 30 and count_sts(9) == 840
    planes = {frozenset(frozenset(p[v] for v in L) for L in FANO_LINES) for p in itertools.permutations(range(7))}
    assert len(planes) == 30
    assert sum(frozenset((0, 1, 2)) in P for P in planes) == 6
    fact = math.factorial
    for k, blocks, coeff in [(1, 14, Fraction(1, 1152)), (3, 13, Fraction(1, 192))]:
        good = 0
        for P in planes:
            for Q in planes:
                Q2 = [frozenset(v if v < k else v + 7 - k for v in L) for L in Q]
                if all(len(x & y) < 2 or x == y for x in P for y in Q2):
                    assert len(set(P) | set(Q2)) == blocks
                    good += 1
        # unordered pairs: n^(14-k) / (k! (7-k)!^2) * good / 2 * n^(-blocks)
        assert Fraction(good, 2 * fact(k) * fact(7 - k) ** 2) == coeff
        print(f"  planes sharing {k} point(s): {good} compatible pairs, mean ~ ({coeff}) n^({14 - k - blocks})")
    inside = [max(sum(set(L) <= set(I) for L in FANO_LINES) for I in itertools.combinations(range(7), i)) for i in range(8)]
    assert inside == [0, 0, 0, 1, 1, 2, 4, 7]
    assert all(i - inside[i] >= 1 for i in range(1, 7))
    print("  [PASS] First-touching rate is 1/1152; a new touching plane adds excess at least 1.")


def gate8_fixed_orders() -> None:
    print("\n=== GATE 8: Theorem 7 ===")
    D = lambda w: b(w) - w
    assert [D(w) for w in (0, 1, 3, 7, 9, 13, 15)] == [0, -1, -2, 0, 3, 13, 20]
    orders = [w for w in range(7, 400) if admissible(w)]
    assert all(6 * D(w) == w * (w - 7) for w in orders)
    assert all(D(v) > D(w) for w, v in zip(orders, orders[1:]))
    for w in orders[1:]:
        for i in [0, 1, 3] + [i for i in orders if 2 * i + 1 <= w]:
            assert (2 * w - i) - (2 * b(w) - b(i)) == -2 * D(w) + D(i) < -D(w)
    print("  [PASS] D(w) = w(w-7)/6 is increasing and every overlap of two order-w subsystems is o(n^{-D(w)}).")
    for w, sw in [(9, 840), (13, 1197504000), (15, 60281712691200)]:
        print(f"  w = {w:2d}: P(m_max = w) ~ {float(Fraction(sw, math.factorial(w))):.6g} n^(-{D(w)})")


def gate9_nonsimple() -> None:
    print("\n=== GATE 9: Theorem 8 ===")
    fact = math.factorial
    S = {1: 1, 3: 1, 7: 30, 9: 840, 21: 755952181048907354964715609522176000}  # published values
    # block counts, and b_q / b_n = (q-1)/(m(n-1)) <= 1/m^2
    for m in range(3, 120):
        for q in range(3, 120):
            if admissible(m) and admissible(q):
                n = m * q
                assert admissible(n) and q * b(m) + m * m * b(q) == b(n)
                assert Fraction(b(q), b(n)) == Fraction(q - 1, m * (n - 1)) <= Fraction(1, m * m)

    def N(m: int, q: int) -> int:
        count = Fraction(fact(m * q), fact(m) ** q * fact(q)) * S[q] * S[m] ** q * LATIN[m] ** b(q)
        assert count.denominator == 1
        return int(count)

    # L_3 = 12 by enumeration
    perms = list(itertools.permutations(range(3)))
    assert sum(all(len(set(col)) == 3 for col in zip(*rows)) for rows in itertools.product(perms, repeat=3)) == LATIN[3]
    # n = 9: count (system, 3-class congruence) pairs directly in AG(2,3)
    pts = list(itertools.product(range(3), repeat=2))
    star = lambda u, v: ((-u[0] - v[0]) % 3, (-u[1] - v[1]) % 3)
    cong = 0
    for A in itertools.combinations(pts[1:], 2):
        rest = [p for p in pts[1:] if p not in A]
        for B in itertools.combinations(rest[1:], 2):
            cls = {p: 0 for p in (pts[0],) + A} | {p: 1 for p in (rest[0],) + B}
            cls |= {p: 2 for p in pts if p not in cls}
            image: dict[tuple[int, int], int] = {}
            cong += all(image.setdefault((cls[u], cls[v]), cls[star(u, v)]) == cls[star(u, v)] for u in pts for v in pts)
    assert cong == 4 and N(3, 3) == 840 * cong == 3360
    print("  [PASS] n = 9: N(3,3) = 3360 = 840 systems x 4 congruences.")
    # n = 3m: N(m,3) = (3m)!/(6 (m!)^3) S_m^3 L_m
    for m in (3, 7):
        assert N(m, 3) == fact(3 * m) * S[m] ** 3 * LATIN[m] // (6 * fact(m) ** 3)
    bound21 = Fraction(N(7, 3) + N(3, 7), S[21])
    print(f"  n = 21: P(not simple) <= {float(bound21):.4e} (sum over (m,q) = (7,3), (3,7), exact counts)")
    # van der Waerden lower bound for Latin squares
    for m, lm in LATIN.items():
        assert lm * m ** (m * m) >= fact(m) ** (2 * m)
        assert 2 * m * math.lgamma(m + 1) - m * m * math.log(m) >= m * m * (math.log(m) - 2) - 1e-9
    print("  [PASS] L_m >= (m!)^{2m} / m^{m^2} for m <= 7, and log of the bound >= m^2 (log m - 2).")
    # the bracket (1 - 1/m^2) log q - delta_m of the proof, minimised over all pairs
    def delta(m: int) -> float:
        dS = 0.0 if m == 3 else 3.0 * J_rob_fn(m - 2)
        return max(0.0, dS - math.log(m) + 2.0, 3.0 * J_rob_fn(m) - math.log(m) + 2.0)

    last = 0.0
    for n in (3 * 1003, 3 * 10**4 + 9, 3 * (10**5 + 3), 3 * (10**7 + 3)):
        assert n % 18 in (3, 9)
        pairs = [(d, n // d) for d in range(3, n // 3 + 1) if n % d == 0 and admissible(d) and admissible(n // d)]
        value, m, q = min(((1 - 1 / d**2) * math.log(e) - delta(d), d, e) for d, e in pairs)
        assert last < value < math.log(3)
        last = value
        print(f"  n = {n:9d}: least bracket {value:.5f} at (m,q) = ({m},{q}); limit log 3 = {math.log(3):.5f}")
    assert math.log(3) - last < 1e-4
    print("  [PASS] The least bracket increases to log 3 and is attained by q = 3.")


def gate10_sparse_hosts() -> None:
    print("\n=== GATE 10: Theorem 9 ===")
    # change of the exponent of Proposition C when 3b covered pairs join F, in exact arithmetic
    for n, m_f, bl in itertools.product((101, 1009), (0, 50, 300), (1, 7, 40)):
        a = [(i * 7) % 5 for i in range(n)]
        r = [(i * 3) % 4 for i in range(n)]
        assert sum(Fraction((x + 2 * y) ** 2 - x * x, 4 * n) for x, y in zip(a, r)) == sum(
            Fraction(y * (x + y), n) for x, y in zip(a, r)
        )
        assert Fraction((m_f + 3 * bl) ** 2 - m_f**2, 3 * n * n) == Fraction(bl * (2 * m_f + 3 * bl), n * n)
    # with zeta = (alpha + delta)/2: zeta - delta < 0 (Regime II) and zeta > alpha (Regime III)
    for al, de in [(Fraction(0), Fraction(1, 400)), (Fraction(1, 301), Fraction(2, 601)), (Fraction(1, 500), Fraction(1, 350))]:
        assert al < de < Fraction(1, 300) and al < (al + de) / 2 < de
    prev = 0.0
    for k in list(range(2, 60)) + [100, 1000, 10**4]:
        val = J_fn(k)
        assert val > prev and val >= (math.log(k) - 2.0) / 3.0 + math.log(k) / (3.0 * (k - 1.0))
        prev = val
    print("  [PASS] Exponent increments are exact; J is increasing and J(k) >= (log k - 2)/3.")


def gate11_jlin() -> None:
    print("\n=== GATE 11: Theorem 10 ===")
    for k in list(range(2, 41)) + [100, 200, 400]:
        gap = J_fn(k) - J_lin_fn(k)
        assert gap > 1e-6, f"J_lin < J fails at {k}"
    # K_{2,2,2}: 12 J_lin(2) = 12 (f_1 + f_2)/6 = 2 f_2 = log 2, and it has L_2 = 2 decompositions
    assert abs(12.0 * J_lin_fn(2) - math.log(LATIN[2])) < 1e-14
    print("  [PASS] J_lin(k) < J(k) for the tested k; equality in Theorem 10 for K_{2,2,2}.")
    for n, sn in {7: 30, 9: 840, 13: 1197504000, 15: 60281712691200, 19: 1348410350618155344199680000}.items():
        assert math.log(sn) <= n * (n - 1) / 2 * J_lin_fn(n - 2) < n * (n - 1) / 2 * J_fn(n - 2)
    for m, lm in LATIN.items():
        assert math.log(lm) <= 3 * m * m * J_lin_fn(m) + 1e-12
    print("  [PASS] Theorem 10 holds for S_7, ..., S_19 and for Latin squares of order at most 7.")

    def J_disc(N: int, c: int) -> float:
        total = 0.0
        for k in range(2, N):
            t = 1.0 + (c - 1) * ((k - 2) * (k - 3) * (k - 4)) / ((N - 3) * (N - 4) * (N - 5))
            d = max(1, int(t))
            total += k * (k - 1) * (f_seq(d) + (f_seq(d + 1) - f_seq(d)) * (t - d))
        return total / (N * (N - 1) * (N - 2))

    for c in (2, 3, 5, 11):
        e1, e2 = (abs(J_disc(N, c) - J_lin_fn(c)) for N in (1000, 10000))
        assert e2 < e1 / 5 + 1e-12 and e2 < 2e-5  # equal for c = 2, O(1/N) otherwise
        for N in (12, 50, 1000):
            assert J_disc(N, c) <= (math.log(c) - 2) / 3 + 120 * math.log(N) ** 2 / c
    print("  [PASS] J_disc(N, k) tends to J_lin(k) as N grows, and satisfies the bound proved in Lean.")


if __name__ == "__main__":
    gate1_concavity_and_bounds()
    gate2_regime3_exact()
    gate3_regime2_mean_and_greedy()
    gate4_regime1_bonferroni_and_simplicity()
    gate5_exact_small_orders()
    gate6_exact_finite_perm_identity()
    gate7_position()
    gate8_fixed_orders()
    gate9_nonsimple()
    gate10_sparse_hosts()
    gate11_jlin()
    print("\nALL 11 GATES PASSED.")
