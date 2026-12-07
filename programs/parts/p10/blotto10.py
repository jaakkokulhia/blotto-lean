#!/usr/bin/env python3
"""Checks for the note on the value of the discrete Colonel Blotto game in the range l <= 0.
Python 3, standard library only:  python3 blotto10.py  (writes blotto10.json; the environment
variables BMAX, KMAX, BMAX2 and AMAX set the ranges of parts 1 to 3).
Player A has A units, player B has B < A units, K battlefields.  With C = K(B+1) - A and
l = A - (K-1)(B+1) the range treated is l <= 0, i.e. C >= B + 1, with 2C < KB (B even) or
2C < K(B+1) (B odd), and K >= 3.  A pure strategy of A is described by its deficits c_k in [1, B]
(parts B + 1 - c_k) with sum C, the other battlefields receiving B + 1; a pure strategy of B is a
partition of B.  The value is 1 - D/K^2.
Part 1 builds, for every game with B <= BMAX and K <= KMAX, the strategies of the note for both
players and computes by dynamic programming over all partitions of the opponent's units the
payoff each guarantees.
Part 2 checks every base strategy and block for B <= BMAX2 against its certificate (Lemma 4).
Part 3 checks the stored exact values against the formula and recomputes those with A <= AMAX.
Part 4 checks the stored strategies for the lower edge with C >= B + 6, Part 5 the stored
strategies with the staircase pair weights for the same edge, Part 6 the strategies of
Proposition 4 for B <= BMAX6, and Part 7 the induction on N of Section 7.5: the configurations
of Proposition 6 for w <= WPL7, the steps of Proposition 5 from them while N <= NSTEP7, the
strategies they define for N <= NFULL7, and the ramp of Lemma 15 for N <= NRAMP7 (environment
variables).
Every step stops with an error if a check fails."""
import json
import math
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import families as fam


def H(s, B):
    return 2 * (s > B + 1) + (s == B + 1)


def sign(t):
    return (t > 0) - (t < 0)


def regime(B, C, K):
    if B % 2 == 0:
        return 'I'
    if C % 2 == 1 and 2 * C < 3 * (B + 1):
        return 'III'
    if (C - K) % 2 == 1 and 2 * C > (K - 1) * (B + 1):
        return 'IV'
    return 'II'


def D_formula(B, C, K):
    if B % 2 == 0:
        return F(4 * C, B + 2)
    r = regime(B, C, K)
    if r == 'III':
        return F(4 * ((B - 2) * C + 3), (B - 1) * (B + 1))
    if r == 'IV':
        return F(4 * ((B + 2) * C - (K - 1)), (B + 1) * (B + 3))
    return F(4 * B * C, (B + 1) ** 2)


def in_range(B, C, K):
    if C < B + 1 or K < 3:
        return False
    return 2 * C < K * B if B % 2 == 0 else 2 * C < K * (B + 1)


# ---------------------------------------------------------------- player A: base + blocks
def plan_A(B, C, K):
    """returns (base component, base parts, list of block components)"""
    if B % 2 == 0:
        def base_for(C0, room):
            if C0 == B + 1 and room >= 2:
                return fam.odd_pairs(B)
            if C0 % 2 == 0 and B + 2 <= C0 and 2 * C0 < 3 * B and room >= 3:
                return fam.core3_even(B, C0)
            if C0 % 2 == 1 and B + 3 <= C0 and 2 * C0 < 3 * B and room >= 3:
                return fam.three_odd(B, C0)
            if C0 % 2 == 0 and B + 2 <= C0 <= 2 * B + 2 and room >= 4:
                return fam.four_even(B, C0)
            if C0 % 2 == 1 and B + 3 <= C0 <= 2 * B + 1 and room >= 4:
                return fam.four_odd(B, C0)
            return None
        for m in range(0, K // 2 + 1):
            for e in range(m + 1):          # e E-blocks (sum B), m - e pair blocks (sum B + 2)
                C0 = C - e * B - (m - e) * (B + 2)
                b = base_for(C0, K - 2 * m)
                if b:
                    return b[0], b[1], [fam.block_E(B)] * e + [fam.block_even_pair(B)] * (m - e)
        raise AssertionError(('no plan', B, C, K))
    N = (B + 1) // 2
    r = regime(B, C, K)
    if r == 'III':
        L = C - B
        if L == 2:
            b = fam.iii_two(B, C)
        elif L == 4:
            b = fam.iii_four(B, C)
        else:
            b = fam.lower_edge_strategy(B, C)          # Theorem 2
        return b[0], b[1], []
    if r == 'IV':
        K0 = 3 if K % 2 else 4
        m = (K - K0) // 2
        C0 = C - m * 2 * N
        b = fam.iv3(B, C0) if K0 == 3 else fam.iv4(B, C0)
        return b[0], b[1], [fam.block_odd(B)] * m
    if C % 2 == 0:                                       # regime II, even number of odd parts
        for m in range(0, K // 2 + 1):
            C0 = C - m * 2 * N
            if C0 == 2 * N and 2 + 2 * m <= K:
                return fam.block_odd(B), 2, [fam.block_odd(B)] * m
            if 2 * N <= C0 <= 4 * N and 4 + 2 * m <= K:
                b = fam.four_odd_even(B, C0)
                return b[0], b[1], [fam.block_odd(B)] * m
        raise AssertionError(('no plan II even', B, C, K))
    for m in range(0, K // 2 + 1):                       # regime II, odd number of odd parts
        C0 = C - m * 2 * N
        if C0 == 3 * N and N % 2 and 3 + 2 * m <= K:
            b = fam.five_odd(B, C0)                      # h = 0: three parts
            return b[0], 3, [fam.block_odd(B)] * m
        if 3 * N <= C0 <= 5 * N and 5 + 2 * m <= K:
            b = fam.five_odd(B, C0)
            return b[0], b[1], [fam.block_odd(B)] * m
    raise AssertionError(('no plan II odd', B, C, K))


def check_component(comp, B, maxparts):
    assert all(p > 0 for p, _ in comp) and sum(p for p, _ in comp) == 1
    sums = set()
    for p, parts in comp:
        assert len(parts) <= maxparts and all(1 <= c <= B for c in parts), (parts, B, maxparts)
        sums.add(sum(parts))
    assert len(sums) == 1, sums
    return sums.pop()


def marginal(comp, B):
    """expected number of deficits equal to v, v = 0..B (entry 0 unused)"""
    M = [F(0)] * (B + 1)
    for p, parts in comp:
        for c in parts:
            M[c] += p
    return M


def shortfall(comp, B):
    """delta(t) = sum_v M(v) H(v + t), t = 0..B"""
    M = marginal(comp, B)
    return [sum(M[v] * H(v + t, B) for v in range(1, B + 1) if M[v]) for t in range(B + 1)]


def best_sum(h, n, K, maximise):
    """max (or min) of h(t_1) + ... + h(t_K) over nonnegative integers with t_1 + ... + t_K = n"""
    pick = max if maximise else min
    cur = list(h[:n + 1])
    for _ in range(K - 1):
        cur = [pick(cur[s - t] + h[t] for t in range(s + 1)) for s in range(n + 1)]
    return cur[n]


def check_A(B, C, K):
    plan = plan_A(B, C, K)
    if plan is None:
        return None
    base, bparts, blocks = plan
    total = check_component(base, B, bparts)
    for blk in blocks:
        total += check_component(blk, B, 2)
    assert total == C and bparts + 2 * len(blocks) <= K
    M = marginal(base, B)
    for blk in blocks:
        M = [a + b for a, b in zip(M, marginal(blk, B))]
    E = sum(M)                                         # expected number of deficits
    # payoff to A against a part t of B, in the original form: sum over A's K parts a of
    # sign(a - t), the parts being B + 1 - v (expected number M(v)) and B + 1 (expected K - E)
    g = [sum(M[v] * sign(B + 1 - v - t) for v in range(1, B + 1)) + (K - E)
         for t in range(B + 1)]
    worst = best_sum(g, B, K, False)                   # B's best reply, units of 1/K^2
    return K * K - worst                               # the D that A guarantees


def superadditive(h, B):
    return all(h[s] + h[t] <= h[s + t] for s in range(1, B + 1) for t in range(s, B + 1 - s))


# ---------------------------------------------------------------- player B
def eta(B, C, K):
    """B's strategy as a list of (probability, partition of B)"""
    if B % 2 == 0:
        n = B // 2
        return [(F(1, n + 1), (B - 2 * i, 2 * i)) for i in range(n + 1)]
    n = (B - 1) // 2
    up = [(F(2 * n + 2 - s if s % 2 == 0 else s + 1, (n + 1) * (n + 2)), (B - s, s))
          for s in range(n + 1)]
    if n == 0:                                         # B = 1: regime II, and eta_GL = eta_up
        return up
    low = [(F(2 * n - s if s % 2 == 0 else s - 1, n * (n + 1)), (B - s, s)) for s in range(n + 1)]
    r = regime(B, C, K)
    if r == 'III':
        return low
    if r == 'IV':
        return up
    a = F(n, 2 * (n + 1))
    return [(a * p, b) for p, b in low] + [((1 - a) * p, b) for p, b in up]


def check_B(B, C, K):
    Y = [(p, b) for p, b in eta(B, C, K) if p]
    assert sum(p for p, _ in Y) == 1 and all(sum(b) == B for _, b in Y)
    A = K * (B + 1) - C
    # payoff to A of the allocation a against Y, in the original form: sum_l sign(a - b_l)
    g = [sum(p * sum(sign(a - b) for b in parts + (0,) * (K - len(parts))) for p, parts in Y)
         for a in range(A + 1)]
    best = best_sum(g, A, K, True)                    # A's best reply, units of 1/K^2
    return K * K - best                                # the D that B guarantees


# ---------------------------------------------------------------- part 2: the base strategies alone
def base_checks(BMAX):
    """every base strategy for every C for which it is used, and the blocks, checked against
    their certificates (independent of K)"""
    cnt = {}
    def note(name):
        cnt[name] = cnt.get(name, 0) + 1
    for B in range(1, BMAX + 1):
        N = (B + 1) // 2
        cases = []
        if B % 2 == 0:
            cases.append(('odd pairs', B + 1, fam.odd_pairs, 'lin'))
            for C in range(B + 2, 2 * B + 3):
                if C % 2 == 0 and 2 * C < 3 * B:
                    cases.append(('three even', C, fam.core3_even, 'lin'))
                if C % 2 == 1 and C >= B + 3 and 2 * C < 3 * B:
                    cases.append(('three odd', C, fam.three_odd, 'lin'))
                if C % 2 == 0:
                    cases.append(('four even', C, fam.four_even, 'lin'))
                if C % 2 == 1 and B + 3 <= C <= 2 * B + 1:
                    cases.append(('four odd', C, fam.four_odd, 'lin'))
        else:
            for C in range(2 * N, 4 * N + 1, 2):
                cases.append(('four odd-even', C, fam.four_odd_even, 'lin'))
            for C in range(3 * N, 5 * N + 1):
                if C % 2:
                    cases.append(('five odd', C, fam.five_odd, 'lin'))
            for C in range(2 * N + 2, 3 * N, 2):
                cases.append(('IV three', C, fam.iv3, 'sup3'))
            for C in range(3 * N + 1, 4 * N):
                if C % 2:
                    cases.append(('IV four', C, fam.iv4, 'sup4'))
            if 2 * (B + 2) < 3 * (B + 1):
                cases.append(('III two', B + 2, fam.iii_two, 'supIII'))
            if 2 * (B + 4) < 3 * (B + 1):
                cases.append(('III four', B + 4, fam.iii_four, 'supIII'))
        for name, C, f, cert in cases:
            comp, mp = f(B, C) if f is not fam.odd_pairs else f(B)
            assert check_component(comp, B, mp) == C, (name, B, C)
            d = shortfall(comp, B)
            if cert == 'lin':
                D = F(4 * C, B + 2) if B % 2 == 0 else F(4 * B * C, (B + 1) ** 2)
                assert all(d[t] * B <= D * t for t in range(B + 1)) and d[0] == 0, (name, B, C)
            else:
                K0 = {'sup3': 3, 'sup4': 4, 'supIII': 3}[cert]
                D = D_formula(B, C, K0)
                assert d[B] == D and d[0] == 0 and superadditive(d, B), (name, B, C)
            note(name)
    blocks = (('E-block', fam.block_E), ('pair block', fam.block_even_pair),
              ('odd block', fam.block_odd))
    for name, blk in blocks:
        for B in range(1, BMAX + 1):
            if (B % 2 == 0) != (name == 'odd block'):
                comp = blk(B)
                s = check_component(comp, B, 2)
                d = shortfall(comp, B)
                slope = F(4 * s, B * (B + 2)) if B % 2 == 0 else F(4, B + 1)
                assert all(d[t] == slope * t for t in range(B + 1)), (name, B)
                note(name)
    return cnt


# ---------------------------------------------------------------- part 3: exact values
def parts(n, K, top=None):
    if top is None:
        top = n
    if K == 0:
        return [()] if n == 0 else []
    return [(g,) + r for g in range(min(n, top), -1, -1) for r in parts(n - g, K - 1, g)]


def entry(a, b):
    return sum(sign(x - y) for x in a for y in b)


def solve_game(G):
    """value and optimal strategies of the zero-sum game with integer matrix G (row player
    maximises): simplex method, Bland's rule, fraction-free pivoting on
    max sum w s.t. sum_j (G_ij + s) w_j <= 1, w >= 0"""
    r, c = len(G), len(G[0])
    s = 1 - min(min(row) for row in G)
    T = [[G[i][k] + s for k in range(c)] + [int(k == i) for k in range(r)] + [1] for i in range(r)]
    z = [-1] * c + [0] * r + [0]
    basis = [c + i for i in range(r)]
    d = 1
    while True:
        col = next((k for k in range(c + r) if z[k] < 0), None)
        if col is None:
            break
        best = None
        for i in range(r):
            if T[i][col] > 0:
                key = (F(T[i][-1], T[i][col]), basis[i])
                if best is None or key < best[0]:
                    best = (key, i)
        p = best[1]
        P, rowp = T[p][col], T[p]
        for i in range(r):
            if i != p:
                g = T[i][col]
                if g:
                    T[i] = [(P * a - g * b) // d for a, b in zip(T[i], rowp)]
                else:
                    T[i] = [(P * a) // d for a in T[i]]
        g = z[col]
        z = [(P * a - g * b) // d for a, b in zip(z, rowp)]
        d = P
        basis[p] = col
    W = F(z[-1], d)
    w = [F(0)] * c
    for i, b in enumerate(basis):
        if b < c:
            w[b] = F(T[i][-1], d)
    return 1 / W - s, [F(z[c + i], d) / W for i in range(r)], [wk / W for wk in w]


def profile(P, mix, top):
    h = [F(0)] * (top + 1)
    for a, q in zip(P, mix):
        if q:
            for t in range(top + 1):
                h[t] += q * sum(sign(ak - t) for ak in a)
    return h


def value(A, B, K):
    """certified value: restricted games solved exactly and enlarged by best replies; the final
    strategies are checked against every pure strategy"""
    X, Y = parts(A, K), parts(B, K)
    cache = {}

    def m(i, k):
        if (i, k) not in cache:
            cache[(i, k)] = entry(X[i], Y[k])
        return cache[(i, k)]

    R, Cs = {0, len(X) - 1}, {0, len(Y) - 1}
    while True:
        Rl, Cl = sorted(R), sorted(Cs)
        v, xr, yr = solve_game([[m(i, k) for k in Cl] for i in Rl])
        x, y = [F(0)] * len(X), [F(0)] * len(Y)
        for i, q in zip(Rl, xr):
            x[i] = q
        for k, q in zip(Cl, yr):
            y[k] = q
        g = [-t for t in profile(Y, y, A)]
        h = profile(X, x, B)
        row = [sum(g[t] for t in a) for a in X]
        col = [sum(h[t] for t in b) for b in Y]
        newr = [i for i in range(len(X)) if row[i] > v and i not in R]
        newc = [k for k in range(len(Y)) if col[k] < v and k not in Cs]
        if not newr and not newc:
            break
        R |= set(sorted(newr, key=lambda i: -row[i])[:8])
        Cs |= set(sorted(newc, key=lambda k: col[k])[:8])
    assert sum(x) == 1 and sum(y) == 1 and min(x) >= 0 and min(y) >= 0
    assert max(row) == v == min(col)
    return v / (K * K)


STORED = {3: ['mid_K3.json', 'vals_K3_61_80.json'], 4: ['mid_K4.json'], 5: ['mid_K5.json'],
          6: ['mid_K6.json'], 7: ['vals_K7_14_63.json'], 8: ['vals_K8_16_64.json']}


def stored_values():
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
    for K, files in STORED.items():
        for fn in files:
            for key, val in json.load(open(os.path.join(here, fn))).items():
                A, B = map(int, key.split(','))
                yield K, A, B, F(val['v'] if isinstance(val, dict) else val)


# ---------------------------------------------------------------- part 4: regime III, C >= B + 6
def lower_edge_structure(comp, B, C):
    """Proposition 3: one odd and one even deficit or three odd deficits; a_k = A0 + b_{N+1-k}
    for 2 <= k <= N - 1 and a_1 = 2 a_N - A0.  Returns a_N - A0."""
    N, r = (B + 1) // 2, (C - B) // 2
    for p, parts in comp:
        assert (len(parts), sum(c % 2 for c in parts)) in ((2, 1), (3, 3)), parts
    M = marginal(comp, B)
    A0 = F(6 * (r - 1), N * (N - 1))
    a = [None] + [M[2 * k - 1] for k in range(1, N + 1)]
    b = [M[2 * j] for j in range(N)] + [F(0)]
    assert all(a[k] == A0 + b[N + 1 - k] for k in range(2, N)) and a[1] == 2 * a[N] - A0
    return a[N] - A0


def iii_certificates():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'data', 'iii_certificates.json')))
    done, eps = [], 0
    for key, cert in data.items():
        B, C = map(int, key.split(','))
        assert B % 2 == 1 and C % 2 == 1 and C >= B + 6 and 2 * C < 3 * (B + 1)
        comp = []
        for (kind, v), w in cert:
            w = F(w)
            assert w > 0
            if kind == 'P':
                assert v % 2 == 1 and C - B + 1 <= v <= B
                comp.append((w, (v, C - v)))
            else:
                assert v % 2 == 1 and 1 <= v <= B
                comp.extend((w * p, ps) for p, ps in fam.add(v, fam.pair(C - v, B, 'oo')))
        assert check_component(comp, B, 3) == C
        eps += lower_edge_structure(comp, B, C) != 0
        d = shortfall(comp, B)
        assert d[0] == 0 and d[B] == D_formula(B, C, 3) and superadditive(d, B), (B, C)
        done.append((B, C))
    return done, eps


def staircase_certificates(name='iii_staircase.json'):
    """strategies with the staircase pair weights (families.staircase) and stored triples"""
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'data', name)))
    done, heights, most, unimodal = [], {}, 0, 0
    for key, cert in data.items():
        B, C = map(int, key.split(','))
        assert B % 2 == 1 and C % 2 == 1 and C >= B + 6 and 2 * C < 3 * (B + 1)
        N, r = (B + 1) // 2, (C - B) // 2
        A0 = F(6 * (r - 1), N * (N - 1))
        beta, H = fam.staircase(B, C)
        comp, pairs = [], {}
        for (kind, *v), w in cert:
            w = F(w)
            assert w > 0
            if kind == 'P':
                assert len(v) == 1 and v[0] % 2 == 1 and C - B + 1 <= v[0] <= B
                pairs[(C - v[0]) // 2] = w
                comp.append((w, (v[0], C - v[0])))
            else:
                assert kind == 'T' and len(v) == 3 and all(c % 2 == 1 for c in v)
                comp.append((w, tuple(v)))
        assert pairs == {j: A0 * beta[j] for j in range(N + 1) if beta[j]}, (B, C)
        assert check_component(comp, B, 3) == C and lower_edge_structure(comp, B, C) == 0
        d = shortfall(comp, B)
        assert d[0] == 0 and d[B] == D_formula(B, C, 3) and superadditive(d, B), (B, C)
        heights[H] = heights.get(H, 0) + 1
        most = max(most, len(comp) - len(pairs))
        c = -(-N // 2)                                 # the hypothesis of Lemma 13
        unimodal += (all(beta[j] <= beta[j + 1] for j in range(c))
                     and all(beta[j] >= beta[j + 1] for j in range(c, N)))
        done.append((B, C))
    return done, heights, most, unimodal


# ---------------------------------------------------------------- part 7: induction on N
def check_index_config(N, w, tri, ivs, full=True):
    """an index configuration (Section 7.5): good intervals adding up to beta, triples with index
    sum N + w + 2 and marginal 1 + beta_{N+1-k} - beta_{N+w+1-k}; with full, also the strategy
    of A it defines (Proposition 3(b) and Lemma 4(b))"""
    assert w >= 2 and N >= 2 * w + 1
    for wt, u, v in ivs:
        assert wt > 0 and w + 1 <= u <= v <= N - 1 and fam.good_interval(N, u, v), (N, w, u, v)
    beta = fam.beta_of(N, ivs)
    S = N + w + 2
    t = [F(0)] * (N + 1)
    for wt, idx in tri:
        assert wt > 0 and sum(idx) == S and all(1 <= k <= N for k in idx), (N, w, idx)
        for k in idx:
            t[k] += wt
    g = lambda j: beta[j] if 0 <= j <= N else F(0)
    assert all(t[k] == 1 + g(N + 1 - k) - g(N + w + 1 - k) for k in range(1, N + 1)), (N, w)
    if full:
        B, C = 2 * N - 1, 2 * N + 2 * w + 1
        assert in_range(B, C, 3) and regime(B, C, 3) == 'III' and C >= B + 6
        A0 = F(6 * w, N * (N - 1))
        comp = [(A0 * beta[j], (C - 2 * j, 2 * j)) for j in range(N) if beta[j]]
        agg = {}
        for wt, idx in tri:
            key = tuple(sorted(2 * k - 1 for k in idx))
            agg[key] = agg.get(key, 0) + wt
        comp += [(A0 * wt, key) for key, wt in agg.items()]
        assert check_component(comp, B, 3) == C and lower_edge_structure(comp, B, C) == 0
        d = shortfall(comp, B)
        assert d[0] == 0 and d[B] == D_formula(B, C, 3) and superadditive(d, B), (B, C)


def check_beta_config(N, w, tri, beta, full=True):
    """a configuration given by its pair weights beta (Proposition 6(b)): triples with index sum
    N + w + 2 and marginal 1 + beta_{N+1-k} - beta_{N+w+1-k}; with full, also the strategy of A
    it defines, whose shortfall must be superadditive (Proposition 3(b) and Lemma 4(b))"""
    assert w >= 2 and N >= 2 * w + 2 and len(beta) == N + 1
    assert all(b >= 0 for b in beta) and all(beta[j] == 0 for j in range(w + 1)) and beta[N] == 0
    S = N + w + 2
    t = [F(0)] * (N + 1)
    for wt, idx in tri:
        assert wt > 0 and sum(idx) == S and all(1 <= k <= N for k in idx), (N, w, idx)
        for k in idx:
            t[k] += wt
    g = lambda j: beta[j] if 0 <= j <= N else F(0)
    assert all(t[k] == 1 + g(N + 1 - k) - g(N + w + 1 - k) for k in range(1, N + 1)), (N, w)
    if full:
        B, C = 2 * N - 1, 2 * N + 2 * w + 1
        assert in_range(B, C, 3) and regime(B, C, 3) == 'III' and C >= B + 6
        A0 = F(6 * w, N * (N - 1))
        comp = [(A0 * beta[j], (C - 2 * j, 2 * j)) for j in range(N) if beta[j]]
        agg = {}
        for wt, idx in tri:
            key = tuple(sorted(2 * k - 1 for k in idx))
            agg[key] = agg.get(key, 0) + wt
        comp += [(A0 * wt, key) for key, wt in agg.items()]
        assert check_component(comp, B, 3) == C and lower_edge_structure(comp, B, C) == 0
        d = shortfall(comp, B)
        assert d[0] == 0 and d[B] == D_formula(B, C, 3) and superadditive(d, B), (B, C)


def gamma_superadditive(N, beta):
    """Lemmas 14 and 15: Gamma(s) = sum_{x <= s} G(x) with G(2m) = beta_m + beta_{N-m} and
    G(2m+1) = beta_{m+1} + beta_{N-m} is superadditive on [0, 2N-1] (integer test after scaling)"""
    B = 2 * N - 1
    den = 1
    for b in beta:
        den = den * b.denominator // math.gcd(den, b.denominator)
    bi = [int(b * den) for b in beta] + [0] * 2
    G = [0] * (B + 1)
    for x in range(1, B + 1):
        m = x // 2
        G[x] = (bi[m] if x % 2 == 0 else bi[m + 1]) + bi[N - m]
    Gam = [0] * (B + 1)
    for x in range(1, B + 1):
        Gam[x] = Gam[x - 1] + G[x]
    return all(Gam[y + s] - Gam[y] >= Gam[s] for s in range(1, B + 1) for y in range(1, B - s + 1))


def stored_configs():
    """the stored strategies with the staircase pair weights (B <= 201) as index configurations,
    the intervals being the level sets of the staircase"""
    here = os.path.dirname(os.path.abspath(__file__))
    out = {}
    for key, cert in json.load(open(os.path.join(here, 'data', 'iii_staircase.json'))).items():
        B, C = map(int, key.split(','))
        N, w = (B + 1) // 2, (C - B) // 2 - 1
        A0 = F(6 * w, N * (N - 1))
        tri = [(F(wt) / A0, tuple((c + 1) // 2 for c in v)) for (kind, *v), wt in cert
               if kind == 'T']
        out[(w, N)] = (tri, fam.level_sets(fam.staircase(B, C)[0]))
    return out


def ramp(N, w):
    """Lemma 15: rho_j = max(0, N - w - j) for w + 1 <= j <= N - 1"""
    return [F(max(0, N - w - j)) if w + 1 <= j <= N - 1 else F(0) for j in range(N + 1)]


def induction_checks(WPL, NFULL, NSTEP, NRAMP):
    """Propositions 5 and 6 and Lemma 15: the configurations of Proposition 6 for w <= WPL and
    2w + 2 <= N <= 5w, the cores N = 2w + 1, and the configurations obtained from both by the step
    while N <= NSTEP (with the strategies themselves for N <= NFULL); one step from every stored
    strategy with B <= 61; and the ramp of Lemma 15 for every N <= NRAMP"""
    n_seed = n_full = n_steps = n_gamma = 0
    for w in range(2, WPL + 1):
        for N in range(2 * w + 1, 5 * w + 1):
            if N == 2 * w + 1:
                N0, tri, ivs = fam.core_seed(w)
                check_index_config(N, w, tri, ivs, full=False)
                Nc, tric, ivsc = fam.step(N, w, tri, ivs)
            else:
                d, p, q = fam.pl_params(w, N)
                assert p > 0 and q > 0
                u = fam.pl_potential(w, N)
                assert all(x >= 0 for x in u[1:])
                tri, beta, ivs_next = fam.pl_seed(w, N)
                assert all(beta[j] == p + q * max(0, N - w - j) for j in range(w + 1, N))
                check_beta_config(N, w, tri, beta, full=N <= NFULL)
                n_full += N <= NFULL
                if N <= NRAMP:
                    assert gamma_superadditive(N, beta)
                    n_gamma += 1
                N2 = N + 3 * w
                assert all(wt > 0 and fam.good_interval(N2, a, b) for wt, a, b in ivs_next)
                b2 = fam.beta_of(N2, ivs_next)
                assert all(b2[j] == (beta[j - 2 * w] if 1 <= j - 2 * w <= N else 0)
                           for j in range(N2 + 1))
                n_seed += 1
                Nc, tric, ivsc = fam.step(N, w, tri, ivs_next, shifted=True)
            while Nc <= NSTEP:
                check_index_config(Nc, w, tric, ivsc, full=Nc <= NFULL)
                n_steps += 1
                n_full += Nc <= NFULL
                Nc, tric, ivsc = fam.step(Nc, w, tric, ivsc)
    stored = stored_configs()
    for (w, N), (tri, ivs) in stored.items():
        check_index_config(N, w, tri, ivs, full=False)
        if 2 * N - 1 <= 61:
            N2, tri2, ivs2 = fam.step(N, w, tri, ivs)
            check_index_config(N2, w, tri2, ivs2)
            n_steps += 1
    n_ramp = 0
    for N in range(6, NRAMP + 1):
        for w in range(2, (N - 2) // 2 + 1):
            assert gamma_superadditive(N, ramp(N, w)), (N, w)
            n_ramp += 1
    return {'seeds': n_seed, 'WPL': WPL, 'full': n_full, 'NFULL': NFULL, 'steps': n_steps,
            'NSTEP': NSTEP, 'gamma': n_gamma, 'ramps': n_ramp, 'NRAMP': NRAMP,
            'stored_configs': len(stored)}


def windowed_checks(BMAX):
    """Proposition 4 for every odd w >= 3 and h >= 2 with B = 6hw - 1 <= BMAX"""
    done = []
    for w in range(3, BMAX, 2):
        for h in range(2, BMAX):
            B = 6 * h * w - 1
            if B > BMAX:
                break
            C = B + 2 * (w + 1)
            comp, mp = fam.windowed(B, C)
            assert in_range(B, C, 3) and regime(B, C, 3) == 'III'
            assert check_component(comp, B, mp) == C and lower_edge_structure(comp, B, C) == 0
            d = shortfall(comp, B)
            assert d[0] == 0 and d[B] == D_formula(B, C, 3) and superadditive(d, B), (B, C)
            done.append((B, C))
    return done


# ---------------------------------------------------------------- main
def main():
    t0 = time.time()
    out = {}
    BMAX, KMAX = int(os.environ.get('BMAX', 40)), int(os.environ.get('KMAX', 8))
    BMAX2 = int(os.environ.get('BMAX2', 100))
    AMAX = int(os.environ.get('AMAX', 30))
    BMAX6 = int(os.environ.get('BMAX6', 600))
    WPL7 = int(os.environ.get('WPL7', 30))
    NFULL7 = int(os.environ.get('NFULL7', 40))
    NSTEP7 = int(os.environ.get('NSTEP7', 150))
    NRAMP7 = int(os.environ.get('NRAMP7', 60))

    print(f'1. Both strategies against every pure strategy, B <= {BMAX}, 3 <= K <= {KMAX}',
          flush=True)
    count = {}
    for B in range(1, BMAX + 1):
        for K in range(3, KMAX + 1):
            for C in range(B + 1, K * (B + 1)):
                if not in_range(B, C, K):
                    continue
                D = D_formula(B, C, K)
                r = regime(B, C, K)
                assert check_B(B, C, K) == D, ('B side', B, C, K)
                got = check_A(B, C, K)
                assert got == D, ('A side', B, C, K, got, D)
                key = 'III, C >= B+6' if r == 'III' and C - B >= 6 else r
                count[key] = count.get(key, 0) + 1
    out['part1'] = {'BMAX': BMAX, 'KMAX': KMAX, 'counts': count, 'total': sum(count.values()),
                    'seconds': round(time.time() - t0)}
    print('  ', out['part1'], flush=True)

    t1 = time.time()
    print(f'2. Base strategies and blocks against their certificates, B <= {BMAX2}', flush=True)
    cnt = base_checks(BMAX2)
    out['part2'] = {'BMAX': BMAX2, 'counts': cnt, 'total': sum(cnt.values()),
                    'seconds': round(time.time() - t1)}
    print('  ', out['part2'], flush=True)

    t2 = time.time()
    print(f'3. Stored exact values against the formula; recomputation for A <= {AMAX}', flush=True)
    n_in = n_all = n_re = 0
    per, iii, seen = {}, [], []
    for K, A, B, v in stored_values():
        n_all += 1
        C = K * (B + 1) - A
        if not in_range(B, C, K):
            continue
        n_in += 1
        seen.append((B, K))
        r = regime(B, C, K)
        key = r if not (r == 'III' and C - B >= 6) else 'III, C >= B+6'
        per[key] = per.get(key, 0) + 1
        if key == 'III, C >= B+6':
            iii.append((B, K))
        assert K * K * (1 - v) == D_formula(B, C, K), (K, A, B)
        if A <= AMAX:
            assert value(A, B, K) == v, (K, A, B)
            n_re += 1
    out['part3'] = {'stored': n_all, 'in_range': n_in, 'per_regime': per,
                    'recomputed': n_re, 'AMAX': AMAX,
                    'K': sorted({k for _, k in seen}), 'BMAX_in_range': max(b for b, _ in seen),
                    'III_BMAX': max(b for b, _ in iii), 'III_K': sorted({k for _, k in iii}),
                    'seconds': round(time.time() - t2)}
    print('  ', out['part3'], flush=True)

    t3 = time.time()
    print('4. Stored strategies for the lower edge with C >= B + 6', flush=True)
    done, eps = iii_certificates()
    top = max(b for b, _ in done)
    allpairs = [(B, C) for B in range(11, top + 1, 2) for C in range(B + 6, 3 * ((B + 1) // 2), 2)]
    assert sorted(done) == sorted(allpairs)
    out['part4'] = {'certificates': len(done), 'BMAX': top, 'eps_nonzero': eps,
                    'seconds': round(time.time() - t3)}
    print('  ', out['part4'], flush=True)

    t4 = time.time()
    print('5. Strategies with the staircase pair weights for the lower edge with C >= B + 6',
          flush=True)
    done, heights, most, unimodal = staircase_certificates()
    top5 = max(b for b, _ in done)
    allpairs = [(B, C) for B in range(11, top5 + 1, 2) for C in range(B + 6, 3 * ((B + 1) // 2), 2)]
    assert sorted(done) == sorted(allpairs)
    out['part5'] = {'certificates': len(done), 'BMAX': top5,
                    'heights': {str(h): c for h, c in sorted(heights.items())},
                    'most_triples': most, 'lemma13': unimodal, 'seconds': round(time.time() - t4)}
    print('  ', out['part5'], flush=True)

    t5 = time.time()
    print(f'6. The strategies of Proposition 4, B <= {BMAX6}', flush=True)
    wd = windowed_checks(BMAX6)
    out['part6'] = {'cases': len(wd), 'BMAX': BMAX6, 'largest_B': max(b for b, _ in wd),
                    'beyond_certificates': sum(b > max(top, top5) for b, _ in wd),
                    'seconds': round(time.time() - t5)}
    print('  ', out['part6'], flush=True)

    t6 = time.time()
    print('7. Induction on N: the configurations of Proposition 6 and the steps',
          flush=True)
    res7 = induction_checks(WPL7, NFULL7, NSTEP7, NRAMP7)
    res7['seconds'] = round(time.time() - t6)
    out['part7'] = res7
    print('  ', out['part7'], flush=True)
    out['seconds'] = round(time.time() - t0)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(out, open(os.path.join(here, 'blotto10.json'), 'w'), indent=1)
    print(f'all checks passed ({out["seconds"]} s)')


if __name__ == '__main__':
    main()
