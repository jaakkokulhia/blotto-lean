#!/usr/bin/env python3
"""Exact values of the discrete Colonel Blotto game, for the note on Theorem 5 of
Dziubinski (2025) and its exceptional cases.  Python 3, standard library only:
    python3 blotto7.py            (writes blotto7.json)
Player A has A units, player B has B < A units, K battlefields; each allocates all its units
as nonnegative integers; A receives (1/K) sum_i sign(x_i - y_i).  By Lemma 1 of the note the
value equals that of the Lotto form, whose pure strategies are the multisets of K parts
(partitions of A or B into at most K parts) and whose payoff is (1/K^2) sum_{k,l} sign(a_k - b_l).
Payoffs are kept as the integers sum_{k,l} sign(a_k - b_l), i.e. in units of 1/K^2.
Every value is certified: optimal mixed strategies of both players are verified, in exact
integer arithmetic, against every pure strategy of the opponent."""
import json
import os
import sys
import time
from fractions import Fraction as F


def parts(n, K, top=None):
    """the partitions of n into at most K parts, as nonincreasing K-tuples"""
    if top is None:
        top = n
    if K == 0:
        return [()] if n == 0 else []
    return [(f,) + r for f in range(min(n, top), -1, -1) for r in parts(n - f, K - 1, f)]


def entry(a, b):
    return sum((x > y) - (x < y) for x in a for y in b)


def lotto(A, B, K):
    X, Y = parts(A, K), parts(B, K)
    return X, Y, [[entry(a, b) for b in Y] for a in X]


# ------------------------------------------------------------------ exact simplex, integer pivoting
def solve_game(G):
    """value and optimal strategies of the zero-sum game with integer matrix G (row player
    maximises), by the simplex method with Bland's rule and integer (fraction-free) pivoting on
        max sum_j w_j  s.t.  sum_j (G_ij + s) w_j <= 1,  w >= 0."""
    r, c = len(G), len(G[0])
    s = 1 - min(min(row) for row in G)
    T = [[G[i][j] + s for j in range(c)] + [int(k == i) for k in range(r)] + [1] for i in range(r)]
    z = [-1] * c + [0] * r + [0]
    basis = [c + i for i in range(r)]
    d = 1
    while True:
        col = next((j for j in range(c + r) if z[j] < 0), None)
        if col is None:
            break
        best = None
        for i in range(r):
            if T[i][col] > 0:
                key = (F(T[i][-1], T[i][col]), basis[i])
                if best is None or key < best[0]:
                    best = (key, i)
        if best is None:
            raise ValueError('unbounded')
        p = best[1]
        P, rowp = T[p][col], T[p]
        for i in range(r):
            if i != p:
                f = T[i][col]
                if f:
                    T[i] = [(P * a - f * b) // d for a, b in zip(T[i], rowp)]
                else:
                    T[i] = [(P * a) // d for a in T[i]]
        f = z[col]
        z = [(P * a - f * b) // d for a, b in zip(z, rowp)]
        d = P
        basis[p] = col
    W = F(z[-1], d)                       # optimal sum w = 1 / (value + s)
    w = [F(0)] * c
    for i, b in enumerate(basis):
        if b < c:
            w[b] = F(T[i][-1], d)
    u = [F(z[c + i], d) for i in range(r)]
    y = [wj / W for wj in w]
    x = [ui / W for ui in u]
    return 1 / W - s, x, y


def sign(t):
    return (t > 0) - (t < 0)


def profile(P, mix, top):
    """f(t) = sum over strategies a of mix(a) * sum_k sign(a_k - t), for t = 0..top"""
    f = [F(0)] * (top + 1)
    for a, q in zip(P, mix):
        if q:
            for t in range(top + 1):
                f[t] += q * sum(sign(ak - t) for ak in a)
    return f


def payoffs(X, Y, x, y, A, B):
    """the payoff of every pure strategy of A against y and of every pure strategy of B against x"""
    g = [-h for h in profile(Y, y, A)]            # g(t) = sum_j y_j sum_l sign(t - b_jl)
    h = profile(X, x, B)
    return [sum(g[t] for t in a) for a in X], [sum(h[t] for t in b) for b in Y]


def value(A, B, K):
    """certified value (a Fraction, in units of the payoff) and optimal Lotto strategies of both
    players; restricted games are solved exactly and enlarged by best replies (double oracle),
    and the final strategies are checked against every pure strategy of the opponent"""
    X, Y = parts(A, K), parts(B, K)
    cache = {}

    def m(i, j):
        if (i, j) not in cache:
            cache[(i, j)] = entry(X[i], Y[j])
        return cache[(i, j)]

    R, C = {0, len(X) - 1}, {0, len(Y) - 1}
    while True:
        Rl, Cl = sorted(R), sorted(C)
        v, xr, yr = solve_game([[m(i, j) for j in Cl] for i in Rl])
        x, y = [F(0)] * len(X), [F(0)] * len(Y)
        for i, q in zip(Rl, xr):
            x[i] = q
        for j, q in zip(Cl, yr):
            y[j] = q
        row, col = payoffs(X, Y, x, y, A, B)
        newr = [i for i in range(len(X)) if row[i] > v and i not in R]
        newc = [j for j in range(len(Y)) if col[j] < v and j not in C]
        if not newr and not newc:
            break
        R |= set(sorted(newr, key=lambda i: -row[i])[:8])
        C |= set(sorted(newc, key=lambda j: col[j])[:8])
    # certificate: sums, signs, and both guarantees against every pure strategy
    assert sum(x) == 1 and sum(y) == 1 and min(x) >= 0 and min(y) >= 0
    assert max(row) == v == min(col)
    return v / (K * K), (X, x), (Y, y)


# ------------------------------------------------------------- the formulas of Dziubinski (2025)
def thm2(A, B, K):
    R = A % K
    return F(A - B, A) - F(B, A) * F(R * (K - R), (A - R) * (A + K - R))


def thm5(A, B, K, pick):
    R = A % K
    return thm2(A, B, K) + F(pick(R, K - R), (A - R) * (A + K - R))


def in_thm2(A, B, K):
    q = A // K
    return A > K and A % K and B % 2 == 0 and 2 * q <= B <= K * q and B < A


def in_thm5(A, B, K):
    q = A // K
    return (A > K and A % K and B % 2 == 1 and 2 * q < B <= K * q and B < A
            and not (K == 3 and A in (7, 13, 19)))


def strategy_text(P, mix):
    return [[list(a), str(q)] for a, q in zip(P, mix) if q]


def main():
    t0 = time.time()
    out = {}

    print('1. The smallest case of Theorem 5: (A, B, K) = (4, 3, 3)')
    X, Y, M = lotto(4, 3, 3)
    a, b = X.index((2, 1, 1)), Y.index((2, 1, 0))
    assert min(M[a]) == M[a][b] == max(M[i][b] for i in range(len(X))) == 2    # a saddle point
    v = F(M[a][b], 9)
    assert in_thm5(4, 3, 3) and v == F(2, 9)
    assert thm5(4, 3, 3, max) == F(5, 18) and thm5(4, 3, 3, min) == v
    out['small'] = {'matrix': M, 'rows': [list(r) for r in X], 'cols': [list(c) for c in Y],
                    'value': str(v), 'printed': str(thm5(4, 3, 3, max))}
    print(f'   value {v}; Theorem 5 as printed gives {thm5(4, 3, 3, max)}')

    print('2. The six cases excepted from Theorem 5')
    out['exceptional'] = []
    for A, B in ((7, 5), (13, 9), (13, 11), (19, 13), (19, 15), (19, 17)):
        v, (X, x), (Y, y) = value(A, B, 3)
        out['exceptional'].append({'A': A, 'B': B, 'value': str(v),
                                   'corrected': str(thm5(A, B, 3, min)),
                                   'printed': str(thm5(A, B, 3, max)),
                                   'x': strategy_text(X, x), 'y': strategy_text(Y, y)})
        print(f'   (A, B) = ({A}, {B}): value {v}; corrected formula {thm5(A, B, 3, min)}')

    print('3. Theorems 2 and 5 against certified values')
    RANGE = {3: 49, 4: 37, 5: 31, 6: 27, 7: 24, 8: 22}
    rows, n2, n5, bad_printed, bad_corrected = [], 0, 0, [], []
    for K, AMAX in RANGE.items():
        for A in range(K + 1, AMAX + 1):
            for B in range(1, A):
                if not (in_thm2(A, B, K) or in_thm5(A, B, K)):
                    continue
                v = value(A, B, K)[0]
                if in_thm2(A, B, K):
                    n2 += 1
                    assert v == thm2(A, B, K), (A, B, K)
                else:
                    n5 += 1
                    if v != thm5(A, B, K, max):
                        bad_printed.append([A, B, K, str(v), str(thm5(A, B, K, max))])
                    if v != thm5(A, B, K, min):
                        bad_corrected.append([A, B, K])
                rows.append([A, B, K, str(v)])
        print(f'   K = {K}: A <= {AMAX} done ({time.time() - t0:.0f} s)', flush=True)
    assert not bad_corrected
    out['range'], out['n_thm2'], out['n_thm5'] = RANGE, n2, n5
    out['bad_printed'], out['values'] = bad_printed, rows
    out['bad_printed_all_unequal'] = all((A % K) * 2 != K for A, B, K, _, _ in bad_printed)
    eq = [r for r in rows if in_thm5(r[0], r[1], r[2]) and 2 * (r[0] % r[2]) == r[2]]
    assert len(bad_printed) == n5 - len(eq)
    print(f'   {n2} cases of Theorem 2 and {n5} of Theorem 5 certified; printed Theorem 5 fails in '
          f'{len(bad_printed)} (every case with 2R != K), the corrected one in none')

    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blotto7.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())


# ------------------------------------------------------------------ export for Lean (agent BL3)
def integer_weights(P, mix):
    """the support of a mixed strategy as (partition, natural weight), weights scaled by the lcm of
    the denominators and divided by their gcd"""
    from math import gcd
    sup = [(list(a), q) for a, q in zip(P, mix) if q]
    L = 1
    for _, q in sup:
        L = L * q.denominator // gcd(L, q.denominator)
    w = [int(q * L) for _, q in sup]
    g = 0
    for x in w:
        g = gcd(g, x)
    return [(a, x // g) for (a, _), x in zip(sup, w)]


def export(K, AMAX, path):
    """certified values and strategies of every case of Theorems 2 and 5 with this K, A <= AMAX"""
    cases = []
    for A in range(K + 1, AMAX + 1):
        for B in range(1, A):
            t2, t5 = in_thm2(A, B, K), in_thm5(A, B, K)
            if not (t2 or t5):
                continue
            v, (X, x), (Y, y) = value(A, B, K)
            target = thm2(A, B, K) if t2 else thm5(A, B, K, min)
            assert v == target, (A, B, K)
            cases.append({'A': A, 'B': B, 'K': K, 'thm': 2 if t2 else 5,
                          'p': v.numerator, 'q': v.denominator,
                          'xi': integer_weights(X, x), 'eta': integer_weights(Y, y)})
        print(f'   A = {A} done', flush=True)
    with open(path, 'w') as f:
        json.dump(cases, f)
    return cases
