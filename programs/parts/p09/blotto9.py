#!/usr/bin/env python3
"""Checks for 'The Value of the Non-Symmetric Discrete Colonel Blotto Game in the Lower Part of Its
Unsolved Range'.  Python 3, standard library only:   python3 blotto9.py   (writes blotto9.json)
Player A has A units, player B has B < A units, K battlefields; each allocates all its units as
nonnegative integers and A receives (1/K) sum_i sign(x_i - y_i).  The game is solved in its Lotto
form, whose pure strategies are partitions into at most K parts and whose payoff, kept here as the
integer S(a, b) = sum_{k,l} sign(a_k - b_l), is K^2 times the payoff.  Throughout l = A-(K-1)(B+1),
d = l + 1 and B = j d + s with 0 <= s <= l.
Part 1 checks, for every (l, j, s) in a range, the conditions of Lemma 3 for the strategies of
Theorem 1 and the closed forms used in Section 5; these do not depend on K.  Part 2 checks the
strategies of Theorem 1 and Proposition 1 against every allocation, by dynamic programming.  Part 3
computes values without using these strategies (restricted games solved by an exact simplex method
and enlarged by best replies) and compares them with Theorem 1 and Proposition 1.  Every step
stops with an error if a check fails."""
import json
import os
import sys
import time
from fractions import Fraction as F


def sign(t):
    return (t > 0) - (t < 0)


def f(u, d):
    """the step function of Section 4"""
    if u < 0:
        return 0
    return 2 * (-(-u // d)) + (u % d == 0)


def Dvalue(j, s, l):
    """the number D of Theorem 1"""
    if s < l:
        return F(4 * j, j + 1)
    return F(2 * j, j + 1) + F(2 * (j + 1), j + 2)


def strategies(A, B, K):
    """the strategies of Theorem 1 or Proposition 1 as (partition, integer weight) lists, and D"""
    l = A - (K - 1) * (B + 1)
    d = l + 1
    j, s = divmod(B, d)
    assert l >= 1 and j >= 1
    if K >= 3 and l == 1 and B == 3:                                   # Proposition 1
        X = [((4,) * (K - 1) + (1,), 3), ((4,) * (K - 3) + (3, 3, 3), 1)]
        Y = [((3,) + (0,) * (K - 1), 3), ((2, 1) + (0,) * (K - 2), 1)]
        return X, Y, F(9, 4)
    if s < l:                                                          # pi_i, in units 1/(j+1)
        wts = [(i, 2 if 2 * i < j else 1) for i in range(j // 2 + 1)]
    else:                                                              # tau_i, in units 1/W
        wts = [(i, j + 1 - i) for i in range(j + 1)]
    X = [((B + 1,) * (K - 2) + (B + 1 - i * d, l + i * d), w) for i, w in wts]
    Y = [((B - i * d, i * d) + (0,) * (K - 2), w) for i, w in wts]
    if s == l == 1 and K >= 3:                                         # the strategy eta'
        Y = [((B,) + (0,) * (K - 1), j + 2)]
        for m in range(1, j):
            Y.append(((2 * m + 1, 2 * (j - m)) + (0,) * (K - 2), theta(m, j)))
        Y.append(((2 * ((j + 1) // 2), 2 * (j // 2), 1) + (0,) * (K - 3), 1))
    return X, Y, Dvalue(j, s, l)


def theta(m, j):
    return max(m, 1) + (2 * m > j) + (2 * m > j + 1)


# ------------------------------------------------------------------ part 1: the certificates
def shortfall_A(X, B):
    """W * delta(t) for 0 <= t <= B, W the total weight of X"""
    return [sum(w * sum(1 - sign(a - t) for a in p) for p, w in X) for t in range(B + 1)]


def shortfall_B(Y, top):
    """W * e(t) for 0 <= t <= top"""
    return [sum(w * sum(1 - sign(t - b) for b in p) for p, w in Y) for t in range(top + 1)]


def superadditive(h, n):
    return all(h[a] + h[b] <= h[a + b] for a in range(1, n + 1) for b in range(a, n + 1 - a))


def subadditive(h, n):
    return all(h[a] + h[b] >= h[a + b] for a in range(1, n + 1) for b in range(a, n + 1 - a))


def psi(t, H, d, s, l):
    return f(t - l, d) if t < H * d else f(t - s - 1, d)


def phi(c, H, d, s):
    return f(c - 1, d) if c < H * d else f(c - 1 - s, d)


def certificate(l, j, s):
    d = l + 1
    B = j * d + s
    C = B + 1 - l
    A = 2 * (B + 1) + l                                                # K = 3; nothing below
    X, Y, D = strategies(A, B, 3)                                      # depends on K
    WX, WY = sum(w for _, w in X), sum(w for _, w in Y)
    dl = shortfall_A(X, B)
    e = shortfall_B(Y, B + 1)
    y = [None] + [e[B + 1 - c] for c in range(1, B + 2)]
    assert dl[0] == 0 and superadditive(dl, B), (l, j, s)
    assert subadditive(y, C), (l, j, s)
    assert F(dl[B], WX) == F(y[C], WY) == D == F(e[l], WY), (l, j, s)
    for c in range(1, C + 1):                                          # y nondecreasing
        assert y[c] <= y[c + 1]
    if s < l:                                                          # Section 5.1
        H1, H2 = (j + 1) // 2, j // 2 + 1
        assert all(dl[t] == psi(t, H1, d, s, l) + psi(t, H2, d, s, l) for t in range(B + 1))
        assert all(y[c] == phi(c, H1, d, s) + phi(c, H2, d, s) for c in range(1, C + 1))
        return 'plateau'
    for t in range(B + 1):                                             # (6), Section 5.2
        q, r = divmod(t, d)
        assert dl[t] == (2 * j + 3) * q + q * (r >= 1) + (j + 1 - q) * (r == d - 1)
    tri = [((B - i * d, i * d, 0), j + 1 - i) for i in range(j + 1)]
    et = shortfall_B(tri, B + 1)
    yt = [None] + [et[B + 1 - c] for c in range(1, B + 2)]
    for c in range(1, C + 1):                                          # (7), Section 5.3
        q, r = divmod(c, d)
        assert yt[c] == (j + 1) * f(c - 1, d) + q * (r <= 1)
    if l >= 2:
        return 'transition'
    assert not subadditive(yt, C)                                      # why eta' is needed
    assert all(yt[a] + yt[b] >= yt[C] for a in range(1, B + 1) for b in range(1, B + 1)
               if a + b >= C)                                          # K = 2 (Section 5.4)
    ph = lambda c: min((c - 1) // 2, j - 1) + (c > 2 * (j // 2)) + (c > 2 * ((j + 1) // 2))
    assert all(y[c] == (j + 2) * c - ph(c) for c in range(1, B + 1))      # Section 5.5
    assert superadditive([None] + [ph(c) for c in range(1, B + 1)], B)
    return 'ell1'


def lemma4(dmax, umax):
    n = 0
    for d in range(2, dmax + 1):
        for u1 in range(umax + 1):
            for u2 in range(1 - d, umax + 1):
                assert f(u1, d) + f(u2, d) <= f(u1 + u2 + d - 1, d)
                if u2 >= 0:
                    gap = f(u1, d) + f(u2, d) - f(u1 + u2 + 1, d)
                    b1, b2 = u1 % d, u2 % d
                    zero = (b1 == b2 == 0) or {b1, b2} == {0, d - 1} or (b1 and b2 and b1 + b2 >= d)
                    assert gap >= 0 and (gap == 0) == bool(zero)
                n += 1
    return n


# ------------------------------------------------------------------ part 2: dynamic programming
def best_sum(h, n, K, maximise):
    """max (or min) of h(t_1) + ... + h(t_K) over nonnegative integers with t_1 + ... + t_K = n"""
    pick = max if maximise else min
    cur = list(h[:n + 1])
    for _ in range(K - 1):
        cur = [pick(cur[s - t] + h[t] for t in range(s + 1)) for s in range(n + 1)]
    return cur[n]


def guarantees(A, B, K, X, Y):
    """X, Y: lists of (partition, integer weight).  Returns (W_X * guarantee of A's mixture,
    W_Y * largest payoff that B's mixture concedes), payoffs in units of 1/K^2."""
    f1 = [sum(w * sum(sign(a - t) for a in p) for p, w in X) for t in range(B + 1)]
    g1 = [sum(w * sum(sign(t - b) for b in p) for p, w in Y) for t in range(A + 1)]
    return best_sum(f1, B, K, False), best_sum(g1, A, K, True)


def theorem(A, B, K):
    """the value of Theorem 1 or Proposition 1 when l >= 1 and B >= l + 1, else None"""
    l = A - (K - 1) * (B + 1)
    if l < 1 or B < l + 1:
        return None
    if K >= 3 and l == 1 and B == 3:
        return 1 - F(9, 4 * K * K)
    j, s = divmod(B, l + 1)
    return 1 - Dvalue(j, s, l) / (K * K)


# ------------------------------------------------------------------ part 3: certified values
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
    maximises): simplex method, Bland's rule, integer (fraction-free) pivoting on
        max sum_j w_j  s.t.  sum_j (G_ij + s) w_j <= 1,  w >= 0."""
    r, c = len(G), len(G[0])
    s = 1 - min(min(row) for row in G)
    T = [[G[i][k] + s for k in range(c)] + [int(k == i) for k in range(r)] + [1]
         for i in range(r)]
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
    """certified value (in units of the payoff): restricted games are solved exactly and enlarged
    by best replies; the final strategies are checked against every pure strategy"""
    X, Y = parts(A, K), parts(B, K)
    cache = {}

    def m(i, k):
        if (i, k) not in cache:
            cache[(i, k)] = entry(X[i], Y[k])
        return cache[(i, k)]

    R, C = {0, len(X) - 1}, {0, len(Y) - 1}
    while True:
        Rl, Cl = sorted(R), sorted(C)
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
        newc = [k for k in range(len(Y)) if col[k] < v and k not in C]
        if not newr and not newc:
            break
        R |= set(sorted(newr, key=lambda i: -row[i])[:8])
        C |= set(sorted(newc, key=lambda k: col[k])[:8])
    assert sum(x) == 1 and sum(y) == 1 and min(x) >= 0 and min(y) >= 0
    assert max(row) == v == min(col)
    return v / (K * K)


def main():
    t0 = time.time()
    out = {}

    print('1. Lemma 4 and the conditions of Lemma 3 for the strategies of Theorem 1')
    out['lemma4'] = {'dmax': 30, 'umax': 120, 'count': lemma4(30, 120)}
    LMAX, JMAX = 18, 18
    kinds = {'plateau': 0, 'transition': 0, 'ell1': 0}
    bmax = 0
    for l in range(1, LMAX + 1):
        for j in range(1, JMAX + 1):
            for s in range(l + 1):
                if (l, j, s) == (1, 1, 1):                                 # Proposition 1
                    continue
                kinds[certificate(l, j, s)] += 1
                bmax = max(bmax, j * (l + 1) + s)
    out['certificates'] = {'lmax': LMAX, 'jmax': JMAX, 'bmax': bmax, 'kinds': kinds}
    print(f'   {sum(kinds.values())} triples (l, j, s), B <= {bmax}: {kinds}'
          f'  ({time.time() - t0:.0f} s)', flush=True)

    print('2. The strategies against every allocation, by dynamic programming')
    AMAX, LDP = 300, 12
    per_k, prop1 = {}, []
    for K in range(2, 9):
        n = 0
        for l in range(1, LDP + 1):
            for B in range(l + 1, AMAX):
                A = (K - 1) * (B + 1) + l
                if A > AMAX:
                    break
                X, Y, D = strategies(A, B, K)
                assert all(sum(p) == A and min(p) >= 0 and len(p) == K for p, _ in X)
                assert all(sum(p) == B and min(p) >= 0 and len(p) == K for p, _ in Y)
                WX, WY = sum(w for _, w in X), sum(w for _, w in Y)
                low, high = guarantees(A, B, K, X, Y)
                assert F(low, WX) == F(high, WY) == K * K - D, (A, B, K)
                n += 1
                if K >= 3 and (l, B) == (1, 3):
                    prop1.append(K)
        per_k[K] = n
        print(f'   K = {K}: {n} games with A <= {AMAX}, l <= {LDP}  ({time.time() - t0:.0f} s)',
              flush=True)
    for K in range(9, 21):                                             # Proposition 1 only
        A = 4 * K - 3
        X, Y, D = strategies(A, 3, K)
        low, high = guarantees(A, 3, K, X, Y)
        assert F(low, 4) == F(high, 4) == K * K - D
        prop1.append(K)
    out['dp'] = {'amax': AMAX, 'lmax': LDP, 'per_k': per_k, 'prop1': prop1}

    print('3. Certified values')
    VMAX = {3: 90, 4: 88, 5: 80, 6: 72}
    stats, table = {}, {}
    for K, amax in VMAX.items():
        n_open = n_l = n_below = 0
        for A in range(2 * K, amax + 1):
            m = A // K
            c = m + (A % K > 0)
            for B in range(1, A):
                l = A - (K - 1) * (B + 1)
                inside = m + 1 <= B <= 2 * (c - 1) - 1
                n_open += inside
                if l < 1 or B < l + 1 or (not inside and A > 60):
                    continue
                v = value(A, B, K)
                assert v == theorem(A, B, K), (A, B, K, v)
                if inside:
                    n_l += 1
                else:
                    n_below += 1
                if K == 3 and inside:
                    table[f'{A},{B}'] = str(v)
        stats[K] = {'amax': amax, 'open': n_open, 'covered': n_l, 'below': n_below}
        print(f'   K = {K}: A <= {amax}: {n_open} games in the range, {n_l} with l >= 1; '
              f'{n_below} with l >= 1 below it (A <= 60); all equal to Theorem 1 or '
              f'Proposition 1  ({time.time() - t0:.0f} s)', flush=True)
    out['values'] = stats
    out['table3'] = table

    print('   the whole range for K = 3 and A = 60')
    row60 = []
    for B in range(21, 38):
        v = value(60, B, 3)
        l = 60 - 2 * (B + 1)
        if l >= 1:
            assert v == theorem(60, B, 3)
        row60.append([B, l, str(v)])
    out['row60'] = row60

    print('   Proposition 1 for K = 3, ..., 10')
    exc = []
    for K in range(3, 11):
        v = value(4 * K - 3, 3, K)
        assert v == 1 - F(9, 4 * K * K) != 1 - F(7, 3 * K * K)
        exc.append([K, str(v)])
    out['prop1_values'] = exc

    print('   B = floor(A/K) and Proposition 9 of Dziubinski (2025)')
    prop9 = []
    for K in (3, 4, 5, 6):
        for A in range(K + 1, 13 * K):
            B, r = divmod(A, K)
            l = A - (K - 1) * (B + 1)
            if B < 1 or l < 1 or B < l + 1:
                continue
            v = value(A, B, K)
            assert v == theorem(A, B, K) and v != F(r, K * K)
            assert (v == 1 - F(K - r, K * K)) == (r == K - 2)
            prop9.append([A, B, K, r, str(v), str(1 - F(K - r, K * K))])
    assert [12, 4, 3, 0, '7/9', '2/3'] in prop9
    out['prop9'] = prop9
    agree = sum(1 for p in prop9 if p[4] == p[5])
    print(f'   {len(prop9)} games, value equal to 1 - (K - r)/K^2 in {agree} of them, '
          f'exactly those with r = K - 2')

    print('   two battlefields: B + d against B with d >= 2 and B >= d')
    two = 0
    for B in range(2, 41):
        for d in range(2, B + 1):
            assert value(B + d, B, 2) == theorem(B + d, B, 2), (B, d)
            two += 1
    out['two_count'] = two
    print(f'   {two} games agree with Theorem 1')

    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blotto9.json'), 'w') as g:
        json.dump(out, g, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())
