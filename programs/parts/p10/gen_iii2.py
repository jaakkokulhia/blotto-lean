"""Strategies of A for case (III) with C >= B + 6 with the staircase pair weights of Section 7.4
(needs NumPy and SciPy).  For every odd B in [BMIN, BMAX] and every odd C with
B + 6 <= C < 3(B+1)/2 the pairs get the weights A0 beta_j of families.staircase, and a linear
programme, solved by the dual simplex method, finds a basic mixture of triples of odd deficits
with sum C whose marginal is (5).  Its support is kept and the weights are solved again in exact
arithmetic; the strategy is stored only if every weight is positive and every equation holds
exactly.  The strategies are written to data/iii_staircase.json and checked by blotto10.py.
Usage: python3 gen_iii2.py BMIN BMAX"""
import json
import os
import sys
import time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import families as fam


def target(B, C):
    """the marginal (5) of the triples in units of A0, by the index k of the odd deficit 2k - 1"""
    N, r = (B + 1) // 2, (C - B) // 2
    beta, H = fam.staircase(B, C)
    g = lambda j: beta[j] if 0 <= j <= N else F(0)
    return [None] + [1 + g(N + 1 - k) - g(N + r - k) for k in range(1, N + 1)], beta, H


def triples(N, S):
    return [(i, j, S - i - j) for i in range(1, N + 1) for j in range(i, N + 1)
            if j <= S - i - j <= N]


def exact_solve(cols, t, N, guess):
    """solve sum_q x_q col_q = t exactly (col_q = index triple, with multiplicity); sparse
    elimination on the equations; unknowns without a pivot keep their rounded guess"""
    rows = [[{}, t[k]] for k in range(1, N + 1)]
    for q, tr in enumerate(cols):
        for x in tr:
            rows[x - 1][0][q] = rows[x - 1][0].get(q, 0) + 1
    col = {}
    for i, (rw, _) in enumerate(rows):
        for q in rw:
            col.setdefault(q, set()).add(i)
    unknowns, pivots, free = set(range(len(cols))), [], []
    while unknowns:
        q = min(unknowns, key=lambda c: (not col.get(c), len(col.get(c, ()))))
        if not col.get(q):
            unknowns.discard(q)
            free.append(q)
            continue
        i = min(col[q], key=lambda c: len(rows[c][0]))
        rw, rhs = rows[i]
        for i2 in list(col[q]):
            if i2 == i:
                continue
            r2 = rows[i2][0]
            f = F(r2[q]) / rw[q]
            for c, v in rw.items():
                x = r2.get(c, 0) - f * v
                if x == 0:
                    if c in r2:
                        del r2[c]
                        col[c].discard(i2)
                else:
                    if c not in r2:
                        col.setdefault(c, set()).add(i2)
                    r2[c] = x
            rows[i2][1] -= f * rhs
        for c in rw:
            col[c].discard(i)
        unknowns.discard(q)
        pivots.append((q, i))
    x = {q: guess[q] for q in free}
    for q, i in reversed(pivots):
        rw, rhs = rows[i]
        x[q] = (rhs - sum(v * x[c] for c, v in rw.items() if c != q)) / rw[q]
    m = [F(0)] * (N + 1)
    for q, tr in enumerate(cols):
        for k in tr:
            m[k] += x[q]
    return [x[q] for q in range(len(cols))] if m[1:] == t[1:] else None


def certificate(B, C):
    N, r = (B + 1) // 2, (C - B) // 2
    S = N + r + 1
    A0 = F(6 * (r - 1), N * (N - 1))
    t, beta, H = target(B, C)
    trs = triples(N, S)
    A = np.zeros((N, len(trs)))
    for q, tr in enumerate(trs):
        for k in tr:
            A[k - 1, q] += 1
    res = linprog(np.zeros(len(trs)), A_eq=csr_matrix(A), b_eq=np.array([float(x) for x in t[1:]]),
                  bounds=[(0, None)] * len(trs), method='highs-ds')
    if res.status != 0:
        return None, H
    for tol in (1e-9, 1e-12, 0.0):
        supp = [q for q in range(len(trs)) if res.x[q] > tol]
        cols = [trs[q] for q in supp]
        guess = [F(round(res.x[q] * 10 ** 12), 10 ** 12) for q in supp]
        x = exact_solve(cols, t, N, guess)
        if x is not None and all(v > 0 for v in x):
            break
    else:
        return None, H
    cert = [[['P', C - 2 * j], str(A0 * beta[j])] for j in range(N + 1) if beta[j]]
    cert += [[['T'] + [2 * k - 1 for k in tr], str(A0 * v)] for tr, v in zip(cols, x)]
    return cert, H


def games():
    BMIN, BMAX = int(sys.argv[1]), int(sys.argv[2])
    for B in range(BMIN | 1, BMAX + 1, 2):
        for C in range(B + 6, 3 * ((B + 1) // 2), 2):
            yield B, C


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, 'data', 'iii_staircase.json')
    data = json.load(open(path)) if os.path.exists(path) else {}
    t0, made, heights = time.time(), 0, {}
    for B, C in games():
        key = f'{B},{C}'
        if key in data:
            continue
        cert, H = certificate(B, C)
        if cert is None:
            print('failed', B, C, H, flush=True)
            continue
        data[key] = cert
        made += 1
        heights[H] = heights.get(H, 0) + 1
        if made % 200 == 0:
            print(f'B={B}: {len(data)} strategies stored ({time.time() - t0:.0f} s)', flush=True)
    json.dump(data, open(path, 'w'), separators=(',', ':'))
    print(f'{made} new strategies; heights {dict(sorted(heights.items()))}; '
          f'{time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
