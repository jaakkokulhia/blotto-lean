#!/usr/bin/env python3
"""Search (with a floating-point LP) for strategies of player A in regime III with C >= B + 6 whose shortfall is
superadditive with shortfall(B) = D, then recover them in exact arithmetic and store them.
Components: odd-even pairs (o, C - o) for odd o in [C-B+1, B], and Z_z = {z} plus the odd pair of sum C - z,
uniform over its admissible values, for odd z.  Writes iii_certificates.json.  Uses scipy; the stored
certificates are checked independently by blotto10.py."""
import json
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, '.')
import families as fam


def H(s, B):
    return 2 * (s > B + 1) + (s == B + 1)


def components(B, C):
    cs = []
    for o in range(C - B + 1, B + 1, 2):
        cs.append((['P', o], [(F(1), (o, C - o))]))
    for z in range(1, B + 1, 2):
        try:
            cs.append((['Z', z], fam.add(z, fam.pair(C - z, B, 'oo'))))
        except ValueError:
            pass
    return cs


def shortfall(comp, B):
    return [sum(p * sum(H(c + t, B) for c in parts) for p, parts in comp) for t in range(B + 1)]


def gauss(rows, m):
    M = [r[:] for r in rows]
    piv, r0 = [], 0
    for c in range(m):
        p = next((i for i in range(r0, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r0], M[p] = M[p], M[r0]
        for i in range(len(M)):
            if i != r0 and M[i][c] != 0:
                f = M[i][c] / M[r0][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r0])]
        piv.append(c)
        r0 += 1
    if any(M[i][-1] != 0 for i in range(r0, len(M))) or len(piv) < m:
        return None
    sol = [F(0)] * m
    for i, c in enumerate(piv):
        sol[c] = M[i][-1] / M[i][c]
    return sol


def certify(B, C):
    N = (B + 1) // 2
    D = F(4 * ((B - 2) * C + 3), (B - 1) * (B + 1))
    cs = components(B, C)
    Dv = [shortfall(comp, B) for _, comp in cs]
    eq = [([F(1)] * len(cs), F(1))]
    for s in range(0, B + 1):
        if s in (1, B - 1):
            continue
        eq.append(([d[s] + d[B - s] for d in Dv], D))
    ub = []
    for t1 in range(1, B + 1):
        for t2 in range(t1, B + 1 - t1):
            ub.append([d[t1] + d[t2] - d[t1 + t2] for d in Dv])
    res = linprog(np.zeros(len(cs)), A_ub=np.array([[float(x) for x in r] for r in ub]), b_ub=np.full(len(ub), 1e-12),
                  A_eq=np.array([[float(x) for x in r] for r, _ in eq]), b_eq=np.array([float(b) for _, b in eq]),
                  bounds=(0, None), method='highs-ds')
    if res.status != 0:
        return None
    x = res.x
    S = [i for i in range(len(cs)) if x[i] > 1e-10]
    act = [r for r in ub if abs(sum(float(r[i]) * x[i] for i in range(len(cs)))) < 1e-9]
    rows = [[r[i] for i in S] + [b] for r, b in eq] + [[r[i] for i in S] + [F(0)] for r in act]
    sol = gauss(rows, len(S))
    if sol is None or min(sol) < 0:
        return None
    w = [F(0)] * len(cs)
    for i, v in zip(S, sol):
        w[i] = v
    d = [sum(wi * dd[t] for wi, dd in zip(w, Dv)) for t in range(B + 1)]
    assert sum(w) == 1 and d[B] == D
    assert all(d[s] + d[t] <= d[s + t] for s in range(1, B + 1) for t in range(s, B + 1 - s))
    return [(cs[i][0], str(w[i])) for i in S]


def main():
    BMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 41
    out, t0 = {}, time.time()
    for B in range(11, BMAX + 1, 2):
        N = (B + 1) // 2
        for C in range(B + 6, 3 * N, 2):
            cert = certify(B, C)
            if cert is None:
                print('FAILED', B, C, flush=True)
                continue
            out[f'{B},{C}'] = cert
        print(f'B = {B} done, {len(out)} certificates ({time.time() - t0:.0f} s)', flush=True)
    json.dump(out, open('iii_certificates.json', 'w'))


if __name__ == '__main__':
    main()
