#!/usr/bin/env python3
"""BL6: export certified optimal Lotto strategies for Theorem 32 with K = 7 (A <= 24) and
K = 8 (A <= 22).  Uses a copy of programs/parts/p07/blotto7.py (bl6_blotto7_copy.py, unchanged).
Writes bl6_certs.json: for each case (A, B, K, kind) the value and both strategies as lists of
partitions (K-tuples, zeros included) with natural-number weights.
    python3 bl6_export.py [K ...]"""
import json
import os
import sys
from fractions import Fraction as F
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bl6_blotto7_copy as b7

RANGE = {7: 24, 8: 22}


def integer_weights(P, mix):
    items = [(list(a), q) for a, q in zip(P, mix) if q]
    d = 1
    for _, q in items:
        d = lcm(d, q.denominator)
    return [[a, int(q * d)] for a, q in items]


def main():
    Ks = [int(k) for k in sys.argv[1:]] or list(RANGE)
    here = os.path.dirname(os.path.abspath(__file__))
    for K in Ks:
        out = []
        for A in range(K + 1, RANGE[K] + 1):
            for B in range(1, A):
                t2, t5 = b7.in_thm2(A, B, K), b7.in_thm5(A, B, K)
                if not (t2 or t5):
                    continue
                v, (X, x), (Y, y) = b7.value(A, B, K)
                if t2:
                    assert v == b7.thm2(A, B, K)
                else:
                    assert v == b7.thm5(A, B, K, min)
                out.append({'A': A, 'B': B, 'K': K, 'kind': 2 if t2 else 5, 'value': str(v),
                            'x': integer_weights(X, x), 'y': integer_weights(Y, y)})
                print(K, A, B, v, len(out[-1]['x']), len(out[-1]['y']), flush=True)
        with open(os.path.join(here, f'bl6_certs_K{K}.json'), 'w') as f:
            json.dump(out, f)


if __name__ == '__main__':
    main()
