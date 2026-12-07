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



# ---------------------------------------------------------------- export of Lean certificates (K = 4)
# Added for the Lean verification of Theorem 32 with K = 4, A <= 37 (agent BL4).
#     python3 gen_range32_k4.py lean      (writes ../../Blotto/Range32K4Cert*.lean)
from math import lcm, gcd

K4, AMAX4 = 4, 37


def int_strategy(P, mix):
    """the support of mix with whole-number weights (scaled by the lcm of the denominators)"""
    sup = [(list(a), q) for a, q in zip(P, mix) if q]
    D = 1
    for _, q in sup:
        D = lcm(D, q.denominator)
    w = [int(q * D) for _, q in sup]
    g = 0
    for x in w:
        g = gcd(g, x)
    return [(a, x // g) for (a, _), x in zip(sup, w)]


def tables(A, B, L, M):
    TA = [sum(w * sum(sign(x - t) for x in a) for a, w in L) for t in range(B + 1)]
    HA = [min(TA[c] + TA[s - c] for c in range(s + 1)) for s in range(B + 1)]
    TB = [sum(w * sum(sign(t - y) for y in b) for b, w in M) for t in range(A + 1)]
    HB = [max(TB[c] + TB[s - c] for c in range(s + 1)) for s in range(A + 1)]
    return TA, HA, TB, HB


def certificate(A, B):
    v, (X, x), (Y, y) = value(A, B, K4)
    L, M = int_strategy(X, x), int_strategy(Y, y)
    TA, HA, TB, HB = tables(A, B, L, M)
    p, q = v.numerator, v.denominator
    WL, WM = sum(w for _, w in L), sum(w for _, w in M)
    # the checks of Range32K4Check.lean, in Python
    assert all(len(a) == 4 and sum(a) == A for a, _ in L) and all(len(b) == 4 and sum(b) == B for b, _ in M)
    assert all(p * 16 * WL <= q * (HA[s] + HA[B - s]) for s in range(B + 1))
    assert all(q * (HB[s] + HB[A - s]) <= p * 16 * WM for s in range(A + 1))
    return v, L, M, TA, HA, TB, HB


def lean_list_strat(L):
    return '[' + ', '.join(f'([{", ".join(map(str, a))}], {w})' for a, w in L) + ']'


def lean_list_int(T):
    return '[' + ', '.join(str(t) for t in T) + ']'


def lean_case(A, B, kind):
    v, L, M, TA, HA, TB, HB = certificate(A, B)
    p, q = v.numerator, v.denominator
    if kind == 5:
        assert v == thm5(A, B, K4, min)
        target, fn = 'Vstar', 'c5'
    else:
        assert v == thm2(A, B, K4)
        target, fn = 'thm2Formula', 'c2'
    n = f'{A}_{B}'
    out = [f'-- (A, B) = ({A}, {B}): value {p}/{q}',
           f'def xi_{n} : List (List ℕ × ℕ) :=\n  {lean_list_strat(L)}',
           f'def eta_{n} : List (List ℕ × ℕ) :=\n  {lean_list_strat(M)}',
           f'def TA_{n} : List ℤ := {lean_list_int(TA)}',
           f'def HA_{n} : List ℤ := {lean_list_int(HA)}',
           f'def TB_{n} : List ℤ := {lean_list_int(TB)}',
           f'def HB_{n} : List ℤ := {lean_list_int(HB)}',
           f'theorem {fn}_{n} : IsValue {A} {B} 4 ({target} {A} {B} 4) := by',
           f'  have e : {target} {A} {B} 4 = (({p} : ℤ) : ℚ) / (({q} : ℤ) : ℚ) := by',
           f'    norm_num [{target}]',
           f'  rw [e]',
           f'  exact isValue4_of_check (L := xi_{n}) (M := eta_{n}) (TA := TA_{n}) (HA := HA_{n})',
           f'    (TB := TB_{n}) (HB := HB_{n}) (by norm_num) (by decide +kernel) (by decide +kernel)',
           f'    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
           f'    (by decide +kernel) (by decide +kernel)',
           '']
    return '\n'.join(out)


def k4_cases():
    c5, c2 = [], []
    for A in range(K4 + 1, AMAX4 + 1):
        for B in range(1, A):
            if in_thm5(A, B, K4):
                c5.append((A, B))
            elif in_thm2(A, B, K4):
                c2.append((A, B))
    return c5, c2


HEADER = """import Blotto.Range32K4Check

/-!
# Theorem 32, `K = 4`: certificates for {what}

Generated by `programs/lean_gen/gen_range32_k4.py` (do not edit by hand).  For each game, optimal
strategies of both players in the Lotto form (partitions with whole-number weights), the tables
of the checker of `Range32K4Check.lean`, and the value, checked by the kernel.
-/

namespace Blotto

namespace K4

"""


def write_lean(groups):
    """groups: list of (file suffix, A range); writes one file per group"""
    import os
    c5, c2 = k4_cases()
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.join(here, '..', '..', 'Blotto')
    for suf, lo, hi in groups:
        body = []
        for (A, B) in sorted(c5 + c2):
            if lo <= A <= hi:
                body.append(lean_case(A, B, 5 if (A, B) in c5 else 2))
        txt = HEADER.format(what=f'{lo} ≤ A ≤ {hi}') + '\n'.join(body) + '\nend K4\n\nend Blotto\n'
        with open(os.path.join(root, f'Range32K4Cert{suf}.lean'), 'w') as f:
            f.write(txt)
        print(suf, lo, hi, len(body), flush=True)
    return c5, c2


GROUPS = [('1', 5, 17), ('2', 18, 25), ('3', 26, 31), ('4', 32, 37)]

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'lean':
        write_lean(GROUPS)
    else:
        sys.exit(main())


def write_assembly():
    """writes ../../Blotto/Range32K4.lean, the statement of Theorem 32 for K = 4"""
    import os
    c5, c2 = k4_cases()
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, '..', '..', 'Blotto', 'Range32K4.lean')

    def plist(cs):
        items = [f'({A}, {B})' for A, B in cs]
        lines, cur = [], '  ['
        for i, it in enumerate(items):
            piece = it + (', ' if i < len(items) - 1 else ']')
            if len(cur) + len(piece) > 98:
                lines.append(cur.rstrip())
                cur = '    '
            cur += piece
        lines.append(cur)
        return '\n'.join(lines)

    def anon(prefix, cs):
        items = [f'{prefix}_{A}_{B}' for A, B in cs]
        lines, cur = [], '  ⟨'
        for i, it in enumerate(items):
            piece = it + (', ' if i < len(items) - 1 else '⟩')
            if len(cur) + len(piece) > 98:
                lines.append(cur.rstrip())
                cur = '    '
            cur += piece
        lines.append(cur)
        return '\n'.join(lines)

    txt = f"""import Blotto.Range32K4Cert1
import Blotto.Range32K4Cert2
import Blotto.Range32K4Cert3
import Blotto.Range32K4Cert4

/-!
# Theorem 32 for `K = 4` and `A ≤ 37`

Generated by `programs/lean_gen/gen_range32_k4.py`.  Every case of Theorem 5 of Dziubiński (2025)
with `K = 4` and `A ≤ 37` ({len(c5)} cases) has the value `V*(A,B,4)`, and every case of his
Theorem 2 in the same range ({len(c2)} cases) has the value given by its formula, the first two
terms of the printed formula (15).  Each value is certified in `Range32K4Cert1.lean`, …,
`Range32K4Cert4.lean` by optimal strategies of both players, checked by the kernel.
-/

namespace Blotto

namespace K4

/-- The cases of Theorem 5 of Dziubiński (2025) with `K = 4` and `A ≤ 37`. -/
def cases5 : List (ℕ × ℕ) :=
{plist(c5)}

/-- The cases of Theorem 2 of Dziubiński (2025) with `K = 4` and `A ≤ 37`. -/
def cases2 : List (ℕ × ℕ) :=
{plist(c2)}

lemma cases5_complete : ∀ A < 38, ∀ B < 38, Thm5Hyp A B 4 → cases5.contains (A, B) = true := by
  decide +kernel

lemma cases2_complete : ∀ A < 38, ∀ B < 38, Thm2Hyp A B 4 → cases2.contains (A, B) = true := by
  decide +kernel

lemma cases5_values : (cases5.Forall fun ab => IsValue ab.1 ab.2 4 (Vstar ab.1 ab.2 4)) :=
{anon('c5', c5)}

lemma cases2_values : (cases2.Forall fun ab => IsValue ab.1 ab.2 4 (thm2Formula ab.1 ab.2 4)) :=
{anon('c2', c2)}

end K4

/-- Theorem 32 for `K = 4`: for `A ≤ 37`, every case of Theorem 5 of Dziubiński (2025) has the
value `V*(A,B,4)`, and every case of his Theorem 2 has the value given by the first two terms of
the printed formula (15). -/
theorem thm32_K4 : ∀ A B, A ≤ 37 →
    (Thm5Hyp A B 4 → IsValue A B 4 (Vstar A B 4)) ∧
      (Thm2Hyp A B 4 → IsValue A B 4 (thm2Formula A B 4)) := by
  intro A B hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hB : B < 38 := by
      obtain ⟨-, -, -, -, -, h6, -⟩ := h
      omega
    exact List.forall_iff_forall_mem.1 K4.cases5_values (A, B)
      (List.contains_iff_mem.1 (K4.cases5_complete A (by omega) B hB h))
  · have hB : B < 38 := by
      obtain ⟨-, -, -, -, -, h6⟩ := h
      omega
    exact List.forall_iff_forall_mem.1 K4.cases2_values (A, B)
      (List.contains_iff_mem.1 (K4.cases2_complete A (by omega) B hB h))

end Blotto
"""
    with open(path, 'w') as f:
        f.write(txt)
