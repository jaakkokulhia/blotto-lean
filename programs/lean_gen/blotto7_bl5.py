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


if __name__ == '__main__' and len(sys.argv) == 1:
    sys.exit(main())


# ------------------------------------------------- export of Lean certificates (Theorem 32, K = 5, 6)
# Run as:  python3 blotto7_bl5.py lean5   or   python3 blotto7_bl5.py lean6
# writes Blotto/Range32K{K}Cert*.lean and Range32K{K}.lean, checked by
# Blotto.R32K56.isValue_of_checkK in Range32K5Check.lean.
from math import lcm, gcd


def int_strategy(P, mix):
    """the support with whole-number weights (the mixed strategy times the lcm of denominators)"""
    d = 1
    for q in mix:
        if q:
            d = lcm(d, q.denominator)
    out = [(list(a), int(q * d)) for a, q in zip(P, mix) if q]
    g = 0
    for _, w in out:
        g = gcd(g, w)
    return [(a, w // g) for a, w in out]


def cS(a, t):
    return 2 if t < a else (1 if a == t else 0)


def fA(L, t):
    return sum(w * sum(cS(a, t) for a in p) for p, w in L)


def fB(M, t):
    return sum(w * sum(cS(t, b) for b in p) for p, w in M)


def dp_tables(F, S, K, best):
    """H_1..H_K: H_j(s) = best over compositions of s into j parts of sum F"""
    T = [list(F[:S + 1])]
    for _ in range(K - 1):
        prev = T[-1]
        T.append([best(F[t] + prev[s - t] for t in range(s + 1)) for s in range(S + 1)])
    return T


def certificate(A, B, K):
    v, (X, x), (Y, y) = value(A, B, K)
    L, M = int_strategy(X, x), int_strategy(Y, y)
    WL, WM = sum(w for _, w in L), sum(w for _, w in M)
    Ft = [fA(L, t) for t in range(B + 1)]
    Gt = [fB(M, t) for t in range(A + 1)]
    T = dp_tables(Ft, B, K, min)
    U = dp_tables(Gt, A, K, max)
    p, q = v.numerator, v.denominator
    KK = K * K
    assert p * KK * WL <= q * (T[-1][B] - KK * WL)          # the check hA
    assert q * (U[-1][A] - KK * WM) <= p * KK * WM          # the check hB
    return v, L, M, Ft, Gt, T, U


def lean_strat(L):
    return '[' + ', '.join(f'([{", ".join(map(str, a))}], {w})' for a, w in L) + ']'


def lean_nat(T):
    return '[' + ', '.join(map(str, T)) + ']'


def lean_case(A, B, K):
    v, L, M, Ft, Gt, T, U = certificate(A, B, K)
    n = f'{A}_{B}'
    if in_thm5(A, B, K):
        target, ok = 'Vstar', v == thm5(A, B, K, min)
    else:
        target, ok = 'thm2Formula', v == thm2(A, B, K)
    assert ok, (A, B, K)
    p, q = v.numerator, v.denominator
    lines = [f'-- (A, B) = ({A}, {B}): value {v}',
             f'def xi_{n} : List (List ℕ × ℕ) :=\n  {lean_strat(L)}',
             f'def eta_{n} : List (List ℕ × ℕ) :=\n  {lean_strat(M)}',
             f'def F_{n} : List ℕ := {lean_nat(Ft)}',
             f'def G_{n} : List ℕ := {lean_nat(Gt)}',
             f'def T_{n} : List (List ℕ) :=\n  [' + ',\n   '.join(lean_nat(r) for r in T) + ']',
             f'def U_{n} : List (List ℕ) :=\n  [' + ',\n   '.join(lean_nat(r) for r in U) + ']',
             f'theorem val_{n} : IsValue {A} {B} {K} ({target} {A} {B} {K}) := by',
             f'  have h := isValue_of_checkK (K := {K}) (A := {A}) (B := {B}) (L := xi_{n}) '
             f'(M := eta_{n})',
             f'    (F := F_{n}) (G := G_{n}) (T := T_{n}) (U := U_{n}) (p := {p}) (q := {q})',
             '    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) '
             '(by decide +kernel)',
             '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
             '    (by decide +kernel)',
             f'  have e : {target} {A} {B} {K} = (({p} : ℤ) : ℚ) / (({q} : ℤ) : ℚ) := by',
             f'    norm_num [{target}]',
             '  rw [e]; exact h', '']
    return '\n'.join(lines)


RANGE32 = {5: 31, 6: 27}


def cases(K):
    return [(A, B) for A in range(K + 1, RANGE32[K] + 1) for B in range(1, A)
            if in_thm2(A, B, K) or in_thm5(A, B, K)]


HEADER = '''import Blotto.Range32K5Check

/-!
# Theorem 32, K = {K}: certificates{part}

Generated by `programs/lean_gen/blotto7_bl5.py`.  For each game, the optimal strategies of both
players (partitions with whole-number weights), the tables `F`, `G` of the functions
`t ↦ ∑ₚ wₚ ∑ₖ (sgn(aₚₖ - t) + 1)` and `t ↦ ∑_q w_q ∑ₗ (sgn(t - b_{{ql}}) + 1)`, and the min-plus and
max-plus tables, checked by `isValue_of_checkK` with `decide +kernel`.
-/

namespace Blotto.R32K56

'''


def write_lean(K, chunk):
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Blotto')
    cs = cases(K)
    groups = [cs[i:i + chunk] for i in range(0, len(cs), chunk)]
    mods = []
    for gi, grp in enumerate(groups):
        name = f'Range32K{K}Cert{gi + 1}'
        mods.append(name)
        body = HEADER.format(K=K, part=f' (part {gi + 1} of {len(groups)})')
        body += f'namespace K{K}\n\n'
        for A, B in grp:
            body += lean_case(A, B, K) + '\n'
            print(f'  K={K} ({A},{B})', flush=True)
        body += f'end K{K}\n\nend Blotto.R32K56\n'
        with open(os.path.join(root, name + '.lean'), 'w') as f:
            f.write(body)
    # assembly
    t5 = [(A, B) for A, B in cs if in_thm5(A, B, K)]
    t2 = [(A, B) for A, B in cs if in_thm2(A, B, K)]
    amax = RANGE32[K]
    imp = '\n'.join(f'import Blotto.{m}' for m in mods)

    def disj(lst):
        return ' ∨\n      '.join(f'(A = {A} ∧ B = {B})' for A, B in lst)

    def plist(lst):
        return '[' + ', '.join(f'({A}, {B})' for A, B in lst) + ']'

    def branch(lst):
        return '\n'.join(f'    · exact K{K}.val_{A}_{B}' for A, B in lst)

    def rc(lst):
        return ' | '.join('⟨rfl, rfl⟩' for _ in lst)

    out = f'''{imp}

/-!
# Theorem 32 for K = {K} (A ≤ {amax})

Every case of Theorem 5 of Dziubiński (2025) with `K = {K}` and `A ≤ {amax}` ({len(t5)} cases) has the
value `V*(A,B,{K})`, and every case of his Theorem 2 in the same range ({len(t2)} cases) has the
value given by the first two terms of the printed formula (`thm2Formula`).  The certificates are
in `Range32K{K}Cert*.lean`.
-/

namespace Blotto

open R32K56

lemma thm5_cases_K{K} (A B : ℕ) (hA : A ≤ {amax}) (h : Thm5Hyp A B {K}) :
    {disj(t5)} := by
  have key : ∀ A < {amax + 1}, ∀ B < {amax + 1}, Thm5Hyp A B {K} →
      ({plist(t5)} : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm5Hyp at h; have := Nat.mul_div_le A {K}; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

lemma thm2_cases_K{K} (A B : ℕ) (hA : A ≤ {amax}) (h : Thm2Hyp A B {K}) :
    {disj(t2)} := by
  have key : ∀ A < {amax + 1}, ∀ B < {amax + 1}, Thm2Hyp A B {K} →
      ({plist(t2)} : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm2Hyp at h; have := Nat.mul_div_le A {K}; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

/-- Theorem 32 for `K = {K}`: for `A ≤ {amax}`, every case of Theorem 5 of Dziubiński (2025) has the
value `V*(A,B,{K})`, and every case of his Theorem 2 has the value of its formula. -/
theorem thm32_K{K} : ∀ A B, A ≤ {amax} →
    (Thm5Hyp A B {K} → IsValue A B {K} (Vstar A B {K})) ∧
      (Thm2Hyp A B {K} → IsValue A B {K} (thm2Formula A B {K})) := by
  intro A B hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases thm5_cases_K{K} A B hA h with {rc(t5)}
{branch(t5)}
  · rcases thm2_cases_K{K} A B hA h with {rc(t2)}
{branch(t2)}

end Blotto
'''
    with open(os.path.join(root, f'Range32K{K}.lean'), 'w') as f:
        f.write(out)
    print(f'K={K}: {len(t5)} Theorem 5 cases, {len(t2)} Theorem 2 cases, {len(groups)} files')


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1].startswith('lean'):
    K = int(sys.argv[1][4:])
    write_lean(K, int(sys.argv[2]) if len(sys.argv) > 2 else 20)
    sys.exit(0)
