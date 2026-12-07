"""Strategy families for the range l <= 0 of the discrete Colonel Blotto game (deficit form).
A component is a list of (probability, parts) where parts is a tuple of deficits in [1, B];
a deficit c stands for the allocation B + 1 - c, and unused battlefields receive B + 1.
Each family returns (component, maximal number of parts)."""
from fractions import Fraction as F


def pair(T, B, cls=None):
    """pair (x, T - x) with x uniform over the admissible values of the class
    ('oo' both odd, 'ee' both even, 'oe' opposite parities, None any)"""
    xs = []
    for x in range(max(1, T - B), min(B, T - 1) + 1):
        y = T - x
        if cls == 'oo' and (x % 2 == 0 or y % 2 == 0):
            continue
        if cls == 'ee' and (x % 2 or y % 2):
            continue
        if cls == 'oe' and x % 2 == y % 2:
            continue
        xs.append(x)
    if not xs:
        raise ValueError((T, B, cls))
    return [(F(1, len(xs)), (x, T - x)) for x in xs]


def mix(*weighted):
    """mixture of components given as (weight, component)"""
    out = []
    for w, comp in weighted:
        if w:
            out.extend((w * p, parts) for p, parts in comp)
    return out


def add(single, comp):
    """the part `single` added to every configuration of comp"""
    return [(p, (single,) + parts) for p, parts in comp]


def product(c1, c2):
    return [(p * q, a + b) for p, a in c1 for q, b in c2]


def strip(comp):
    return [(p, tuple(sorted((c for c in parts if c > 0), reverse=True))) for p, parts in comp if p]


# ------------------------------------------------------------------ blocks (two parts each)
def block_even_pair(B):
    """B even: (2u, B + 2 - 2u), u uniform on 1..B/2; sum B + 2"""
    n = B // 2
    return [(F(1, n), (2 * u, B + 2 - 2 * u)) for u in range(1, n + 1)]


def block_E(B):
    """B even: (2i, B - 2i), i uniform on 0..B/2; sum B (a zero deficit is an unused battlefield)"""
    n = B // 2
    return strip([(F(1, n + 1), (2 * i, B - 2 * i)) for i in range(n + 1)])


def block_odd(B):
    """B odd: (o, B + 1 - o), o uniform over the odd numbers in 1..B; sum B + 1"""
    return pair(B + 1, B, 'oo')


# ------------------------------------------------------------------ regime I (B even)
def core3_even(B, C):
    """C even, B + 2 <= C <= 3B/2 + 2: three parts, all even, uniform marginal"""
    n, S = B // 2, C // 2
    r = S - n
    k = n - r + 1
    comps = [(F(n + 3 - 2 * r, n + 1), [(p, (2 * x, 2 * y)) for p, (x, y) in pair(S, n)])]
    for z in range(1, r):
        q = F(2 * (k + z) * (n + r - 3 * z), n * (n + 1) * k)
        comps.append((q, [(p, (2 * z, 2 * x, 2 * y)) for p, (x, y) in pair(S - z, n)]))
    return mix(*comps), 3


def four_even(B, C):
    """C even, B + 2 <= C <= 2B + 2: [E-block + pair (C - B)] w.p. (C - B - 2)/B, else pair C"""
    n = B // 2
    s = (C - B) // 2                           # s' = S - n in half units
    w = F(s - 1, n)
    first = product(block_E(B), [(p, (2 * x, 2 * y)) for p, (x, y) in pair(s, n)]) if s >= 2 else []
    second = [(p, (2 * x, 2 * y)) for p, (x, y) in pair(C // 2, n)] if w < 1 else []
    return strip(mix((w, first), (1 - w, second))), 4


def odd_pairs(B):
    """B even, C = B + 1: (o, B + 1 - o), o odd, weight proportional to B + 1 - o"""
    n = B // 2
    return [(F(B + 1 - o, n * (n + 1)), (o, B + 1 - o)) for o in range(1, B, 2)], 2


def three_odd(B, C):
    """B even, C odd, B + 3 <= C < 3B/2: one odd part in every configuration"""
    n, h = B // 2, (C - B - 1) // 2
    Dn = 2 * h * n * (n + 1) * (n - h)
    comps = [(F(2 * n * n - (4 * h - 3) * n - 1, 2 * n * (n + 1)), pair(C, B, 'oe'))]
    for k in range(1, h + 1):
        z = 2 * k - 1
        w = F((2 * h - 1) * (n - 2 * k + 1) * (n - h + k), Dn)
        comps.append((w, add(z, pair(C - z, B, 'ee'))))
        z = 2 * k
        w = F((2 * h - 1) * (n + 2 * h + 1 - 4 * k) * (n - h + k), Dn)
        comps.append((w, add(z, pair(C - z, B, 'oe'))))
    comps.append((F(1, 2 * n), add(B, pair(C - B, B, 'oe'))))
    return mix(*comps), 3


def four_odd(B, C):
    """B even, C odd, B + 3 <= C <= 2B + 1: [E-block or {B}] + pair (C - B), else pair C"""
    n = B // 2
    w = F(C - B - 1, 2 * n)
    eps = F(1, C - B - 1)
    low = pair(C - B, B)
    first = mix((1 - eps, product(block_E(B), low)), (eps, add(B, low)))
    second = pair(C, B) if C <= 2 * B else []
    return strip(mix((w, first), (1 - w, second))), 4


# ------------------------------------------------------------------ regime II (B odd)
def four_odd_even(B, C):
    """B odd, C even, B + 1 <= C <= 2(B + 1): [odd block + odd pair C - B - 1]
    w.p. (C - B - 1)/(B + 1), else odd pair C"""
    N = (B + 1) // 2
    h = (C - 2 * N) // 2
    w = F(h, N)
    first = product(block_odd(B), pair(C - 2 * N, B, 'oo')) if h >= 1 else []
    second = pair(C, B, 'oo') if h < N else []
    return mix((w, first), (1 - w, second)), 4


def core3_odd(N):
    """index triples (i1, i2, i3) in 1..N with the first coordinate uniform:
    N odd: sum 3(N+1)/2 (class 0);
    N even: sums 3N/2 + 1 (class 1) and 3N/2 + 2 (class 2), each w.p. 1/2"""
    out = []
    if N % 2:
        m = (N - 1) // 2
        for x in range(1, N + 1):
            y = (x + m - 1) % N + 1
            out.append((F(1, N), (x, y, 3 * (m + 1) - x - y), 0))
    else:
        for cls, S in ((1, 3 * N // 2 + 1), (2, 3 * N // 2 + 2)):
            for x in range(1, N + 1):
                y = (x + N // 2 - 1) % N + 1
                out.append((F(1, 2 * N), (x, y, S - x - y), cls))
    return out


def five_odd(B, C):
    """B odd, C odd, 3(B+1)/2 <= C <= 5(B+1)/2: shift of the first coordinate,
    odd block on wrap-around"""
    N = (B + 1) // 2
    h = C - 3 * N
    out = []
    for p, (x, y, z), cls in core3_odd(N):
        d = h // 2 if N % 2 else ((h + 1) // 2 if cls == 1 else (h - 1) // 2)
        xs = x + d
        base = (2 * y - 1, 2 * z - 1)
        if xs > N:
            out.extend((p * q, (2 * (xs - N) - 1,) + base + parts) for q, parts in block_odd(B))
        else:
            out.append((p, (2 * xs - 1,) + base))
    return out, 5


# ------------------------------------------------------------------ regime IV (B odd, upper edge)
def iv3(B, C):
    """B odd, C even, B + 3 <= C < 3(B+1)/2, three parts (two odd, at most one even)"""
    N = (B + 1) // 2
    g = (C - 2 * N) // 2
    Dn = N * (N * N - 1) * (N - g)
    comps = [(F(N + 1 - 2 * g, N + 1), pair(C, B, 'oo'))]
    for a in range(1, g + 1):
        if a == 1:
            u = F(2 * (N + 1 - g), N * (N + 1))
        else:
            u = F(2 * (N - g + a - 1) * (N * N - 2 * (a - 1) * N + g - 2 * a + 1), Dn)
        comps.append((u, add(2 * a - 1, pair(C - 2 * a + 1, B, 'oe'))))
    for a in range(1, g):
        v = F(2 * ((g - a) * N - a) * (N - g + a), Dn)
        comps.append((v, add(2 * a, pair(C - 2 * a, B, 'oo'))))
    return mix(*comps), 3


def iv4(B, C):
    """B odd, C odd, 3(B+1)/2 < C < 2(B+1), four parts (three odd, at most one even)"""
    N = (B + 1) // 2
    h = C - 3 * N
    m = (N - 1 - h) // 2
    comps = [(F(h, N + 1), product(pair(N + h - 1, B, 'oo'), pair(2 * N + 1, B, 'oe')))]
    for j in range(m + 1):
        comps.append((F(4 * (N - j) * (h + 3 * j), N * (N + 1) * (N + h - 1)),
                      add(N + h + 2 * j, pair(2 * N - 2 * j, B, 'oo'))))
    return mix(*comps), 4


# ------------------------------------------------------------------ regime III (B odd, lower edge)
def iii_two(B, C):
    """C = B + 2: odd-even pair (o, C - o), o uniform over the odd numbers in 3..B"""
    return pair(C, B, 'oe'), 2


def iii_four(B, C):
    """C = B + 4: pairs (o, C - o), o odd in 5..B, each w.p. (N-3)/(N-1)^2;
    {3} + odd pair, same weight; {1} + odd pair w.p. 2/(N-1)"""
    N = (B + 1) // 2
    w = F(N - 3, (N - 1) ** 2)
    comps = [(w, [(F(1), (o, C - o))]) for o in range(5, B + 1, 2)]
    comps.append((w, add(3, pair(C - 3, B, 'oo'))))
    comps.append((F(2, N - 1), add(1, pair(C - 1, B, 'oo'))))
    return mix(*comps), 3


# ---------------------------------------------------------------- the lower edge with C >= B + 6
def windowed(B, C):
    """Proposition 4: w = (C - B)/2 - 1 odd and N = (B + 1)/2 = 3hw with h >= 2.  Triples from
    cores on blocks of w odd values; pairs (odd value 2k - 1, C - 2k + 1) with weight
    A0 min(h, ceil((N + 1 - k)/w))"""
    N, r = (B + 1) // 2, (C - B) // 2
    w = r - 1
    h, rem = divmod(N, 3 * w)
    assert w % 2 == 1 and rem == 0 and h >= 2
    m = (w - 1) // 2
    A0 = F(6 * w, N * (N - 1))
    out = []
    for a in range(h):
        for x in range(1, w + 1):
            y = (x + m - 1) % w + 1
            z = 3 * (m + 1) - x - y
            idx = (a * w + x, (2 * h - 1 - a) * w + y, h * w + (w + 1) // 2 + z)
            out.append((A0, tuple(sorted(2 * i - 1 for i in idx))))
    for k in range(h * w + (3 * w + 3) // 2, N + 1):
        out.append((A0 * min(h, -(-(N + 1 - k) // w)), (2 * k - 1, C - 2 * k + 1)))
    return out, 3


def staircase(B, C):
    """Pair weights of the lower edge with C >= B + 6 in units of A0 (Section 7.4): beta_j for
    the even deficit 2j, j = 0..N.  With w = (C - B)/2 - 1 and T = N(N - 1 - 2w)/(6w), for an
    integer H >= 1 put R = T - wH(H - 1)/2, L = floor(R/H), f = R - HL and J = Hw + L; then
    beta_j = min(H, ceil(j/w) - 1) for w < j <= J, beta_{J+1} = f and beta_j = 0 otherwise.
    H is the least height for which the support ends below N.  Returns (beta, H)."""
    N, w = (B + 1) // 2, (C - B) // 2 - 1
    T = F(N * (N - 1 - 2 * w), 6 * w)
    for H in range(1, N):
        R = T - F(w * H * (H - 1), 2)
        if R < 0:
            break
        L = R.numerator // (R.denominator * H)
        f = R - H * L
        J = H * w + L
        if J + (f > 0) <= N - 1:
            beta = [F(0)] * (N + 1)
            for j in range(w + 1, J + 1):
                beta[j] = F(min(H, -(-j // w) - 1))
            beta[J + 1] += f
            assert sum(beta) == T
            return beta, H
    raise AssertionError(('no staircase', B, C))


# ---------------------------------------------------------------- induction on N (Section 7.5)
# An index configuration for (N, w) consists of pair weights beta[0..N] in units of A0 (the pair
# with even deficit 2j has weight A0 beta_j), triples (weight in units of A0, (i, j, k)) of indices
# of odd deficits with i + j + k = N + w + 2, and intervals (weight, u, v) whose indicators add
# up to beta.

def good_interval(N, u, v):
    """the condition of Lemma 14"""
    if u + v <= N:
        return 2 * u + 4 * v >= 2 * N + 1
    return 4 * u + 2 * v <= 4 * N + 2


def half_diagonal(N, w, m, c, lam):
    """for x in [1, m]: weight lam/2 on (x, x+c, S-2x-c) and on (x, x+c+1, S-2x-c-1)"""
    S = N + w + 2
    out = []
    for x in range(1, m + 1):
        out.append((lam / 2, (x, x + c, S - 2 * x - c)))
        out.append((lam / 2, (x, x + c + 1, S - 2 * x - c - 1)))
    return out


def beta_of(N, intervals):
    beta = [F(0)] * (N + 1)
    for wt, u, v in intervals:
        for j in range(u, v + 1):
            beta[j] += wt
    return beta


def core_seed(w):
    """Proposition 6(a): the core on [1, 2w + 1], a configuration for N = 2w + 1 with beta = 0"""
    N = 2 * w + 1
    return N, [(F(1, 3), idx) for _, idx, _ in core3_odd(N)], []


def step(N, w, tri, ivs, shifted=False):
    """Proposition 5: a configuration for N + 3w from one for N; with shifted, ivs are intervals
    for N + 3w that add up to beta(. - 2w)"""
    N2 = N + 3 * w
    c = -(-(2 * N2 - 2 * w - 1) // 4)
    tri2 = [(wt, tuple(k + w for k in idx)) for wt, idx in tri] + half_diagonal(N2, w, w, c, F(1))
    ivs2 = list(ivs) if shifted else [(wt, u + 2 * w, v + 2 * w) for wt, u, v in ivs]
    ivs2 += [(F(1, 2), 2 * w + 1, N2 - c), (F(1, 2), 2 * w + 1, N2 - 1 - c),
             (F(1, 2), w + 1, w + c), (F(1, 2), w + 1, c)]
    return N2, tri2, ivs2


def pl_params(w, N):
    """Proposition 6(b): d = N - 2w - 1 and the coefficients p, q of
    beta = p 1_[w+1,N-1] + q rho"""
    d = N - 2 * w - 1
    assert w >= 2 and 1 <= d <= 3 * w - 1
    D = d ** 3 + 3 * w * d * d + 10 * w * w * d + 12 * w ** 3 + d * d + 11 * w * d + 6 * w * w
    q = F(N * d * (3 * w - d), 3 * w * D)
    p = F(N * d * (d * d - w * d + 6 * w * w + d + 3 * w), 3 * w * D)
    return d, p, q


def pl_potential(w, N):
    """Proposition 6(b): the weights u_1..u_N (u[0] unused) of the families of Lemma 16"""
    d, p, q = pl_params(w, N)
    S = N + w + 2
    A = (1 + (3 * w + 2) * q - 4 * p / (N * (N - w))) / (N - w - 1)
    alpha = q / (3 * w - d) if d <= w - 1 else q / (2 * d + 3)
    A2 = A - alpha * S
    u = [F(0)] * (N + 1)
    for k in range(1, w + 2):
        u[k] = A2 * (1 - F(3 * k, S))
    u[1] -= p / (N - w)
    u[w + 1] += 2 * p / (N * (N - w))
    for k in range(w + 2, N + 1):
        if d <= w - 1:
            u[k] = (q * (3 * k - 2 * d - 3) / (3 * w - d) if k <= N - w else
                    F(0) if k <= 2 * w else 3 * q * (k - 2 * w - 1) / (3 * w - d))
        else:
            u[k] = (q * (3 * k - 3 * w + d) / (2 * d + 3) if k <= 2 * w else
                    q * S * (3 * k - S) / ((3 * w - d) * (2 * d + 3)) if k <= N - w else
                    3 * q * (k - N + w - 1) / (2 * d + 3))
    return u


def pl_seed(w, N):
    """Proposition 6(b): triples (x, y, S-x-y), y in I_x, with weight u_x; the pair weights beta;
    and intervals good for N + 3w that add up to beta(. - 2w)"""
    d, p, q = pl_params(w, N)
    S = N + w + 2
    u = pl_potential(w, N)
    tri = []
    for x in range(1, N + 1):
        if u[x] > 0:
            for y in range(max(1, w + 2 - x), min(N, N + w + 1 - x) + 1):
                tri.append((u[x], (x, y, S - x - y)))
    beta = [F(0)] * (N + 1)
    for j in range(w + 1, N):
        beta[j] = p + q * max(0, N - w - j)
    ivs_next = [(p, 3 * w + 1, N + 2 * w - 1)]
    ivs_next += [(q, 3 * w + 1, m) for m in range(3 * w + 1, N + w)]
    return tri, beta, ivs_next


def lower_edge_config(w, N):
    """Theorem 2: a configuration (N, triples, beta) for N >= 2w + 2, from the configuration of
    Proposition 6 for the N0 in [2w + 1, 5w] with N0 = N mod 3w, raised by Proposition 5"""
    N0 = 2 * w + 1 + (N - 2 * w - 1) % (3 * w)
    if N0 == 2 * w + 1:
        N0, tri, ivs = core_seed(w)
        if N == N0:
            return N, tri, [F(0)] * (N + 1)
        N0, tri, ivs = step(N0, w, tri, ivs)
    else:
        tri, beta, ivs_next = pl_seed(w, N0)
        if N == N0:
            return N, tri, beta
        N0, tri, ivs = step(N0, w, tri, ivs_next, shifted=True)
    while N0 < N:
        N0, tri, ivs = step(N0, w, tri, ivs)
    return N, tri, beta_of(N, ivs)


def lower_edge_strategy(B, C):
    """case (III) with C >= B + 6: the strategy of A of Theorem 2, as (component, 3)"""
    N, w = (B + 1) // 2, (C - B) // 2 - 1
    N, tri, beta = lower_edge_config(w, N)
    A0 = F(6 * w, N * (N - 1))
    comp = [(A0 * beta[j], (C - 2 * j, 2 * j)) for j in range(N) if beta[j]]
    agg = {}
    for wt, idx in tri:
        key = tuple(sorted(2 * k - 1 for k in idx))
        agg[key] = agg.get(key, 0) + wt
    comp += [(A0 * wt, key) for key, wt in agg.items()]
    return comp, 3


def level_sets(beta):
    """intervals (weight, u, v) whose indicators add up to a unimodal beta"""
    out, prev = [], F(0)
    for th in sorted(set(x for x in beta if x > 0)):
        idx = [j for j in range(len(beta)) if beta[j] >= th]
        assert idx == list(range(idx[0], idx[-1] + 1)), 'not unimodal'
        out.append((th - prev, idx[0], idx[-1]))
        prev = th
    return out
