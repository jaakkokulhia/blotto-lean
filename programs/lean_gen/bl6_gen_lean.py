#!/usr/bin/env python3
"""BL6: generate the Lean files of Theorem 32 for K = 7 and K = 8 from bl6_certs_K<K>.json
(written by bl6_export.py).
    python3 bl6_gen_lean.py
writes Blotto/Range32K<K>Certs.lean and Blotto/Range32K<K>.lean."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', '..', 'Blotto')
RANGE = {7: 24, 8: 22}


def strat(S):
    return '[' + ', '.join(f"({a}, {w})" for a, w in S) + ']'


def wrap(s, ind='    '):
    """break a long list over lines at ', (' boundaries, at most 100 columns"""
    out, line = [], ''
    sep = ', (' if ', (' in s else ', '
    pre = '(' if sep == ', (' else ''
    for tok in s.split(sep):
        piece = tok if not line and not out else pre + tok
        if line and len(ind) + len(line) + len(piece) + 2 > 100:
            out.append(line + ',')
            line = piece
        else:
            line = piece if not line else line + ', ' + piece
    out.append(line)
    return ('\n' + ind).join(out)


def name(kind, K, A, B):
    return f"v{kind}_{K}_{A}_{B}"


def gen(K):
    certs = json.load(open(os.path.join(HERE, f'bl6_certs_K{K}.json')))
    amax = RANGE[K]
    n5 = sum(c['kind'] == 5 for c in certs)
    n2 = len(certs) - n5
    c_lines = [f"""import Blotto.Range32K7Check

/-!
# Theorem 32, `K = {K}`: the certificates

For each of the {n5} cases `(A, B)` of Theorem 5 of Dziubiński (2025) with `K = {K}`, `A ≤ {amax}`,
optimal strategies of both players certifying the value `V*(A,B,{K})`, and for each of the {n2}
cases of his Theorem 2, strategies certifying `thm2Formula A B {K}`.  Each strategy is a list of
partitions of `A` (or `B`) into `{K}` parts with whole-number weights, played in random order.
The strategies were computed by `programs/lean_gen/bl6_export.py` (exact simplex of
`programs/parts/p07/blotto7.py`); `R32.isValue_of_checkK` turns the kernel-evaluated check into
`IsValue`.
-/

namespace Blotto

namespace R32
"""]
    for c in certs:
        A, B, kind = c['A'], c['B'], c['kind']
        f = 'Vstar' if kind == 5 else 'thm2Formula'
        c_lines.append(f"""-- value {c['value']}
theorem {name(kind, K, A, B)} : IsValue {A} {B} {K} ({f} {A} {B} {K}) :=
  isValue_of_checkK (K := {K}) (A := {A}) (B := {B})
    (L := {wrap(strat(c['x']), '      ')})
    (M := {wrap(strat(c['y']), '      ')})
    (by norm_num) (by decide +kernel)
""")
    c_lines.append("end R32\n\nend Blotto\n")
    open(os.path.join(OUT, f'Range32K{K}Certs.lean'), 'w').write('\n'.join(c_lines))

    m_lines = [f"""import Blotto.Range32K{K}Certs

/-!
# Theorem 32, `K = {K}`, `A ≤ {amax}`

Every case of Theorem 5 of Dziubiński (2025) with `K = {K}` and `A ≤ {amax}` ({n5} cases) has the
value `V*(A,B,{K})`, and every case of his Theorem 2 in the same range ({n2} cases) has the value
given by the first two terms of the printed formula (15).
-/

namespace Blotto

namespace R32
"""]
    for kind, hyp, f in ((5, 'Thm5Hyp', 'Vstar'), (2, 'Thm2Hyp', 'thm2Formula')):
        for A in range(amax + 1):
            Bs = sorted(c['B'] for c in certs if c['A'] == A and c['kind'] == kind)
            head = (f"theorem t{kind}_{K}_{A} (B : ℕ) (h : {hyp} {A} B {K}) :\n"
                    f"    IsValue {A} B {K} ({f} {A} B {K}) := by\n")
            if not Bs:
                m_lines.append(head + f"  exfalso; unfold {hyp} at h; omega\n")
                continue
            lo, hi = Bs[0], Bs[-1]
            m_lines.append(head + f"""  have h1 : {lo} ≤ B := by unfold {hyp} at h; omega
  have h2 : B ≤ {hi} := by unfold {hyp} at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [{wrap(', '.join(name(kind, K, A, B) for B in Bs), '            ')}]
""")
    m_lines.append("end R32\n")
    bullets = '\n'.join(f"  · exact ⟨R32.t5_{K}_{A} B, R32.t2_{K}_{A} B⟩" for A in range(amax + 1))
    m_lines.append(f"""/-- Theorem 32 for `K = {K}`: for `A ≤ {amax}`, every case of Theorem 5 of Dziubiński (2025) has
the value `V*(A,B,{K})`, and every case of his Theorem 2 has the value `thm2Formula A B {K}`. -/
theorem thm32_K{K} : ∀ A B, A ≤ {amax} →
    (Thm5Hyp A B {K} → IsValue A B {K} (Vstar A B {K})) ∧
      (Thm2Hyp A B {K} → IsValue A B {K} (thm2Formula A B {K})) := by
  intro A B hA
  interval_cases A
{bullets}

end Blotto
""")
    open(os.path.join(OUT, f'Range32K{K}.lean'), 'w').write('\n'.join(m_lines))
    print(K, n5, n2)


if __name__ == '__main__':
    for K in RANGE:
        gen(K)
