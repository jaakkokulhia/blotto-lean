# Programs

The programs of the paper, with their stored output. The appendix of the paper names them by paths
relative to this folder.

| File | What it is |
|---|---|
| `parts/p07/blotto7.py` | the corrections to earlier formulas: exact values in the Lotto form |
| `parts/p09/blotto9.py` | the lower part of the unsolved range, `l ≥ 1` |
| `parts/p10/blotto10.py`, `parts/p10/families.py` | the upper part, `l ≤ 0`, with the families of strategies |
| `parts/p10/gen_iii.py`, `parts/p10/gen_iii2.py` | the searches by linear programming that found the strategies of case (III) stored in `parts/p10/data/` (NumPy, SciPy); `blotto10.py` checks the stored strategies in exact arithmetic |
| `parts/p*/blotto*.json` | the stored output of the three programs |
| `parts/p10/data/` | values of games computed in advance (`mid_K*.json`, `vals_K*.json`), which `blotto10.py` compares with its formulas, and the strategies of case (III) (`iii_*.json`), which it checks |
| `lean_gen/` | the generators of the certificate files `Blotto/Range32K*.lean` of the Lean proof of Theorem 32, with their exported data |

The programs need Python 3 and only its standard library, except `gen_iii.py` and `gen_iii2.py`.
They work in exact integer and rational arithmetic and stop with an error if a check fails.

| Part | Program | Output | Run time |
|---|---|---|---|
| lower part, `l ≥ 1` | `parts/p09/blotto9.py` | `blotto9.json` | about 150 s |
| upper part, `l ≤ 0` | `parts/p10/blotto10.py` (with `families.py`) | `blotto10.json` | about 1100 s (the ranges are set in the header of the program) |
| corrections | `parts/p07/blotto7.py` | `blotto7.json` | a few minutes |

Run each program in its own folder.
