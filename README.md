# The non-symmetric discrete Colonel Blotto game: the Lean formalisation

This repository is a Lean 4 project with the proofs of the results of the paper *The Non-Symmetric
Discrete Colonel Blotto Game: The Value in the Unsolved Range*, by Jaakko Kulhia: its 33 lemmas,
propositions, theorems and corollaries (Conjecture 33 is open). The declarations are in `Blotto/`
(namespace `Blotto`), and the folder `programs/` holds the programs of the paper. The paper marks
every verified result with the name of its declaration and lists these results, with their
declarations, before its references. The numbers in this file are those of the paper, which numbers
its results in one sequence.

## The game

Player A splits `A` units and player B splits `B` units over `K` battlefields, in whole numbers.
A battlefield is won by the player who puts more units on it; the payoff to A is (battlefields
won by A − battlefields won by B)/`K`. A mixed strategy is a finite list of allocations with
non-negative rational weights summing to one, and `IsValue A B K v` is a certificate: a strategy
of A that gains at least `v` against every allocation of B, and a strategy of B that loses at
most `v` against every allocation of A. `IsValue.unique` shows the value is unique.

## The results

Of the 34 numbered results of the paper, 33 are marked with a declaration; Conjecture 33 is open.
The table gives, in full, the declaration that the paper names, and the conditions under which
it is verified. Other names are relative to the namespace `Blotto`.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:lotto` | `Blotto.lotto_optimal` | every `K`; also `Mixed.gain_shuffle`, `Mixed.loss_shuffle`, `lotto_form` |
| Lemma 2 | `lem:short` | `Blotto.value_of_shortfalls` | also `Mixed.lgain_eq`, `Mixed.lloss_eq`, `Mixed.e_anti`, `Mixed.δ_mono` |
| Lemma 3 | `lem:merge` | `Blotto.merge_value` | (a) `merge_a`, without the assumption `1 ≤ ℓ ≤ B − 1`; (b) `merge_b` |
| Lemma 4 | `lem:deficit` | `Blotto.value_of_deficits` | also `Mixed.y_eq_Phi` |
| Lemma 5 | `lem:Phi` | `Blotto.Phi_step` | also `Phi_zero`, `Phi_parity` |
| Lemma 6 | `lem:cert` | `Blotto.cert_b_Phi` | (b) for `Φ_μ`; `cert_b`, with the condition `δ(0) = 0`, which the proof uses; (a) `cert_a` |
| Theorem 7 | `l:thm:main` | `Blotto.theorem7` | the four cases `plateau`, `triangle`, `triangle_K2`, `triangle_prime` |
| Proposition 8 | `l:prop:exception` | `Blotto.prop8` | |
| Corollary 9 | `l:cor:two` | `Blotto.cor9` | the failure at `(ℓ, B) = (1, 3)` `cor9_fails` |
| Lemma 10 | `l:lem:f` | `Blotto.fstep_a` | `d ≥ 2`; (a) also `fstep_a'`; (b) `fstep_b` |
| Theorem 11 | `u:thm:main` | `Blotto.theorem11` | every game of `𝓡` |
| Proposition 12 | `u:prop:B` | `Blotto.prop12` | the cases `prop12_I` to `prop12_IV` |
| Lemma 13 | `u:lem:three-even` | `Blotto.three_even` | |
| Lemma 14 | `u:lem:four-even` | `Blotto.four_even` | |
| Lemma 15 | `u:lem:odd-even` | `Blotto.odd_a` | (a); (b) `odd_b`, (c) `odd_c` |
| Lemma 16 | `u:lem:II-even` | `Blotto.II_even` | |
| Lemma 17 | `u:lem:II-odd` | `Blotto.II_odd_o` | odd `N`; even `N` `II_odd_e` |
| Lemma 18 | `u:lem:IV3` | `Blotto.IV_three` | |
| Lemma 19 | `u:lem:IV4` | `Blotto.IV_four` | |
| Lemma 20 | `u:lem:III` | `Blotto.III_a` | (a); (b) `III_b` |
| Proposition 21 | `u:prop:A` | `Blotto.prop21` | |
| Proposition 22 | `u:prop:structure` | `Blotto.prop22b` | (b); (a) `prop22a`; for every strategy whose parts lie in `[1, B+1]` |
| Lemma 23 | `u:lem:unimodal` | `Blotto.lemma23` | also `lemma23_Gam`, `lemma23_config` |
| Proposition 24 | `u:prop:windowed` | `Blotto.prop24_value` | also `prop24_shortfall` |
| Lemma 25 | `u:lem:good` | `Blotto.sup_combL` | |
| Lemma 26 | `u:lem:ramp` | `Blotto.sup_rho` | |
| Proposition 27 | `u:prop:step` | `Blotto.newL_good` | `w ≥ 2`; the configuration `Config.step`, with `Config.step_marg`, `Config.step_β` and `stepBeta_combL` |
| Lemma 28 | `u:lem:pairs` | `Blotto.Seed.tm_T` | the marginal; that `M` is symmetric and `Mκ = 0` is not formalised (the proof of Proposition 29(b) does not use it) |
| Proposition 29 | `u:prop:seeds` | `Blotto.Seed.seed_sup` | (b), the superadditivity; (a) `coreConfig`; the rest of (b) `Seed.seedConfig`, `Seed.seedL_good`, `Seed.seed_shift`, and `u ≥ 0` by `Seed.keyIneq` |
| Theorem 30 | `u:thm:induction` | `Blotto.theorem30` | the declaration states that a configuration with superadditive `Γ` exists for every such `N`; the value is `lowerIII_big` with `prop12`, part of `theorem11` |
| Proposition 31 | `c:prop:small` | `Blotto.prop31` | |
| Theorem 32 | `c:thm:range` | `Blotto.theorem32` | the counts `theorem32_counts` |
| Conjecture 33 | `c:conj` | not marked | open |
| Theorem 34 | `c:thm:six` | `Blotto.theorem34` | |

### Section 3 and Section 4: the range and the Lotto form

- **Section 3** (`range_covered`): every game in the range (1) satisfies the hypotheses of
  Theorem 7 or those of Theorem 11.
- **Section 4, Lemmas 1 to 6** (`Lotto.lean`, `Shortfall.lean`), for every `K` and in general
  form:
  - Lemma 1 (`Mixed.gain_shuffle`, `Mixed.loss_shuffle`, `lotto_optimal`, `lotto_form`): a
    partition played in random order (`Mixed.shuffle`, each of the `K!` orders with equal weight)
    gets `S(ξ, y)/K²` against every allocation, and the Lotto game and the Blotto game have the
    same value certificates;
  - Lemma 2 (`Mixed.lgain_eq`, `Mixed.lloss_eq`, `Mixed.e_anti`, `Mixed.δ_mono`,
    `value_of_shortfalls`): the shortfall identities, monotonicity and the value criterion;
  - Lemma 3 (`merge_a`, `merge_b`, `merge_value`): merging;
  - Lemma 4 (`Mixed.δ_eq_Phi`, `Mixed.e_eq_y`, `Mixed.lgain_deficit`, `Mixed.lloss_deficit`,
    `sum_deficit_ge`, `value_of_deficits`): deficits, with `y_η = Φ_ρ` on `[0, B]`
    (`Mixed.y_eq_Phi`);
  - Lemma 5 (`Phi_zero`, `Phi_step`, `Phi_parity`): the increments of `Φ`;
  - Lemma 6 (`cert_a`, `cert_b`, `cert_b_Phi`): certificates for A.

### The lower part of the range: Theorem 7, Proposition 8, Corollary 9 and Lemma 10

- **Lemma 10** (`Step.lean`: `fstep_coord`, `fstep_mono`, `fstep_a`, `fstep_a'`, `fstep_b`): the
  step function `f(u) = 2⌈u/d⌉ + [d ∣ u]` for `u ≥ 0`, `f(u) = 0` for `u < 0`, its closed form
  `f(αd + β) = 2α + 1 + [β > 0]`, monotonicity, part (a) with the characterisation of equality,
  and part (b).
- **Theorem 7** (`theorem7`): for `K ≥ 2`, `ℓ = A - (K-1)(B+1) ≥ 1`, `B ≥ ℓ + 1` and not
  (`K ≥ 3`, `ℓ = 1`, `B = 3`), `v(A, B, K) = 1 - D/K²` with `D = D7 ℓ B` the number `D` of the
  theorem. The four cases of Section 7 are separate theorems, each with the strategies of the
  paper played in random order:
  - `s < ℓ` (`plateau`, `LowerPlateau.lean`), with `D = 4j/(j+1)`;
  - `s = ℓ ≥ 2` (`triangle`, `LowerTriangle.lean`);
  - `s = ℓ = 1`, `K = 2` (`triangle_K2`), by the direct argument of Section 7.4;
  - `s = ℓ = 1`, `K ≥ 3`, `j ≥ 2` (`triangle_prime`, `LowerPrime.lean`), with `η'`;
  the last three have `D = 2j/(j+1) + 2(j+1)/(j+2)`.
- **Outside the range** (`Outside.lean`):
  - Proposition 8 (`prop8`): for `K ≥ 3`, `v(4K - 3, 3, K) = 1 - 9/(4K²)`, with the strategies
    of the paper played in random order (`xi8` in deficit form, `eta8`);
  - Corollary 9 (`cor9`): for `K ≥ 3`, `ℓ ≥ 1`, `B ≥ ℓ + 1` and `(ℓ, B) ≠ (1, 3)`,
    `v(A, B, K) = 1 - (4/K²)(1 - v(B + ℓ + 1, B, 2))`; and at `(ℓ, B) = (1, 3)` the identity fails,
    with `v(5, 3, 2) = 5/12` (`cor9_fails`);
  - the general argument of Section 16 (`sec16`): for `K ≥ 3`, `B = m`, `A = Km + r`,
    `m + r ≥ K` and `r ≤ K - 2`, the value is never `r/K²`, and it equals `1 - (K - r)/K²`
    exactly when `r = K - 2`; and the example `v(9, 3, 3) = 3/4` (`value_9_3`).

### The upper part of the range: Theorem 11 and Propositions 12 to 30

- **Proposition 12** (`UpperB.lean`: `prop12`, `prop12_y`, `upper_of_deficits`): for every game
  of `𝓡` (`InR`), `v(A, B, K) ≤ 1 - D/K²` with `D = D11 A B K` the number `D` of Theorem 11,
  certified by the strategies `η_E` (`etaE`), `η_low` (`etaLow`), `η_up` (`etaUp`) and `η_GL`
  (`etaGL`), played in random order. The four cases are `prop12_I` to `prop12_IV`; each states
  `∑ₖ y_η(cₖ) ≥ D` for integers `cₖ ∈ [0, B+1]` with `∑ₖ cₖ ≥ C`. This is the upper half of
  Theorem 11.
- **Strategies of A in deficit form** (`Deficit.lean`): a strategy of A given by the deficits of
  its parts below `B + 1` (`DStrat`), with mixtures, `{z} + X`, `X ⊕ Y`, uniform pairs over
  arithmetic progressions (`pairAP`), the blocks `𝖤`, `𝖯`, `𝖮`, the marginal `M`, and Lemma 6
  for such strategies (`lower_of_lin`, `lower_of_sup`).
- **Lemmas 13 to 20** (`ABaseEven.lean`, `ABaseOdd.lean`, `AEdge.lean`), each with the
  strategy of the paper and its marginal:
  - Lemma 13 (`three_even`), Lemma 14 (`four_even`), Lemma 15(a), (b), (c) (`odd_a`, `odd_b`,
    `odd_c`), for `B = 2n`, with `δ(t) = μt` or `δ(t) ≤ μt`, `μ = C/(n(n+1))`;
  - Lemma 16 (`II_even`) and Lemma 17 (`II_odd_o` for odd `N`, `II_odd_e` for even `N`), for
    `B = 2N - 1`, with `δ(t) = Ct/N²`;
  - Lemma 18 (`IV_three`) and Lemma 19 (`IV_four`), with marginal `M^{α,β}` (`Mab`), whose
    shortfall is `αt - β` on `[1, B-1]` and `αB - 2β` at `B` (`Phi_Mab`) and is superadditive
    (`Phi_Mab_sup`);
  - Lemma 20(a) (`III_a`, marginal `M^{α,β}`) and 20(b) (`III_b`, marginal `Mlow`, shortfall
    `Phi_Mlow`, superadditive by `Phi_Mlow_sup`).
- **Proposition 21** (`Assembly.lean`: `prop21`, with the cases `lowerI`, `lowerII_even`,
  `lowerII_odd`, `lowerIII`, `lowerIV`): for every game of `𝓡` except case (III) with
  `C ≥ B + 6`, `v(A, B, K) ≥ 1 - D/K²`. With Proposition 12 this gives **Theorem 11** for these
  games (`theorem11_partial`): `v(A, B, K) = 1 - D/K²`.
- **Proposition 22** (`Structure.lean`): `prop22a`, `prop22b`, in full, for every strategy whose
  parts lie in `[1, B+1]` (no assumption on `a_N`): a strategy that guarantees `D` against every
  partition of `B` has only pure strategies with one odd and one even, or three odd, deficits, and
  satisfies (10) with the constant `A* = A₀`; conversely, (10) gives `δ(s) + δ(B−s) = δ(B) = D`
  for `s ≠ 1, B−1`, and with superadditivity the guarantee `D`.
- **Lemma 23, Proposition 24** (`Windowed.lean`): `lemma23`, `lemma23_Gam`, `lemma23_config`
  (a symmetric `d`, nondecreasing up to `N`, has a superadditive partial sum; unimodal pair
  weights give a superadditive shortfall); `prop24_shortfall`, `prop24_value`: for odd `w ≥ 3`,
  `h ≥ 2`, `N = 3hw`, the windowed strategy guarantees `D` against every partition of `B`, and
  `v(A, B, K) = 1 − D/K²` for every `K ≥ 3`; `winB_pi` matches the pair weights with the paper's
  `π_k`.
- **Case (III) with `C ≥ B + 6`** (Section 14, `EdgeGamma.lean`, `EdgeConfig.lean`,
  `EdgeStep.lean`, `EdgeSeed.lean`, `EdgeInduction.lean`), with `B = 2N - 1`,
  `C = B + 2w + 2`, `w ≥ 2`, `N ≥ 2w + 2`:
  - configurations (`Config`) and their strategies, with the marginal (10) for `a_N = A₀`, the
    shortfall `δ(t) = A₀(t + Γ(t))`, `δ(B) = D`, and the lower bound when `Γ` is superadditive
    (`Config.lower`; Proposition 22(b) for these strategies, with the reduction of Section 14.2);
  - Lemma 25 (`sup_combL`) for nonnegative combinations of indicators of good intervals, and
    Lemma 26 (`sup_rho`) for the ramp `ρ`;
  - Proposition 27 (`Config.step`, `Config.step_marg`, `Config.step_β`, `stepBeta_combL`,
    `newL_good`, `GoodList.shL`): the step `N ↦ N + 3w`, and that it keeps the pair weights a
    combination of good intervals;
  - Proposition 29(a) (`coreConfig`) and Lemma 28 (`Seed.tm_T`);
  - Proposition 29(b) (`Seed.seedConfig`, `Seed.seed_sup`, `Seed.seedL_good`,
    `Seed.seed_shift`), with `u ≥ 0` from `Seed.keyIneq` for every `w ≥ 2`, and the exact check
    of the paper for `w ≤ 6` reproduced separately as a kernel computation
    (`Seed.u_nonneg_small`, `decide +kernel`);
  - Theorem 30: a configuration with superadditive `Γ` for every such `N` (`theorem30`), the
    lower bound `v(A, B, K) ≥ 1 - D/K²` (`lowerIII_big`), and with Proposition 12 the value.
- **Theorem 11** (`theorem11`): for every game of `𝓡`, `v(A, B, K) = 1 - D/K²`.

### Corrections: Proposition 31, Theorems 32 and 34, and the example of Section 16

- **Proposition 31** (`prop31`): `v(4,3,3) = 2/9`; the game satisfies the hypotheses of the
  printed formula (15), which gives `5/18`, so that formula is false at `(4,3,3)`; the corrected
  `V*` gives `2/9`.
- **Theorem 32** (`Range32.lean`): `theorem32`: for `K = 3, …, 8` with `A ≤ 49, 37, 31, 27, 24, 22`
  respectively, the value is `V*` in every case of Theorem 5 of Dziubiński and is given by Theorem 2
  of the same paper in every case of that theorem; `theorem32_counts`: there are 565 and 657 such
  cases, and 500 of the first kind have `2R ≠ K`, where the printed formula differs from `V*` and so
  fails. Each case is certified by optimal strategies of both players checked by kernel evaluation
  (`Range32K3*.lean`, …, `Range32K8*.lean`, written by the generators in `programs/lean_gen/`).
- **Theorem 34** (`theorem34`, `six_cases`): the values of the six games with `K = 3` and
  `(A,B)` in `(7,5)`, `(13,9)`, `(13,11)`, `(19,13)`, `(19,15)`, `(19,17)`, from the strategies of
  Appendix A. The value equals `V*` for `(7,5)`, `(13,9)` and `(19,13)`; for the other three it
  is `43/288`, `47/225` and `367/3564`, in each case below `V*`.
- **The example of Section 16** (`value_12_4`): `v(12,4,3) = 7/9`.

The certificates for `K = 3` (Proposition 31, Theorem 34, the examples of Section 16 and the
cases of Theorem 32 with `K = 3`) are checked by a general lemma, `isValue_of_check`, which
reduces a certificate to a finite computation over allocations up to order; the cases of
Theorem 32 with `K = 4` are checked by `K4.isValue4_of_check`, those with `K = 5, 6` by
`R32K56.isValue_of_checkK` and those with `K = 7, 8` by `R32.isValue_of_checkK`. The computations
run in the kernel (`decide +kernel`, no `native_decide`).

## Differences from the paper

- `printed` and `V*` are written with the remainder `R = A mod K` in place of the paper's notation.
- In the range (1), `⌊A/K⌋` and `⌈A/K⌉` are the floor and ceiling over `ℚ`.
- The weights of the strategies are those of the paper's data file
  `programs/parts/p07/blotto7.json`, scaled to a common denominator.

- Lemma 3(a) is proved without the assumption `1 ≤ ℓ ≤ B - 1`, which it does not use.
- Lemma 3(b) takes `ℓ` as a natural number equal to `A - (K-1)(B+1)`.
- Lemma 6(b) needs `δ_ξ(0) = 0`, which its proof uses but its statement does not list.
  `δ_ξ(0) = 0` holds for `δ_ξ = Φ_{M_ξ}`, the function of Lemma 4 that the text before
  Lemma 6 refers to, but not for the `δ_ξ` of Lemma 2 when `ξ` has parts equal to 0. It is
  stated as `cert_b` with `f(0) = 0` as a hypothesis and as `cert_b_Phi` for `Φ_μ`, where the
  hypothesis holds by Lemma 5.
- Lemma 10 assumes `d ≥ 2`, as in Section 7 where `d = ℓ + 1`; `⌈u/d⌉` is the ceiling over `ℚ`.
  Part (a) is stated twice: with `uᵢ = αᵢd + βᵢ` given (`fstep_a`) and with `βᵢ = uᵢ mod d`
  (`fstep_a'`).
- In Theorem 7, `j = ⌊B/(ℓ+1)⌋` and `s = B mod (ℓ+1)`, and `ℓ` is a natural number equal to
  `A - (K-1)(B+1)`. `IsValue` asserts that optimal strategies exist; the strategies `ξ`, `η` and
  `η'` of the paper are the definitions `xiP`, `etaP` (`s < ℓ`), `xiT`, `etaT` (`s = ℓ`) and `etaQ`
  (`η'`), and the case theorems are proved with them, played in random order.
- The weights of `η'` are doubled to the common denominator `(j+1)(j+2)` instead of
  `W = (j+1)(j+2)/2`; the strategy is the same.
- The proofs work in the coordinates `t = qd + r`, `0 ≤ r < d`, with closed forms for `δ_ξ` and
  `y_η` that do not use `f`; Lemma 10 is proved separately and is not used by them.
- `IsUpper A B K v` is the half of `IsValue` that concerns B: a strategy of B that concedes at
  most `v` against every allocation of A.
- In `D11` the cases are tested in the order (I), (III), (IV), (II); the paper notes that (III)
  and (IV) exclude each other in `𝓡`, and Proposition 12 holds in either case.
- The case theorems use weaker hypotheses than `𝓡`: all need `K ≥ 3`; (I) needs `B ≥ 2` even;
  (II) needs `B` odd; (III) needs `B ≥ 3` odd, `C` odd and `C ≥ B + 2`; (IV) needs `B` odd and
  `C - K` odd. Condition (2) and the inequalities `2C < 3(B+1)` and `2C > (K-1)(B+1)` that
  define (III) and (IV) are not used.
- `η_GL` is defined directly, with weights `(w_low + w_up)/(2(n+1)²)`; this is the mixture of
  the paper, and for `B = 1` (`w_low = 0`) it is `η_up`.
- The value `y(B+1)` is bounded by `y(B+1) ≥ K + 1 ≥ 4`, which the proof in the paper also uses.
- The strategies of A in Sections 12 and 13 are lists of deficit lists with weights; a strategy
  of A is obtained from them by `toMixed` (parts `B + 1 - d`, the remaining battlefields `B + 1`)
  and played in random order.
- Lemma 14 for `s = 1` and `s = n + 1`, and Lemma 16 for `g = 0` and `g = N`, are the blocks `𝖯`,
  `𝖤 ⊕ 𝖯`, `𝖮` and `𝖮 ⊕ 𝖮`: there the mixture of the paper has a component of probability 0 that
  is not defined (`U_ee(2)`, `U_oo(0)`), and it is left out.
- In Lemma 15(c) with `C = 2B + 1` the component `U(C)` has probability 0 and is empty; the list
  keeps a component `(B, B, 1)` with weight 0 in its place.
- Lemma 15(a) and (c) give `δ(t) ≤ μt`, which is what Lemma 6(a) needs.
- Lemma 17 is stated with 0-based indices: `i ∈ [0, N)` stands for the odd value `2i + 1`. The
  cores are given by explicit formulas (`fA` for the shift, `fBo`, `fCo` for odd `N`, `fBe`,
  `fCe` for even `N`), and for even `N` the two classes are a mixture with weights `1/2`.
- Lemma 19 is stated with `N = h + 1 + 2m`, which is the condition that `C = 3N + h` is odd and
  `m = (N - 1 - h)/2`.
- Lemmas 18 to 20 are stated as `Φ_M = Φ_{M^{α,β}}` (or `Φ_{Mlow}`) on `[0, B]`. The
  superadditivity of the shortfall in Lemma 20(b) is proved from its closed form
  `δ(t) = at + w(t - 1)` for `1 ≤ t ≤ B - 2`, `a(B-1) + w(B-3)` at `B - 1`, `aB + w(B-2)` at `B`,
  instead of the argument about runs of increments.
- The numbers of blocks in Proposition 21 are given by divisions instead of the least `m` of the
  paper. In case (I), `m = ⌊(C - B - 1)/(B + 2)⌋` blocks `𝖯` and a base with
  `C₀ = C - m(B + 2) ∈ [B + 1, 2B + 2]`: Lemma 15(a) if `C₀ = B + 1`, Lemma 13 or 15(b) if
  `C₀ < 3B/2`, Lemma 14 or 15(c) otherwise. The blocks `𝖤` and the separate construction for
  odd `K` are not needed: `2m + 3 ≤ K`, and `2m + 4 ≤ K` when `C₀ ≥ 3B/2`, follow from `2C < KB`.
  In case (II) with odd `C`, `m = ⌊(C - 3N)/(2N)⌋` and `C₀ ∈ [3N, 5N)`; where the paper takes
  `C₀ = 5N` this takes `C₀ = 3N` and one more block, with the same number of parts.
- `theorem11_partial` and `prop21` take the hypotheses `(A, B, K) ∈ 𝓡` and not (case (III) and
  `C ≥ B + 6`), with the cases of `D11`.
- Section 14 is formalised for strategies with `a_N = A₀`, which is all that Theorem 30
  needs (Proposition 22 itself is proved in general in `Structure.lean`): a configuration is a
  structure (`Config`) with `β`, the weighted triples and the marginal identity, and
  Proposition 22(b) is proved for its strategy. The stored strategies of Section 14.4 are not
  formalised; they are not used by Theorem 30.
- Lemma 25 is stated for `Γ`: `Γ` is superadditive on `[1, 2N - 1]` when `β` is a nonnegative
  combination of indicators of intervals `[u, v]` with `1 ≤ u ≤ v ≤ N - 1` that are good for `N`.
  The shortfall `A₀(t + Γ(t))` is then superadditive because `t` is additive. Lemmas 25 and 26
  are proved from closed forms of `Γ` (counts of integers in intervals), checked by `omega`,
  instead of the argument of the paper.
- In Proposition 27 the number `c = ⌈(2N' - 2w - 1)/4⌉` is written `⌊(N + 2w + 1)/2⌋`, which is
  the same number. That the new intervals are good for `N' + 3w` (`newL_good`) is proved for
  `w ≥ 2`, the case of Theorem 30; for `w = 1`, `N = 3` one of them is empty.
- Lemma 28: only the marginal `Mu` of the mixture is formalised (`Seed.tm_T`); that `M` is
  symmetric and that `Mκ = 0` are not, since the proof of Proposition 29(b) below does not use
  them.
- Proposition 29(b): the marginal identity `Mu = τ` is proved from the differences
  `(Mu)_{k+1} - (Mu)_k = τ_{k+1} - τ_k`, for every `q` with `p = qR`, the value at `k = w + 1`,
  and the moment identity `w ∑ β = N(N - 1 - 2w)/6` for the value of `q`, instead of the
  computation with `v = u - ακ`.
- Proposition 29(b), `u ≥ 0`: the paper bounds `u₁` for `w ≥ 7` and checks `u ≥ 0` by computer
  for `w ≤ 6`. Here `A' - pS/((N-w)(S-3))`, with denominators cleared, is a polynomial in `w`
  and `d = N - 2w - 1`. After the substitution `w = a + b + 2`, `d = b + 1` (`d < w`), or
  `w = (c + t + 1)/2`, `d = w + c` (`d ≥ w`), with `a, b, c, t ≥ 0` natural numbers, it has only
  nonnegative coefficients (`Seed.Pol`, `Seed.key_diff`, `Seed.keyIneq`). This proves `u ≥ 0`
  for every `w ≥ 2`; the finite check for `w ≤ 6` is also reproduced, but it is not needed.
- `theorem30` states the existence of a configuration whose `Γ` is superadditive; the statement
  of Theorem 30 in the paper, the value, is `lowerIII_big` together with `prop12`, and is part of
  `theorem11`. `lowerIII_big` takes `(A, B, K) ∈ 𝓡` and case (III) with `C ≥ B + 6` in the
  form used by `D11`.
- `theorem11` combines `theorem11_partial` and `lowerIII_big`.
- Proposition 8 is proved with Lemma 6(a) (`δ(t) ≤ 3t/4`, `δ(3) = 9/4`) for A and Lemma 4 for B,
  in deficit form: `y(c) ≥ min(3c/4, 9/4)` for `0 ≤ c ≤ 4`, and `∑ cₖ ≥ 3`. This is the same
  count as in the paper, written for the deficits `cₖ = 4 - aₖ` instead of the parts `aₖ`.
- Corollary 9 is stated as the existence of `w` with `IsValue (B + ℓ + 1) B 2 w` and
  `IsValue A B K (1 - (4/K²)(1 - w))`; by `IsValue.unique` these are the values.
- In Section 16 the hypothesis `B = ⌊A/K⌋` is written `A = Km + r` with `B = m`; `r < K` is not
  needed, since `r ≤ K - 2` is assumed. The statement is about any `v` with
  `IsValue A m K v`, which is the value by Theorem 7 or Proposition 8 and `IsValue.unique`.

- Lemma 23 is proved by writing `d` as a nonnegative combination of indicators of symmetric
  intervals, each with a superadditive partial sum, instead of the window argument. Proposition
  24 indexes the pairs by the even deficit and uses 0-based cores; the triple weights are in
  units of `A₀`.

- Proposition 22: `C = B + 2w + 2` with `w = r − 1`; "every pure strategy" means every support
  entry of positive weight; the shape is stated by counting positive and positive even deficits;
  in (b) only the shape is assumed (the sum `C` holds for every allocation); the equality
  `δ(s) + δ(B−s) = D` is stated in (b), not in (a).

- Theorem 32: `Thm2Hyp` omits the program's condition `B < A`, which follows from
  `B ≤ K⌊A/K⌋ < A`. The certified strategies are those returned by the program, scaled to whole
  numbers, not necessarily those of the paper.

## What to read

`Blotto/Defs.lean` (the game, `IsValue`), `Check3.lean` (the checker for `K = 3`),
`Certificates.lean` (Proposition 31, Theorem 34 and the example of Section 16), `Range.lean`
(the range (1)), `Lotto.lean` and `Shortfall.lean` (Section 4, Lemmas 1 to 6), `Step.lean`
(Lemma 10) and `Theorem7.lean` (Theorem 7, with the cases in `LowerPlateau.lean`,
`LowerTriangle.lean` and `LowerPrime.lean` and the shared tools in `LowerBasic.lean`),
`UpperB.lean` (Proposition 12), `Deficit.lean` (strategies of A in deficit form),
`ABaseEven.lean`, `ABaseOdd.lean`, `AEdge.lean` (Lemmas 13 to 20), `Assembly.lean`
(Proposition 21 and Theorem 11 outside case (III) with `C ≥ B + 6`), `Structure.lean`
(Proposition 22), `Windowed.lean` (Lemma 23 and Proposition 24), and for case (III) with
`C ≥ B + 6` `EdgeGamma.lean` (Lemmas 25, 26), `EdgeConfig.lean` (configurations,
Proposition 22(b)), `EdgeStep.lean` (Propositions 27, 29(a)), `EdgeSeed.lean` (Lemma 28,
Proposition 29(b)) and `EdgeInduction.lean` (Theorem 30 and the full Theorem 11); `Outside.lean`
(Proposition 8, Corollary 9, Section 16); `Range32.lean` and the files `Range32K*.lean`
(Theorem 32).

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this repository:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

`Verify.lean` prints the statements of 93 declarations and the axioms that 110 declarations
depend on: the 33 that the paper names and 77 further ones (141 lines, as some are printed twice).
Every line of axioms reads `[propext, Classical.choice, Quot.sound]`, the standard axioms of Lean
and Mathlib, or, for `Blotto.theorem32_counts`, `[propext]` alone. No line shows `sorryAx`, and no
proof uses `native_decide`.

The library `Blotto` holds the 63 files that this paper needs, taken from a larger formalisation.

## Programs

The folder `programs/` holds the programs of the paper with their stored output, and, in
`programs/lean_gen/`, the generators of the certificate files `Blotto/Range32K*.lean`. Its
`README.md` says how to run them.
