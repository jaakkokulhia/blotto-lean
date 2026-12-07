import Blotto.EdgeConfig

/-!
# Lemma 23 and Proposition 24 (Sections 14.2 and 14.3)

In case (III) with `B = 2N - 1` and `C = B + 2r`, `w = r - 1`.

* Lemma 23 (`u:lem:unimodal`): if `d(x) = d(B + 1 - x)` on `[1, B]` and `d` does not decrease on
  `[1, N]`, then `δ(t) = ∑_{x ≤ t} d(x)` is superadditive (`lemma23`).  In the situation of
  Section 14.2 (strategies satisfying (22.1) with `a_N = A₀`, that is, configurations), a pair
  weight `β` that rises up to `⌈N/2⌉` and falls from there on makes `Γ` and the shortfall
  superadditive (`lemma23_Gam`, `lemma23_config`).
* Proposition 24 (`u:prop:windowed`): for odd `w ≥ 3`, `N = 3hw`, `h ≥ 2`, the windowed strategy
  satisfies `∑ₗ δ(bₗ) ≤ D` for every partition `b` of `B` (`prop24_shortfall`) and
  `v(A, B, K) = 1 - D/K²` for every `K ≥ 3` (`prop24_value`).

The proof of Lemma 23 writes `d` as `d(1)` plus a nonnegative combination of the indicators of
the symmetric intervals `[k, 2N - k]`, whose partial sums are superadditive.
-/

namespace Blotto

open Finset

/-! ### Lemma 23 -/

/-- `∑_{k=2}^m (d k - d (k-1)) = d m - d 1`. -/
lemma sum_tele (d : ℕ → ℚ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 2 m, (d k - d (k - 1)) = d m - d 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · rw [sum_Icc_succ_top (by omega), ih hm', Nat.add_sub_cancel]; ring

/-- The number of `x ∈ [1, t]` with `k ≤ x ≤ 2N - k`. -/
def layer (N k t : ℕ) : ℕ := min t (2 * N - k) + 1 - k

lemma sum_layer (N k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ∑ x ∈ Icc 1 t, (if k ≤ x ∧ x ≤ 2 * N - k then (1 : ℚ) else 0) = layer N k t := by
  induction t with
  | zero => rw [show layer N k 0 = 0 by unfold layer; omega]; simp
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    unfold layer
    split_ifs with h
    · rw [show min (t + 1) (2 * N - k) + 1 - k = (min t (2 * N - k) + 1 - k) + 1 by omega]
      push_cast; ring
    · rw [show min (t + 1) (2 * N - k) + 1 - k = min t (2 * N - k) + 1 - k by omega]; ring

lemma layer_sup {N k y s : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) (hs : 1 ≤ s) (hys : y + s ≤ 2 * N - 1) :
    (layer N k y : ℚ) + layer N k s ≤ layer N k (y + s) := by
  have : layer N k y + layer N k s ≤ layer N k (y + s) := by unfold layer; omega
  exact_mod_cast this

/-- The layer decomposition of a symmetric `d` that does not decrease on `[1, N]`. -/
lemma decomp {N : ℕ} (d : ℕ → ℚ) (hsym : ∀ x, 1 ≤ x → x ≤ 2 * N - 1 → d (2 * N - x) = d x)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * N - 1) :
    d x = d 1 + ∑ k ∈ Icc 2 N,
      (d k - d (k - 1)) * (if k ≤ x ∧ x ≤ 2 * N - k then (1 : ℚ) else 0) := by
  set c := min x (2 * N - x) with hc
  have hdc : d x = d c := by
    rcases le_total x (2 * N - x) with h | h
    · rw [hc, min_eq_left h]
    · rw [hc, min_eq_right h, hsym x hx1 hx2]
  have e : ∑ k ∈ Icc 2 N, (d k - d (k - 1)) * (if k ≤ x ∧ x ≤ 2 * N - k then (1 : ℚ) else 0) =
      ∑ k ∈ Icc 2 N, (if k ∈ Icc 2 c then (d k - d (k - 1)) else 0) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk ⊢
    by_cases h : k ≤ x ∧ x ≤ 2 * N - k
    · rw [ite_T h, ite_T (by omega)]; ring
    · rw [ite_F h, ite_F (by omega)]; ring
  rw [e, sum_ite_mem, show Icc 2 N ∩ Icc 2 c = Icc 2 c by
    ext k; simp only [mem_inter, mem_Icc]; omega, sum_tele d (by omega), hdc]
  ring

/-- Lemma 23, first claim: if `d(x) = d(B + 1 - x)` for `1 ≤ x ≤ B = 2N - 1` and
`d(1) ≤ d(2) ≤ ⋯ ≤ d(N)`, then `δ(t) = ∑_{x ≤ t} d(x)` is superadditive on `[1, B]`. -/
theorem lemma23 {N : ℕ} (d : ℕ → ℚ) (hsym : ∀ x, 1 ≤ x → x ≤ 2 * N - 1 → d (2 * N - x) = d x)
    (hmono : ∀ x, 1 ≤ x → x + 1 ≤ N → d x ≤ d (x + 1)) :
    SupA (2 * N - 1) fun t => ∑ x ∈ Icc 1 t, d x := by
  have hF : ∀ t, t ≤ 2 * N - 1 → ∑ x ∈ Icc 1 t, d x =
      t * d 1 + ∑ k ∈ Icc 2 N, (d k - d (k - 1)) * (layer N k t : ℚ) := by
    intro t ht
    rw [sum_congr rfl fun x hx => decomp d hsym (mem_Icc.1 hx).1 (by
      have := (mem_Icc.1 hx).2; omega), sum_add_distrib, sum_comm]
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum]
    congr 1
    exact sum_congr rfl fun k hk => by rw [sum_layer N k (by simp at hk; omega)]
  intro y s hy hs hys
  simp only
  rw [hF y (by omega), hF s (by omega), hF (y + s) hys]
  have : ∑ k ∈ Icc 2 N, (d k - d (k - 1)) * (layer N k y : ℚ) +
      ∑ k ∈ Icc 2 N, (d k - d (k - 1)) * (layer N k s : ℚ) ≤
      ∑ k ∈ Icc 2 N, (d k - d (k - 1)) * (layer N k (y + s) : ℚ) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    simp only [mem_Icc] at hk
    have h1 : 0 ≤ d k - d (k - 1) := by
      have := hmono (k - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this; linarith
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (layer_sup (by omega) hy hs hys) h1
  push_cast; linarith

/-- The increments `G(x) = β(⌈x/2⌉) + β(N - ⌊x/2⌋)` of `Γ`. -/
lemma Gam_eq_sum (N : ℕ) (β : ℕ → ℚ) (t : ℕ) :
    Gam N β t = ∑ x ∈ Icc 1 t, (β ((x + 1) / 2) + β (N - x / 2)) := rfl

/-- Lemma 23, second claim, for `Γ`: if `β₀ ≤ β₁ ≤ ⋯ ≤ β_{⌈N/2⌉}` and
`β_{⌈N/2⌉} ≥ ⋯ ≥ β_N`, then `Γ` is superadditive on `[1, 2N - 1]`. -/
theorem lemma23_Gam {N : ℕ} (β : ℕ → ℚ) (hup : ∀ j, j < (N + 1) / 2 → β j ≤ β (j + 1))
    (hdown : ∀ j, (N + 1) / 2 ≤ j → j < N → β (j + 1) ≤ β j) :
    SupA (2 * N - 1) (Gam N β) := by
  refine (lemma23 (fun x => β ((x + 1) / 2) + β (N - x / 2)) (fun x h1 h2 => ?_)
    (fun x h1 h2 => ?_)).congr fun t => (Gam_eq_sum N β t).symm
  · rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [show (2 * N - 2 * m + 1) / 2 = N - m by omega, show (2 * N - 2 * m) / 2 = N - m by omega,
        show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
        show N - (N - m) = m by omega]; ring
    · rw [show (2 * N - (2 * m + 1) + 1) / 2 = N - m by omega,
        show (2 * N - (2 * m + 1)) / 2 = N - m - 1 by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        show N - (N - m - 1) = m + 1 by omega]; ring
  · rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show 2 * m / 2 = m by omega]
      have := hup m (by omega); linarith
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1) / 2 = m by omega]
      have := hdown (N - m - 1) (by omega) (by omega)
      rw [show N - m - 1 + 1 = N - m by omega] at this
      rw [show N - (m + 1) = N - m - 1 by omega]; linarith

/-- Lemma 23, second claim: for a strategy satisfying (22.1) with `a_N = A₀` (a configuration),
pair weights that rise up to `⌈N/2⌉` and fall from there on make the shortfall superadditive. -/
theorem lemma23_config {w N : ℕ} (c : Config w N) (hw : 1 ≤ w) (hN : 2 ≤ N)
    (hup : ∀ j, j < (N + 1) / 2 → c.β j ≤ c.β (j + 1))
    (hdown : ∀ j, (N + 1) / 2 ≤ j → j < N → c.β (j + 1) ≤ c.β j) :
    SupA (2 * N - 1) (Phi (2 * N - 1) (c.strat hw hN).M) := by
  have hG := lemma23_Gam c.β hup hdown
  intro y s h1 h2 h3
  rw [c.strat_Phi hw hN (by omega), c.strat_Phi hw hN (by omega), c.strat_Phi hw hN h3]
  have := mul_le_mul_of_nonneg_left (hG y s h1 h2 h3) (Config.A0_nonneg (w := w) hN)
  push_cast; nlinarith

/-! ### Proposition 24: the windowed strategy

Throughout `w = r - 1` is odd, `m = (w - 1)/2 = w / 2`, `h ≥ 2` and `N = 3hw`; we write
`P = hw`.  In the units of `A₀` (a configuration), the triples of odd deficits have the indices
`aw + x`, `(2h - 1 - a)w + y(x)`, `hw + (w+1)/2 + z(x)` (`0 ≤ a < h`, `1 ≤ x ≤ w`), each with
weight one, where `y` and `z` are the cores of Section 12.2: with 0-based `x`, `y(x) - 1 = fBo m x`
and `z(x) - 1 = fCo m x`.  The pair with the even deficit `2j` has the weight
`βⱼ = min(h, ⌈(j - w)/w⌉) = min(h, ⌊(j - 1)/w⌋)` for `r ≤ j ≤ 2hw - (w+1)/2` and `0` otherwise. -/

/-- The pair weights `βⱼ` of the windowed strategy, in units of `A₀`. -/
def winB (w h j : ℕ) : ℕ :=
  if w + 1 ≤ j ∧ j ≤ 2 * (h * w) - w / 2 - 1 then min h ((j - 1) / w) else 0

/-- The triples of the windowed strategy (indices of odd deficits, weight one each). -/
def winT (w h : ℕ) : List (ℚ × ℕ × ℕ × ℕ) :=
  (List.range h).flatMap fun a => (List.range w).map fun x =>
    ((1 : ℚ), a * w + 1 + x, (2 * h - 1 - a) * w + 1 + fBo (w / 2) x,
      h * w + w / 2 + 2 + fCo (w / 2) x)

/-- The pair weights are those of the paper: the pair of the odd deficit `2k - 1` (even deficit
`2j`, `j = N + r - k`) has weight `A₀ min(h, ⌈(N + 1 - k)/w⌉)` for `hw + (3w+3)/2 ≤ k ≤ N` and
`0` for the other `k ≤ N`. -/
lemma winB_pi {w h k : ℕ} (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) (hk : k ≤ 3 * (h * w)) :
    winB w h (3 * (h * w) + w + 1 - k) =
      if h * w + (3 * w + 3) / 2 ≤ k then min h ((3 * (h * w) + 1 - k + w - 1) / w) else 0 := by
  have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  unfold winB
  generalize h * w = P at *
  rw [show 3 * P + 1 - k + w - 1 = 3 * P + w + 1 - k - 1 by omega]
  split_ifs <;> omega

lemma fBo_lt {w x : ℕ} (hwo : w % 2 = 1) (hx : x < w) : fBo (w / 2) x < w := by
  unfold fBo; split_ifs <;> omega

lemma fCo_lt {w x : ℕ} (hwo : w % 2 = 1) (hx : x < w) : fCo (w / 2) x < w := by
  unfold fCo; split_ifs <;> omega

lemma core_sum {w x : ℕ} (hwo : w % 2 = 1) (hx : x < w) :
    x + fBo (w / 2) x + fCo (w / 2) x = 3 * (w / 2) := by
  unfold fBo fCo; split_ifs <;> omega

/-- `y` is a bijection of `[0, w)`. -/
lemma fBo_bij {w i : ℕ} (hwo : w % 2 = 1) (hi : i < w) :
    ∃ x < w, ∀ x' < w, fBo (w / 2) x' = i ↔ x' = x := by
  rcases le_or_gt (w / 2) i with h | h
  · exact ⟨i - w / 2, by omega, fun x' hx' => by unfold fBo; split_ifs <;> omega⟩
  · exact ⟨i + w / 2 + 1, by omega, fun x' hx' => by unfold fBo; split_ifs <;> omega⟩

/-- `z` is a bijection of `[0, w)`. -/
lemma fCo_bij {w i : ℕ} (hwo : w % 2 = 1) (hi : i < w) :
    ∃ x < w, ∀ x' < w, fCo (w / 2) x' = i ↔ x' = x := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · exact ⟨w / 2 - j, by omega, fun x' hx' => by unfold fCo; split_ifs <;> omega⟩
  · exact ⟨2 * (w / 2) - j, by omega, fun x' hx' => by unfold fCo; split_ifs <;> omega⟩

/-- A bijection of `[0, w)` shifted by `b` hits every `k ∈ [b, b + w)` once. -/
lemma cnt_bij {w b k : ℕ} (f : ℕ → ℕ) (hf : ∀ x < w, f x < w)
    (hb : ∀ i < w, ∃ x < w, ∀ x' < w, f x' = i ↔ x' = x) :
    ∑ x ∈ range w, (if b + f x = k then (1 : ℚ) else 0) = if b ≤ k ∧ k < b + w then 1 else 0 := by
  by_cases hk : b ≤ k ∧ k < b + w
  · rw [ite_T hk]
    obtain ⟨x, hx, hx'⟩ := hb (k - b) (by omega)
    exact cnt1 w x _ hx fun x' h' => by rw [← hx' x' h']; omega
  · rw [ite_F hk]
    exact cnt0 w _ fun x hx => by have := hf x hx; omega

/-- `h` consecutive blocks of length `w`. -/
lemma cnt_blocks (w c k : ℕ) (n : ℕ) :
    ∑ a ∈ range n, (if (c + a) * w + 1 ≤ k ∧ k < (c + a) * w + 1 + w then (1 : ℚ) else 0) =
      if c * w + 1 ≤ k ∧ k < (c + n) * w + 1 then 1 else 0 := by
  induction n with
  | zero => rw [sum_range_zero, add_zero, ite_F (by omega)]
  | succ n ih =>
    rw [sum_range_succ, ih, show (c + (n + 1)) * w = (c + n) * w + w by ring]
    have : c * w ≤ (c + n) * w := Nat.mul_le_mul_right w (by omega)
    generalize (c + n) * w = Q at *
    generalize c * w = R at *
    split_ifs <;> first | omega | norm_num

lemma tm_flatMap {α : Type*} (L : List α) (F : α → List (ℚ × ℕ × ℕ × ℕ)) (k : ℕ) :
    tm (L.flatMap F) k = (L.map fun a => tm (F a) k).sum := by
  induction L with
  | nil => simp [tm]
  | cons a L ih => rw [List.flatMap_cons, tm_append, ih]; simp

/-- The marginal of the triples: `[k ≤ 2hw] + h [k ∈ W]` with `W = [hw + m + 2, hw + m + 1 + w]`. -/
lemma tm_winT {w h k : ℕ} (hwo : w % 2 = 1) :
    tm (winT w h) k = (if 1 ≤ k ∧ k < h * w + 1 then 1 else 0) +
      (if h * w + 1 ≤ k ∧ k < (h + h) * w + 1 then 1 else 0) +
      h * (if h * w + w / 2 + 2 ≤ k ∧ k < h * w + w / 2 + 2 + w then (1 : ℚ) else 0) := by
  unfold winT
  rw [tm_flatMap, list_range_sum]
  have e : ∀ a, tm ((List.range w).map fun x =>
      ((1 : ℚ), a * w + 1 + x, (2 * h - 1 - a) * w + 1 + fBo (w / 2) x,
        h * w + w / 2 + 2 + fCo (w / 2) x)) k =
      (if (0 + a) * w + 1 ≤ k ∧ k < (0 + a) * w + 1 + w then (1 : ℚ) else 0) +
      (if (2 * h - 1 - a) * w + 1 ≤ k ∧ k < (2 * h - 1 - a) * w + 1 + w then (1 : ℚ) else 0) +
      (if h * w + w / 2 + 2 ≤ k ∧ k < h * w + w / 2 + 2 + w then (1 : ℚ) else 0) := by
    intro a
    unfold tm
    rw [List.map_map, list_range_sum]
    simp only [Function.comp_def, cnt3, one_mul, sum_add_distrib]
    rw [cnt_bij (b := a * w + 1) (fun x => x) (fun x hx => hx)
        (fun i hi => ⟨i, hi, fun x' _ => Iff.rfl⟩),
      cnt_bij (fBo (w / 2)) (fun x hx => fBo_lt hwo hx) (fun i hi => fBo_bij hwo hi),
      cnt_bij (fCo (w / 2)) (fun x hx => fCo_lt hwo hx) (fun i hi => fCo_bij hwo hi), zero_add]
  simp only [e, sum_add_distrib]
  rw [cnt_blocks, sum_const, card_range, nsmul_eq_mul, zero_add, zero_mul, zero_add]
  congr 2
  rw [← cnt_blocks w h k h]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_range] at ha
  rw [show 2 * h - 1 - (h - 1 - a) = h + a by omega]

/-- The marginal condition (22.1) with `a_N = A₀`, in the units of `A₀`. -/
lemma winB_tau {w h k : ℕ} (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 3 * (h * w)) :
    (if 1 ≤ k ∧ k < h * w + 1 then 1 else 0) + (if h * w + 1 ≤ k ∧ k < (h + h) * w + 1 then 1 else 0) +
      h * (if h * w + w / 2 + 2 ≤ k ∧ k < h * w + w / 2 + 2 + w then 1 else 0) +
      winB w h (3 * (h * w) + w + 1 - k) = 1 + winB w h (3 * (h * w) + 1 - k) := by
  have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have hw0 : 0 < w := by omega
  have e2 : (3 * (h * w) + w + 1 - k - 1) / w = (3 * (h * w) + 1 - k - 1) / w + 1 := by
    rw [show 3 * (h * w) + w + 1 - k - 1 = (3 * (h * w) + 1 - k - 1) + w by omega,
      Nat.add_div_right _ hw0]
  have hq1 : h ≤ (3 * (h * w) + 1 - k - 1) / w ↔ h * w ≤ 3 * (h * w) + 1 - k - 1 :=
    Nat.le_div_iff_mul_le hw0
  have hq0 : (3 * (h * w) + 1 - k - 1) / w = 0 ↔ 3 * (h * w) + 1 - k - 1 < w := by
    rw [Nat.div_eq_zero_iff]; omega
  unfold winB
  rw [e2, show (h + h) * w = 2 * (h * w) by ring]
  generalize (3 * (h * w) + 1 - k - 1) / w = q at *
  generalize h * w = P at *
  split_ifs <;> omega

/-- The windowed strategy as a configuration for `N = 3hw`. -/
def winConfig (w h : ℕ) (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) : Config w (3 * (h * w)) where
  β j := (winB w h j : ℚ)
  T := winT w h
  β_nonneg _ := by positivity
  β_lo j hj := by unfold winB; rw [ite_F (by omega)]; simp
  β_hi j hj := by
    have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
    unfold winB; rw [ite_F (by omega)]; simp
  T_nonneg t ht := by
    simp only [winT, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨a, _, x, _, rfl⟩ := ht
    norm_num
  T_range t ht := by
    simp only [winT, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨a, ha, x, hx, rfl⟩ := ht
    have h1 : a * w + w ≤ h * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w ha
    have h2 : (2 * h - 1 - a) * w + w ≤ 2 * (h * w) := by
      rw [← Nat.succ_mul, ← mul_assoc]; exact Nat.mul_le_mul_right w (by omega)
    have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
    have := fBo_lt hwo hx
    have := fCo_lt hwo hx
    unfold TrRange
    simp only
    omega
  T_sum t ht := by
    simp only [winT, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨a, ha, x, hx, rfl⟩ := ht
    have e : a * w + (2 * h - 1 - a) * w + w = 2 * (h * w) := by
      rw [← add_mul, ← Nat.succ_mul, show (a + (2 * h - 1 - a)).succ = 2 * h by omega, mul_assoc]
    have := core_sum hwo hx
    simp only
    omega
  marg k hk1 hk2 := by
    rw [tm_winT hwo]
    unfold tau
    have := winB_tau hw hwo hh hk1 hk2
    show _ = 1 + (winB w h (3 * (h * w) + 1 - k) : ℚ) - (winB w h (3 * (h * w) + w + 1 - k) : ℚ)
    split_ifs at this ⊢ <;>
      (have h' := congrArg (Nat.cast (R := ℚ)) this; push_cast at h'; linarith)

/-- The pair weights of the windowed strategy rise up to `⌈N/2⌉`. -/
lemma winB_up {w h j : ℕ} (hw : 3 ≤ w) (hh : 2 ≤ h) (hj : j < (3 * (h * w) + 1) / 2) :
    winB w h j ≤ winB w h (j + 1) := by
  have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have hd : (j - 1) / w ≤ (j + 1 - 1) / w := Nat.div_le_div_right (by omega)
  unfold winB
  generalize (j - 1) / w = q at *
  generalize (j + 1 - 1) / w = q' at *
  generalize h * w = P at *
  split_ifs <;> omega

/-- The pair weights of the windowed strategy fall from `⌈N/2⌉` on. -/
lemma winB_down {w h j : ℕ} (hw : 3 ≤ w) (hh : 2 ≤ h) (hj : (3 * (h * w) + 1) / 2 ≤ j) :
    winB w h (j + 1) ≤ winB w h j := by
  have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have hw0 : 0 < w := by omega
  have h1 : h ≤ (j - 1) / w ↔ h * w ≤ j - 1 := Nat.le_div_iff_mul_le hw0
  have h2 : h ≤ (j + 1 - 1) / w ↔ h * w ≤ j + 1 - 1 := Nat.le_div_iff_mul_le hw0
  unfold winB
  generalize (j - 1) / w = q at *
  generalize (j + 1 - 1) / w = q' at *
  generalize h * w = P at *
  split_ifs <;> omega

/-- The shortfall at `B` of a configuration: `δ(B) = D = 4((B-2)C+3)/((B-1)(B+1))`. -/
lemma Config.Phi_top_D {w N : ℕ} (c : Config w N) (hw : 1 ≤ w) (hN : 2 * w + 2 ≤ N) :
    Phi (2 * N - 1) (c.strat hw (by omega)).M (2 * N - 1) =
      4 * ((((2 * N - 1 : ℕ) : ℚ) - 2) * ((2 * N - 1 + 2 * w + 2 : ℕ) : ℚ) + 3) /
        ((((2 * N - 1 : ℕ) : ℚ) - 1) * ((2 * N - 1 : ℕ) + 1)) := by
  rw [c.strat_Phi_top hw hN]
  have hs := c.sum_beta
  have hwq : (1 : ℚ) ≤ w := by exact_mod_cast hw
  have hNq : (2 * (w : ℚ) + 2) ≤ N := by exact_mod_cast hN
  have hw0 : (w : ℚ) ≠ 0 := by linarith
  have : ∑ j ∈ Icc 1 N, c.β j = N * (N - 1 - 2 * w) / (6 * w) := by field_simp; linarith
  rw [this]
  have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hCq : ((2 * N - 1 + 2 * w + 2 : ℕ) : ℚ) = 2 * N - 1 + 2 * w + 2 := by
    rw [Nat.cast_add, Nat.cast_add, hBq]; push_cast; ring
  rw [hCq, hBq]
  unfold Config.A0
  have : (N : ℚ) - 1 ≠ 0 := by linarith
  have : (N : ℚ) ≠ 0 := by linarith
  rw [show 2 * (N : ℚ) - 1 - 1 = 2 * (N - 1) by ring, show 2 * (N : ℚ) - 1 + 1 = 2 * N by ring]
  field_simp; ring

/-- The windowed strategy of Proposition 24 (in deficit form). -/
noncomputable def winStrat (w h : ℕ) (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) : DStrat :=
  (winConfig w h hw hwo hh).strat (by omega) (by nlinarith)

/-- The shortfall of the windowed strategy is superadditive on `[1, B]` (Lemma 23). -/
theorem winStrat_sup {w h : ℕ} (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) :
    SupA (2 * (3 * (h * w)) - 1) (Phi (2 * (3 * (h * w)) - 1) (winStrat w h hw hwo hh).M) :=
  lemma23_config _ _ _ (fun j hj => by
      show (winB w h j : ℚ) ≤ winB w h (j + 1); exact_mod_cast winB_up hw hh hj)
    (fun j hj _ => by
      show (winB w h (j + 1) : ℚ) ≤ winB w h j; exact_mod_cast winB_down hw hh hj)

/-- Proposition 24, first claim: for odd `w = r - 1 ≥ 3`, `N = 3hw` with `h ≥ 2`, `B = 2N - 1`
and `C = B + 2r`, the windowed strategy has `∑ₗ δ(bₗ) ≤ D = 4((B-2)C+3)/((B-1)(B+1))` for every
partition `b` of `B` into any number `K` of parts. -/
theorem prop24_shortfall {w h K : ℕ} (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h)
    (b : Fin K → ℕ) (hb : IsAlloc (2 * (3 * (h * w)) - 1) b) :
    ∑ l, Phi (2 * (3 * (h * w)) - 1) (winStrat w h hw hwo hh).M (b l) ≤
      4 * ((((2 * (3 * (h * w)) - 1 : ℕ) : ℚ) - 2) *
          ((2 * (3 * (h * w)) - 1 + 2 * w + 2 : ℕ) : ℚ) + 3) /
        ((((2 * (3 * (h * w)) - 1 : ℕ) : ℚ) - 1) * ((2 * (3 * (h * w)) - 1 : ℕ) + 1)) := by
  have hN : 2 * w + 2 ≤ 3 * (h * w) := by nlinarith
  refine (cert_b_Phi _ (winStrat_sup hw hwo hh) b hb).trans (le_of_eq ?_)
  exact (winConfig w h hw hwo hh).Phi_top_D (by omega) hN

/-- Proposition 24, second claim: for odd `w ≥ 3`, `h ≥ 2`, `B + 1 = 6hw` (`N = 3hw`),
`C = B + 2w + 2` and every `K ≥ 3`, `v(K(B+1) - C, B, K) = 1 - D/K²` with
`D = 4((B-2)C+3)/((B-1)(B+1))`. -/
theorem prop24_value {w h K B C : ℕ} (hw : 3 ≤ w) (hwo : w % 2 = 1) (hh : 2 ≤ h) (hK : 3 ≤ K)
    (hB : B + 1 = 2 * (3 * (h * w))) (hC : C = B + 2 * w + 2) :
    IsValue (K * (B + 1) - C) B K
      (1 - (4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1))) / K ^ 2) := by
  have hP : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have hN : 2 * w + 2 ≤ 3 * (h * w) := by omega
  -- the lower bound: Lemma 23 with Proposition 22(b) and Lemma 6(b)
  have hlow := (winConfig w h hw hwo hh).lower (by omega) hN hB hC hK
    (lemma23_Gam _ (fun j hj => by
      show (winB w h j : ℚ) ≤ winB w h (j + 1); exact_mod_cast winB_up hw hh hj)
    (fun j hj _ => by
      show (winB w h (j + 1) : ℚ) ≤ winB w h j; exact_mod_cast winB_down hw hh hj))
  -- the upper bound: Proposition 12 (`η_low`) with Lemma 4
  have hCK : C ≤ K * (B + 1) := by nlinarith
  have hCC : CC (K * (B + 1) - C) B K = C := by
    unfold CC; rw [Nat.cast_sub hCK]; push_cast; ring
  have hR : InR (K * (B + 1) - C) B K := by
    refine ⟨hK, by rw [hCC]; omega, ?_⟩
    unfold Cond2; rw [hCC, ite_F (by omega)]
    have : (3 : ℤ) ≤ K := by exact_mod_cast hK
    have : 2 * (C : ℤ) < 3 * ((B : ℤ) + 1) := by omega
    nlinarith
  have hD : D11 (K * (B + 1) - C) B K = 4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1)) := by
    unfold D11
    rw [hCC, ite_F (by omega), ite_T (by omega)]; push_cast; rfl
  have hup := prop12 hR
  rw [hD] at hup
  exact isValue_of hlow hup

end Blotto
