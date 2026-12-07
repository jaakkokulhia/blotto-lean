import Blotto.EdgeConfig

/-!
# Item B5c, part 3: the core (Proposition 29(a)) and the step `N ↦ N + 3w` (Proposition 27)
-/

namespace Blotto

open Finset

/-! ### Small counting lemmas -/

lemma ind_lt {a b k : ℕ} (h : k < a ∨ b < k) : ind a b k = 0 := by unfold ind; omega

lemma ind_refl {M a b k : ℕ} (_ha : 1 ≤ a) (hb : b ≤ M) (hk1 : 1 ≤ k) (hk2 : k ≤ M) :
    ind a b (M + 1 - k) = ind (M + 1 - b) (M + 1 - a) k := by unfold ind; omega

lemma ind_shift {A E w k : ℕ} (hA : 1 ≤ A) (hw : 1 ≤ w) (h : A ≤ E + 1) :
    ind A E k + ind (E + 1) (E + w) k = ind (A + w) (E + w) k + ind A (A + w - 1) k := by
  unfold ind; omega

lemma ind_shift' {A E w k E1 Ew Aw Aw1 : ℕ} (h1 : E1 = E + 1) (h2 : Ew = E + w) (h3 : Aw = A + w)
    (h4 : Aw1 = A + w - 1) (hA : 1 ≤ A) (hw : 1 ≤ w) (h : A ≤ E + 1) :
    (ind A E k : ℚ) + ind E1 Ew k = ind Aw Ew k + ind A Aw1 k := by
  subst h1 h2 h3 h4; exact_mod_cast ind_shift hA hw h

lemma ind_split {a m b k : ℕ} (ha : 1 ≤ a) (h1 : a ≤ m) (h2 : m ≤ b + 1) :
    ind a (m - 1) k + ind m b k = ind a b k := by unfold ind; omega

lemma sum_ind_shift (w a k : ℕ) :
    ∑ i ∈ range w, (if i + 1 + a = k then (1 : ℚ) else 0) = ind (a + 1) (a + w) k := by
  induction w with
  | zero => rw [sum_range_zero, ind_lt (by omega)]; simp
  | succ w ih =>
    rw [sum_range_succ, ih, ind_eq, ind_eq]
    split_ifs <;> first | omega | norm_num

lemma sum_ind_two (w T k : ℕ) (hT : 2 * w + 2 ≤ T) :
    ∑ i ∈ range w, ((if T - 2 * (i + 1) = k then (1 : ℚ) else 0) +
      (if T - 2 * (i + 1) - 1 = k then (1 : ℚ) else 0)) = ind (T - 2 * w - 1) (T - 2) k := by
  induction w with
  | zero => rw [sum_range_zero, ind_lt (by omega)]; simp
  | succ w ih =>
    rw [sum_range_succ, ih (by omega), ind_eq, ind_eq]
    split_ifs <;> first | omega | norm_num

/-! ### Shifting -/

/-- `β(j - 2w)`, zero below `2w`. -/
def shiftB (w : ℕ) (β : ℕ → ℚ) (j : ℕ) : ℚ := if 2 * w ≤ j then β (j - 2 * w) else 0

/-- Raise the indices of a triple by `w`. -/
def shT (w : ℕ) (t : ℚ × ℕ × ℕ × ℕ) : ℚ × ℕ × ℕ × ℕ := (t.1, t.2.1 + w, t.2.2.1 + w, t.2.2.2 + w)

lemma cnt3_out {N k : ℕ} {t : ℚ × ℕ × ℕ × ℕ} (h : TrRange N t) (hk : k = 0 ∨ N < k) :
    cnt3 k t.2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold cnt3; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega)]; ring

lemma tm_out {N k : ℕ} {T : List (ℚ × ℕ × ℕ × ℕ)} (h : ∀ t ∈ T, TrRange N t) (hk : k = 0 ∨ N < k) :
    tm T k = 0 := by
  unfold tm
  rw [list_sum_congr (g := fun _ => 0) fun t ht => by rw [cnt3_out (h t ht) hk, mul_zero]]
  simp

lemma tm_shT {N w k : ℕ} {T : List (ℚ × ℕ × ℕ × ℕ)} (h : ∀ t ∈ T, TrRange N t) :
    tm (T.map (shT w)) k = if w + 1 ≤ k then tm T (k - w) else 0 := by
  unfold tm
  rw [List.map_map]
  split_ifs with hk
  · refine list_sum_congr fun t ht => ?_
    simp only [Function.comp, shT, cnt3]
    have q1 : (t.2.1 + w = k) ↔ (t.2.1 = k - w) := by omega
    have q2 : (t.2.2.1 + w = k) ↔ (t.2.2.1 = k - w) := by omega
    have q3 : (t.2.2.2 + w = k) ↔ (t.2.2.2 = k - w) := by omega
    simp only [q1, q2, q3]
  · rw [list_sum_congr (g := fun _ => 0) fun t ht => by
      obtain ⟨h1, -, h3, -, h5, -⟩ := h t ht
      have q1 : ¬ (t.2.1 + w = k) := by omega
      have q2 : ¬ (t.2.2.1 + w = k) := by omega
      have q3 : ¬ (t.2.2.2 + w = k) := by omega
      simp only [Function.comp, shT, cnt3, q1, q2, q3, ite_false]; ring]
    simp

/-! ### The core: Proposition 29(a) -/

/-- The triples `(x, y(x), z(x))` of the core on `[1, 2w + 1]`, each with weight `1/3`. -/
noncomputable def coreT (w : ℕ) : List (ℚ × ℕ × ℕ × ℕ) :=
  (range (2 * w + 1)).toList.map fun x => ((1 : ℚ) / 3, x + 1, fBo w x + 1, fCo w x + 1)

/-- Proposition 29(a): for `N = 2w + 1`, `β = 0` and the core form a configuration. -/
noncomputable def coreConfig (w : ℕ) : Config w (2 * w + 1) where
  β := fun _ => 0
  T := coreT w
  β_nonneg := fun _ => le_rfl
  β_lo := fun _ _ => rfl
  β_hi := fun _ _ => rfl
  T_nonneg := by
    intro t ht; simp only [coreT, List.mem_map, mem_toList] at ht
    obtain ⟨x, _, rfl⟩ := ht; norm_num
  T_range := by
    intro t ht; simp only [coreT, List.mem_map, mem_toList, mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    unfold TrRange fBo fCo; dsimp only; split_ifs <;> omega
  T_sum := by
    intro t ht; simp only [coreT, List.mem_map, mem_toList, mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    unfold fBo fCo; dsimp only; split_ifs <;> omega
  marg := by
    intro k hk1 hk2
    unfold tau tm coreT
    rw [List.map_map, sum_map_toList]
    simp only [Function.comp, cnt3, mul_add, sum_add_distrib, ← mul_sum]
    have c1 : ∑ x ∈ range (2 * w + 1), (if x + 1 = k then (1 : ℚ) else 0) = 1 :=
      cnt1 _ (k - 1) _ (by omega) fun x _ => by omega
    have c2 : ∑ x ∈ range (2 * w + 1), (if fBo w x + 1 = k then (1 : ℚ) else 0) = 1 := by
      by_cases h : w + 1 ≤ k
      · exact cnt1 _ (k - 1 - w) _ (by omega) fun x _ => by unfold fBo; split_ifs <;> omega
      · exact cnt1 _ (k + w) _ (by omega) fun x _ => by unfold fBo; split_ifs <;> omega
    have c3 : ∑ x ∈ range (2 * w + 1), (if fCo w x + 1 = k then (1 : ℚ) else 0) = 1 := by
      by_cases h : k % 2 = 1
      · exact cnt1 _ (w - (k - 1) / 2) _ (by omega) fun x _ => by unfold fCo; split_ifs <;> omega
      · exact cnt1 _ ((4 * w + 2 - k) / 2) _ (by omega) fun x _ => by
          unfold fCo; split_ifs <;> omega
    rw [c1, c2, c3]; norm_num

/-! ### The step: Proposition 27 -/

/-- `c = ⌈(2N' - 2w - 1)/4⌉ = ⌊(N + 2w + 1)/2⌋` for `N' = N + 3w`. -/
def cS (w N : ℕ) : ℕ := (N + 2 * w + 1) / 2

/-- The four new intervals, as a function of `j`. -/
def stepI (w N j : ℕ) : ℕ :=
  ind (2 * w + 1) (N + 3 * w - cS w N) j + ind (2 * w + 1) (N + 3 * w - 1 - cS w N) j +
    ind (w + 1) (w + cS w N) j + ind (w + 1) (cS w N) j

/-- The new pair weights `β'`. -/
def stepBeta (w N : ℕ) (β : ℕ → ℚ) (j : ℕ) : ℚ := shiftB w β j + (stepI w N j : ℚ) / 2

/-- The new triples `(x, x + c + e, S' - 2x - c - e)`, `1 ≤ x ≤ w`, with weight `1/2`. -/
noncomputable def newT (w N e : ℕ) : List (ℚ × ℕ × ℕ × ℕ) :=
  (range w).toList.map fun i =>
    ((1 : ℚ) / 2, i + 1, i + 1 + (cS w N + e), (N + 4 * w + 2 - cS w N - e) - 2 * (i + 1))

/-- The triples of the step. -/
noncomputable def stepT (w N : ℕ) (T : List (ℚ × ℕ × ℕ × ℕ)) : List (ℚ × ℕ × ℕ × ℕ) :=
  T.map (shT w) ++ newT w N 0 ++ newT w N 1

lemma tm_newT (w N e k : ℕ) :
    tm (newT w N e) k = (1 / 2) * (ind 1 w k + ind (cS w N + e + 1) (cS w N + e + w) k +
      ∑ i ∈ range w, (if (N + 4 * w + 2 - cS w N - e) - 2 * (i + 1) = k then (1 : ℚ) else 0)) := by
  unfold tm newT
  rw [List.map_map, sum_map_toList]
  simp only [Function.comp_def, cnt3]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_ind_shift w (cS w N + e) k]
  have h0 : ∑ i ∈ range w, (if i + 1 = k then (1 : ℚ) else 0) = ind 1 w k := by
    have := sum_ind_shift w 0 k; simpa using this
  rw [h0]

lemma tm_new2 {w N k : ℕ} (hw : 1 ≤ w) (hN : 2 * w + 1 ≤ N) :
    tm (newT w N 0) k + tm (newT w N 1) k = (1 / 2) * (2 * ind 1 w k +
      ind (cS w N + 1) (cS w N + w) k + ind (cS w N + 2) (cS w N + 1 + w) k +
      ind (N + 3 * w - w + 1 - cS w N) (N + 3 * w - w + 1 - cS w N + 2 * w - 1) k) := by
  rw [tm_newT, tm_newT]
  have e : ∑ i ∈ range w, (if (N + 4 * w + 2 - cS w N - 0) - 2 * (i + 1) = k then (1 : ℚ) else 0) +
      ∑ i ∈ range w, (if (N + 4 * w + 2 - cS w N - 1) - 2 * (i + 1) = k then (1 : ℚ) else 0) =
      ind (N + 3 * w - w + 1 - cS w N) (N + 3 * w - w + 1 - cS w N + 2 * w - 1) k := by
    rw [← sum_add_distrib]
    have := sum_ind_two w (N + 4 * w + 2 - cS w N) k (by unfold cS; omega)
    rw [show N + 3 * w - w + 1 - cS w N = N + 4 * w + 2 - cS w N - 2 * w - 1 by unfold cS; omega,
      show N + 4 * w + 2 - cS w N - 2 * w - 1 + 2 * w - 1 = N + 4 * w + 2 - cS w N - 2 by
        unfold cS; omega, ← this]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show N + 4 * w + 2 - cS w N - 1 - 2 * (i + 1) = N + 4 * w + 2 - cS w N - 2 * (i + 1) - 1 by
      omega, Nat.sub_zero]
  rw [show cS w N + 1 + 1 = cS w N + 2 by ring, show cS w N + 1 + w = cS w N + 1 + w by ring,
    Nat.add_zero, Nat.add_zero] at *
  linear_combination (1 / 2 : ℚ) * e

namespace Config

variable {w N : ℕ}

/-- The marginal of the step (proof of Proposition 27). -/
lemma step_marg (c : Config w N) (hw : 1 ≤ w) (hN : 2 * w + 1 ≤ N) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ N + 3 * w) :
    tm (stepT w N c.T) k = tau w (N + 3 * w) (stepBeta w N c.β) k := by
    unfold stepT
    rw [tm_append, tm_append, add_assoc, tm_new2 hw hN, tm_shT c.T_range]
    unfold tau stepBeta shiftB
    set c' := cS w N with hc'
    have hcb : 4 * c' + 1 ≥ 2 * (N + 3 * w) - 2 * w ∧ 4 * c' ≤ 2 * (N + 3 * w) - 2 * w + 2 := by
      rw [hc']; unfold cS; omega
    -- the reflected intervals
    have f5 : (stepI w N (N + 3 * w + 1 - k) : ℚ) = ind (c' + 1) (N + 3 * w - 2 * w) k +
        ind (c' + 2) (N + 3 * w - 2 * w) k + ind (N + 3 * w - w + 1 - c') (N + 3 * w - w) k +
        ind (N + 3 * w - w + 1 - c' + w) (N + 3 * w - w) k := by
      unfold stepI
      rw [← hc', ind_refl (by omega) (by omega) hk1 hk2, ind_refl (by omega) (by omega) hk1 hk2,
        ind_refl (by omega) (by omega) hk1 hk2, ind_refl (by omega) (by omega) hk1 hk2]
      rw [show N + 3 * w + 1 - (N + 3 * w - c') = c' + 1 by omega,
        show N + 3 * w + 1 - (2 * w + 1) = N + 3 * w - 2 * w by omega,
        show N + 3 * w + 1 - (N + 3 * w - 1 - c') = c' + 2 by omega,
        show N + 3 * w + 1 - (w + c') = N + 3 * w - w + 1 - c' by omega,
        show N + 3 * w + 1 - (w + 1) = N + 3 * w - w by omega,
        show N + 3 * w + 1 - c' = N + 3 * w - w + 1 - c' + w by omega]
      push_cast; ring
    have f6 : (stepI w N (N + 3 * w + w + 1 - k) : ℚ) = ind (c' + 1 + w) (N + 3 * w - 2 * w + w) k +
        ind (c' + 2 + w) (N + 3 * w - 2 * w + w) k +
        ind (N + 3 * w - w + 1 - c' + w) (N + 3 * w - w + w) k +
        ind (N + 3 * w - w + 1 - c' + w + w) (N + 3 * w - w + w) k := by
      unfold stepI
      rw [← hc', ind_refl (by omega) (by omega) hk1 (by omega),
        ind_refl (by omega) (by omega) hk1 (by omega),
        ind_refl (by omega) (by omega) hk1 (by omega), ind_refl (by omega) (by omega) hk1 (by omega)]
      rw [show N + 3 * w + w + 1 - (N + 3 * w - c') = c' + 1 + w by omega,
        show N + 3 * w + w + 1 - (2 * w + 1) = N + 3 * w - 2 * w + w by omega,
        show N + 3 * w + w + 1 - (N + 3 * w - 1 - c') = c' + 2 + w by omega,
        show N + 3 * w + w + 1 - (w + c') = N + 3 * w - w + 1 - c' + w by omega,
        show N + 3 * w + w + 1 - (w + 1) = N + 3 * w - w + w by omega,
        show N + 3 * w + w + 1 - c' = N + 3 * w - w + 1 - c' + w + w by omega]
      push_cast; ring
    -- the shift identities
    have q1 := ind_shift' (A := c' + 1) (E := N + 3 * w - 2 * w) (E1 := N + w + 1)
      (Ew := N + 3 * w - w) (Aw := c' + 1 + w) (Aw1 := c' + w) (w := w) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
    have q2 := ind_shift' (A := c' + 2) (E := N + 3 * w - 2 * w) (E1 := N + w + 1)
      (Ew := N + 3 * w - w) (Aw := c' + 2 + w) (Aw1 := c' + 1 + w) (w := w) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
    have q3 := ind_shift' (A := N + 3 * w - w + 1 - c') (E := N + 3 * w - w)
      (E1 := N + 3 * w - w + 1) (Ew := N + 3 * w) (Aw := N + 3 * w - w + 1 - c' + w)
      (Aw1 := N + 3 * w - w + 1 - c' + w - 1) (w := w) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
    have q4 := ind_shift' (A := N + 3 * w - w + 1 - c' + w) (E := N + 3 * w - w)
      (E1 := N + 3 * w - w + 1) (Ew := N + 3 * w) (Aw := N + 3 * w - w + 1 - c' + w + w)
      (Aw1 := N + 3 * w - w + 1 - c' + 2 * w - 1) (w := w) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
    have q5 : (ind (N + 3 * w - w + 1 - c') (N + 3 * w - w + 1 - c' + w - 1) k : ℚ) +
        ind (N + 3 * w - w + 1 - c' + w) (N + 3 * w - w + 1 - c' + 2 * w - 1) k =
        ind (N + 3 * w - w + 1 - c') (N + 3 * w - w + 1 - c' + 2 * w - 1) k := by
      exact_mod_cast ind_split (by omega) (by omega) (by omega)
    rw [show N + 3 * w - 2 * w + w = N + 3 * w - w by omega,
      show N + 3 * w - w + w = N + 3 * w by omega] at f6
    rw [f5, f6]
    -- regions of `k`
    rcases Nat.lt_or_ge w k with hk | hk
    · rcases Nat.lt_or_ge (N + w) k with hk' | hk'
      · -- `k > N + w`
        rw [ite_T (by omega), tm_out c.T_range (by omega)]
        have r1 : (ind 1 w k : ℚ) = 0 := by rw [ind_lt (by omega)]; simp
        have r2 : (ind (N + w + 1) (N + 3 * w - w) k : ℚ) + ind (N + 3 * w - w + 1) (N + 3 * w) k
            = 1 := by
          rw [ind_eq, ind_eq]; split_ifs <;> first | omega | norm_num
        have b1 : (if 2 * w ≤ N + 3 * w + 1 - k then c.β (N + 3 * w + 1 - k - 2 * w) else 0) = 0 := by
          split_ifs
          · exact c.β_lo _ (by omega)
          · rfl
        have b2 : (if 2 * w ≤ N + 3 * w + w + 1 - k then c.β (N + 3 * w + w + 1 - k - 2 * w)
            else 0) = 0 := by
          split_ifs
          · exact c.β_lo _ (by omega)
          · rfl
        rw [b1, b2]
        linarith
      · -- `w < k ≤ N + w`
        rw [ite_T (by omega), c.marg (k - w) (by omega) (by omega), ite_T (by omega),
          ite_T (by omega)]
        unfold tau
        rw [show N + 3 * w + 1 - k - 2 * w = N + 1 - (k - w) by omega,
          show N + 3 * w + w + 1 - k - 2 * w = N + w + 1 - (k - w) by omega]
        have r1 : (ind 1 w k : ℚ) = 0 := by rw [ind_lt (by omega)]; simp
        have r2 : (ind (N + w + 1) (N + 3 * w - w) k : ℚ) = 0 := by rw [ind_lt (by omega)]; simp
        have r3 : (ind (N + 3 * w - w + 1) (N + 3 * w) k : ℚ) = 0 := by
          rw [ind_lt (by omega)]; simp
        linarith
    · -- `k ≤ w`
      rw [ite_F (by omega), ite_T (by omega), ite_T (by omega), c.β_hi _ (by omega),
        c.β_hi _ (by omega)]
      have r1 : (ind 1 w k : ℚ) = 1 := by rw [ind_eq, ite_T (by omega)]
      have r2 : (ind (N + w + 1) (N + 3 * w - w) k : ℚ) = 0 := by rw [ind_lt (by omega)]; simp
      have r3 : (ind (N + 3 * w - w + 1) (N + 3 * w) k : ℚ) = 0 := by rw [ind_lt (by omega)]; simp
      linarith


/-- Proposition 27: from a configuration for `N` to one for `N + 3w`. -/
noncomputable def step (c : Config w N) (hw : 1 ≤ w) (hN : 2 * w + 1 ≤ N) : Config w (N + 3 * w) where
  β := stepBeta w N c.β
  T := stepT w N c.T
  β_nonneg := fun j => by
    unfold stepBeta shiftB
    have := c.β_nonneg (j - 2 * w)
    split_ifs <;> positivity
  β_lo := fun j hj => by
    unfold stepBeta shiftB stepI
    rw [ite_F (by omega), ind_lt (by omega), ind_lt (by omega), ind_lt (by omega),
      ind_lt (by omega)]
    simp
  β_hi := fun j hj => by
    unfold stepBeta shiftB stepI
    rw [ite_T (by omega), c.β_hi _ (by omega), ind_lt (by unfold cS; omega),
      ind_lt (by unfold cS; omega), ind_lt (by unfold cS; omega), ind_lt (by unfold cS; omega)]
    simp
  T_nonneg := by
    intro t ht
    simp only [stepT, newT, List.mem_append, List.mem_map, mem_toList] at ht
    rcases ht with (⟨t', ht', rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · exact c.T_nonneg t' ht'
    · norm_num
    · norm_num
  T_range := by
    intro t ht
    simp only [stepT, newT, List.mem_append, List.mem_map, mem_toList, mem_range] at ht
    rcases ht with (⟨t', ht', rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have := c.T_range t' ht'; unfold TrRange at this ⊢; simp only [shT]; omega
    · unfold TrRange cS; dsimp only; omega
    · unfold TrRange cS; dsimp only; omega
  T_sum := by
    intro t ht
    simp only [stepT, newT, List.mem_append, List.mem_map, mem_toList, mem_range] at ht
    rcases ht with (⟨t', ht', rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have := c.T_sum t' ht'; simp only [shT]; omega
    · unfold cS; dsimp only; omega
    · unfold cS; dsimp only; omega
  marg := fun k hk1 hk2 => step_marg c hw hN k hk1 hk2

lemma step_β (c : Config w N) (hw : 1 ≤ w) (hN : 2 * w + 1 ≤ N) :
    (c.step hw hN).β = stepBeta w N c.β := rfl

end Config

/-! ### Good intervals under the step -/

/-- Raise the intervals of a list by `2w`. -/
def shL (w : ℕ) (L : List (ℚ × ℕ × ℕ)) : List (ℚ × ℕ × ℕ) :=
  L.map fun e => (e.1, e.2.1 + 2 * w, e.2.2 + 2 * w)

lemma shiftB_combL {w : ℕ} {L : List (ℚ × ℕ × ℕ)} (hL : ∀ e ∈ L, 1 ≤ e.2.1) (j : ℕ) :
    shiftB w (combL L) j = combL (shL w L) j := by
  unfold shiftB combL shL
  rw [List.map_map]
  split_ifs with h
  · refine list_sum_congr fun e he => ?_
    simp only [Function.comp]
    congr 2; unfold ind; omega
  · rw [list_sum_congr (g := fun _ => 0) fun e he => by
      have := hL e he
      simp only [Function.comp]; rw [ind_lt (by omega)]; simp]
    simp

/-- A good interval for `N` gives a good interval for `N + 3w` when raised by `2w`. -/
lemma GoodList.shL {w N : ℕ} {L : List (ℚ × ℕ × ℕ)} (hL : GoodList N L) :
    GoodList (N + 3 * w) (shL w L) := by
  intro e he
  simp only [Blotto.shL, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨h0, h1, h2, h3, h4⟩ := hL e' he'
  refine ⟨h0, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
  unfold Good at h4 ⊢; dsimp only; omega

/-- The four new intervals of the step. -/
def newL (w N : ℕ) : List (ℚ × ℕ × ℕ) :=
  [((1 : ℚ) / 2, 2 * w + 1, N + 3 * w - cS w N), ((1 : ℚ) / 2, 2 * w + 1, N + 3 * w - 1 - cS w N),
    ((1 : ℚ) / 2, w + 1, w + cS w N), ((1 : ℚ) / 2, w + 1, cS w N)]

lemma newL_good {w N : ℕ} (hw : 2 ≤ w) (hN : 2 * w + 1 ≤ N) : GoodList (N + 3 * w) (newL w N) := by
  intro e he
  simp only [newL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
  · refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> (try unfold cS) <;> (try unfold Good)
    all_goals omega

lemma stepBeta_combL {w N : ℕ} {β : ℕ → ℚ} {L : List (ℚ × ℕ × ℕ)}
    (h : ∀ j, shiftB w β j = combL L j) (j : ℕ) :
    stepBeta w N β j = combL (L ++ newL w N) j := by
  unfold stepBeta
  rw [h, combL_append]
  congr 1
  simp only [combL, newL, stepI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

end Blotto
