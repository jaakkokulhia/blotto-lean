import Blotto.EdgeGamma

/-!
# Item B5c, part 2: configurations and their strategies (Sections 14.1, 14.2, 14.4)

In case (III) with `B = 2N - 1` and `C = B + 2w + 2`, a *configuration* for `N` is a function
`β ≥ 0` vanishing outside `[w+1, N-1]` and a weighted list of triples of indices in `[1, N]`
with index sum `S = N + w + 2` whose marginal is `τₖ = 1 + β(N+1-k) - β(N+w+1-k)`.
Its strategy plays the pair `(2j, C - 2j)` with probability `A₀ βⱼ` and the triple of odd
deficits `(2a-1, 2b-1, 2c-1)` with `A₀` times its weight, `A₀ = 6w/(N(N-1))`.
We show that the probabilities add up to one, that the marginal of the strategy is
`A₀ βⱼ` at `2j` and `A₀ (1 + β(N+1-k))` at `2k-1` (this is (22.1) with `a_N = A₀`), that the
shortfall is `δ(t) = A₀ (t + Γ(t))` with `δ(B) = D`, and hence, with Lemma 6(b), that the
strategy guarantees `D` when `Γ` is superadditive (Proposition 22(b) for these strategies).
-/

namespace Blotto

open Finset

/-- The multiplicity of `k` in a triple. -/
def cnt3 (k : ℕ) (t : ℕ × ℕ × ℕ) : ℚ :=
  (if t.1 = k then 1 else 0) + (if t.2.1 = k then 1 else 0) + (if t.2.2 = k then 1 else 0)

/-- The marginal of a weighted list of triples. -/
def tm (T : List (ℚ × ℕ × ℕ × ℕ)) (k : ℕ) : ℚ := (T.map fun t => t.1 * cnt3 k t.2).sum

/-- The total weight of a list of triples. -/
def tw (T : List (ℚ × ℕ × ℕ × ℕ)) : ℚ := (T.map Prod.fst).sum

/-- The prescribed marginal `τₖ = 1 + β(N+1-k) - β(N+w+1-k)`. -/
def tau (w N : ℕ) (β : ℕ → ℚ) (k : ℕ) : ℚ := 1 + β (N + 1 - k) - β (N + w + 1 - k)

/-- Triples of indices in `[1, N]`. -/
def TrRange (N : ℕ) (t : ℚ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.2.1 ∧ t.2.1 ≤ N ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ N ∧ 1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ N

/-- A configuration for `N` (Section 14.4). -/
structure Config (w N : ℕ) where
  β : ℕ → ℚ
  T : List (ℚ × ℕ × ℕ × ℕ)
  β_nonneg : ∀ j, 0 ≤ β j
  β_lo : ∀ j, j ≤ w → β j = 0
  β_hi : ∀ j, N ≤ j → β j = 0
  T_nonneg : ∀ t ∈ T, 0 ≤ t.1
  T_range : ∀ t ∈ T, TrRange N t
  T_sum : ∀ t ∈ T, t.2.1 + t.2.2.1 + t.2.2.2 = N + w + 2
  marg : ∀ k, 1 ≤ k → k ≤ N → tm T k = tau w N β k

lemma list_sum_congr {α : Type*} {L : List α} {f g : α → ℚ} (h : ∀ a ∈ L, f a = g a) :
    (L.map f).sum = (L.map g).sum := congrArg List.sum (List.map_congr_left h)

lemma list_sum_mul_left {α : Type} {L : List α} {f : α → ℚ} {a : ℚ} :
    (L.map fun x => a * f x).sum = a * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma tm_cons (t : ℚ × ℕ × ℕ × ℕ) (T : List (ℚ × ℕ × ℕ × ℕ)) (k : ℕ) :
    tm (t :: T) k = t.1 * cnt3 k t.2 + tm T k := by simp [tm]

lemma tm_append (T T' : List (ℚ × ℕ × ℕ × ℕ)) (k : ℕ) : tm (T ++ T') k = tm T k + tm T' k := by
  simp [tm]

lemma tw_cons (t : ℚ × ℕ × ℕ × ℕ) (T : List (ℚ × ℕ × ℕ × ℕ)) : tw (t :: T) = t.1 + tw T := by
  simp [tw]

/-! ### Sums over `[1, N]` -/

lemma sum_cnt3 {N : ℕ} {t : ℚ × ℕ × ℕ × ℕ} (h : TrRange N t) :
    ∑ k ∈ Icc 1 N, cnt3 k t.2 = 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold cnt3
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, sum_ite_eq]
  simp only [mem_Icc, h1, h2, h3, h4, h5, h6, and_self, ite_true]; norm_num

lemma wsum_cnt3 {N : ℕ} {t : ℚ × ℕ × ℕ × ℕ} (h : TrRange N t) :
    ∑ k ∈ Icc 1 N, (k : ℚ) * cnt3 k t.2 = t.2.1 + t.2.2.1 + t.2.2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold cnt3
  simp only [mul_add, mul_ite, mul_one, mul_zero]
  rw [sum_add_distrib, sum_add_distrib]
  have e : ∀ a, ∑ k ∈ Icc 1 N, (if a = k then (k : ℚ) else 0) = if a ∈ Icc 1 N then (a : ℚ) else 0 :=
    fun a => by rw [← sum_ite_eq]
  rw [e, e, e]
  simp only [mem_Icc, h1, h2, h3, h4, h5, h6, and_self, ite_true]

lemma sum_tm {N : ℕ} {T : List (ℚ × ℕ × ℕ × ℕ)} (h : ∀ t ∈ T, TrRange N t) :
    ∑ k ∈ Icc 1 N, tm T k = 3 * tw T := by
  induction T with
  | nil => simp [tm, tw]
  | cons t T ih =>
    simp only [tm_cons, tw_cons, sum_add_distrib, ← mul_sum]
    rw [sum_cnt3 (h t (by simp)), ih fun t ht => h t (by simp [ht])]; ring

lemma wsum_tm {N S : ℕ} {T : List (ℚ × ℕ × ℕ × ℕ)} (h : ∀ t ∈ T, TrRange N t)
    (hS : ∀ t ∈ T, t.2.1 + t.2.2.1 + t.2.2.2 = S) :
    ∑ k ∈ Icc 1 N, (k : ℚ) * tm T k = S * tw T := by
  induction T with
  | nil => simp [tm, tw]
  | cons t T ih =>
    simp only [tm_cons, tw_cons, mul_add, sum_add_distrib]
    have e : ∑ k ∈ Icc 1 N, (k : ℚ) * (t.1 * cnt3 k t.2) = t.1 * ∑ k ∈ Icc 1 N, (k : ℚ) * cnt3 k t.2 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e, wsum_cnt3 (h t (by simp)), ih (fun t ht => h t (by simp [ht])) (fun t ht => hS t (by simp [ht]))]
    have := hS t (by simp)
    have e2 : ((t.2.1 : ℚ) + t.2.2.1 + t.2.2.2) = S := by exact_mod_cast this
    rw [e2]; ring

lemma sum_Icc_id (N : ℕ) : ∑ k ∈ Icc 1 N, (k : ℚ) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- Reflection of a sum against `β(N + a + 1 - k)`, when `β` vanishes on `[0, a]` and from `N`
on. -/
lemma sum_refl {N a : ℕ} (β g : ℕ → ℚ) (hβ : ∀ j, (j ≤ a ∨ N ≤ j) → β j = 0) :
    ∑ k ∈ Icc 1 N, g k * β (N + a + 1 - k) = ∑ j ∈ Icc 1 N, g (N + a + 1 - j) * β j := by
  apply sum_bij_ne_zero (fun k _ _ => N + a + 1 - k)
  · intro k hk h
    simp only [mem_Icc] at hk ⊢
    by_contra hc
    exact h (by rw [hβ _ (by omega), mul_zero])
  · intro k₁ hk₁ _ k₂ hk₂ _ he
    simp only [mem_Icc] at hk₁ hk₂
    omega
  · intro j hj h
    simp only [mem_Icc] at hj
    have hj' : a + 1 ≤ j ∧ j + 1 ≤ N := by
      by_contra hc
      exact h (by rw [hβ _ (by omega), mul_zero])
    refine ⟨N + a + 1 - j, by simp only [mem_Icc]; omega, ?_, by omega⟩
    rw [show N + a + 1 - (N + a + 1 - j) = j by omega]
    exact h
  · intro k hk _
    simp only [mem_Icc] at hk
    rw [show N + a + 1 - (N + a + 1 - k) = k by omega]

lemma sum_tau {w N : ℕ} {β : ℕ → ℚ} (hlo : ∀ j, j ≤ w → β j = 0) (hhi : ∀ j, N ≤ j → β j = 0) :
    ∑ k ∈ Icc 1 N, tau w N β k = N := by
  unfold tau
  have h0 : ∀ j, (j ≤ 0 ∨ N ≤ j) → β j = 0 := fun j h => by
    rcases h with h | h
    · exact hlo j (by omega)
    · exact hhi j h
  have hw : ∀ j, (j ≤ w ∨ N ≤ j) → β j = 0 := fun j h => by
    rcases h with h | h
    · exact hlo j h
    · exact hhi j h
  have e1 := sum_refl β (fun _ => 1) h0
  have e2 := sum_refl β (fun _ => 1) hw
  simp only [one_mul, add_zero] at e1 e2
  rw [sum_sub_distrib, sum_add_distrib, e1, e2]; simp

lemma wsum_tau {w N : ℕ} {β : ℕ → ℚ} (hlo : ∀ j, j ≤ w → β j = 0) (hhi : ∀ j, N ≤ j → β j = 0) :
    ∑ k ∈ Icc 1 N, (k : ℚ) * tau w N β k = N * (N + 1) / 2 - w * ∑ j ∈ Icc 1 N, β j := by
  unfold tau
  have h0 : ∀ j, (j ≤ 0 ∨ N ≤ j) → β j = 0 := fun j h => by
    rcases h with h | h
    · exact hlo j (by omega)
    · exact hhi j h
  have hw : ∀ j, (j ≤ w ∨ N ≤ j) → β j = 0 := fun j h => by
    rcases h with h | h
    · exact hlo j h
    · exact hhi j h
  have e1 := sum_refl β (fun k => (k : ℚ)) h0
  have e2 := sum_refl β (fun k => (k : ℚ)) hw
  simp only [add_zero] at e1 e2
  simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib]
  have key : ∑ j ∈ Icc 1 N, ((N + 1 - j : ℕ) : ℚ) * β j -
      ∑ j ∈ Icc 1 N, ((N + w + 1 - j : ℕ) : ℚ) * β j = -(w * ∑ j ∈ Icc 1 N, β j) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_Icc] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2, sum_Icc_id]
  linarith

namespace Config

variable {w N : ℕ} (c : Config w N)

/-- The triples have total weight `N/3`. -/
lemma tw_eq : tw c.T = N / 3 := by
  have h1 := sum_tm c.T_range
  rw [sum_congr rfl fun k hk => c.marg k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2,
    sum_tau c.β_lo c.β_hi] at h1
  linarith

/-- `w ∑ⱼ βⱼ = N(N - 1 - 2w)/6`. -/
lemma sum_beta : (w : ℚ) * ∑ j ∈ Icc 1 N, c.β j = N * (N - 1 - 2 * w) / 6 := by
  have h1 := wsum_tm c.T_range c.T_sum
  rw [sum_congr rfl fun k hk => by rw [c.marg k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2],
    wsum_tau c.β_lo c.β_hi, tw_eq] at h1
  push_cast at h1
  linarith

lemma sum_beta' : ∑ j ∈ Icc (w + 1) (N - 1), c.β j = ∑ j ∈ Icc 1 N, c.β j := by
  apply sum_subset
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj hj'
    simp only [mem_Icc, not_and_or, not_le] at hj hj'
    rcases hj' with h | h
    · exact c.β_lo j (by omega)
    · exact c.β_hi j (by omega)

/-- `A₀ = 6w/(N(N-1))`. -/
noncomputable def A0 (w N : ℕ) : ℚ := 6 * w / (N * (N - 1))

/-- The support of the strategy of the configuration. -/
noncomputable def supp : List (List ℕ × ℚ) :=
  ((Icc (w + 1) (N - 1)).toList.map fun j =>
      ([2 * j, 2 * N + 2 * w + 1 - 2 * j], A0 w N * c.β j)) ++
    c.T.map fun t => ([2 * t.2.1 - 1, 2 * t.2.2.1 - 1, 2 * t.2.2.2 - 1], A0 w N * t.1)

lemma A0_nonneg (hN : 2 ≤ N) : 0 ≤ A0 w N := by
  unfold A0
  have : (1 : ℚ) ≤ N - 1 := by
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  positivity

lemma supp_nonneg (hN : 2 ≤ N) : ∀ p ∈ c.supp, 0 ≤ p.2 := by
  intro p hp
  simp only [supp, List.mem_append, List.mem_map, mem_toList] at hp
  rcases hp with ⟨j, _, rfl⟩ | ⟨t, ht, rfl⟩
  · exact mul_nonneg (A0_nonneg hN) (c.β_nonneg j)
  · exact mul_nonneg (A0_nonneg hN) (c.T_nonneg t ht)

lemma supp_total (hw : 1 ≤ w) (hN : 2 ≤ N) : (c.supp.map Prod.snd).sum = 1 := by
  simp only [supp, List.map_append, List.sum_append, List.map_map]
  have e1 : (((Icc (w + 1) (N - 1)).toList.map
      (Prod.snd ∘ fun j => ([2 * j, 2 * N + 2 * w + 1 - 2 * j], A0 w N * c.β j))).sum) =
      A0 w N * ∑ j ∈ Icc 1 N, c.β j := by
    rw [sum_map_toList]; simp only [Function.comp, ← mul_sum]; rw [sum_beta']
  have e2 : (c.T.map (Prod.snd ∘ fun t : ℚ × ℕ × ℕ × ℕ =>
      ([2 * t.2.1 - 1, 2 * t.2.2.1 - 1, 2 * t.2.2.2 - 1], A0 w N * t.1))).sum = A0 w N * tw c.T := by
    unfold tw
    induction c.T with
    | nil => simp
    | cons t T ih => simp only [List.map_cons, List.sum_cons, Function.comp] at ih ⊢; rw [ih]; ring
  rw [e1, e2, tw_eq]
  have hs := c.sum_beta
  have hwq : (w : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ w := by exact_mod_cast hw
    linarith
  have hN1 : (N : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (N : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have : ∑ j ∈ Icc 1 N, c.β j = N * (N - 1 - 2 * w) / (6 * w) := by
    field_simp; linarith
  rw [this]; unfold A0; field_simp; ring

/-- The strategy of a configuration. -/
noncomputable def strat (hw : 1 ≤ w) (hN : 2 ≤ N) : DStrat where
  supp := c.supp
  nonneg := c.supp_nonneg hN
  total := c.supp_total hw hN

lemma strat_Sums (hw : 1 ≤ w) (hN : 2 ≤ N) : (c.strat hw hN).Sums (2 * N + 2 * w + 1) := by
  intro p hp
  simp only [strat, supp, List.mem_append, List.mem_map, mem_toList, mem_Icc] at hp
  rcases hp with ⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩
  · simp; omega
  · have := c.T_sum t ht; have := c.T_range t ht; unfold TrRange at this
    simp; omega

lemma strat_Len (hw : 1 ≤ w) (hN : 2 ≤ N) : (c.strat hw hN).Len 3 := by
  intro p hp
  simp only [strat, supp, List.mem_append, List.mem_map, mem_toList] at hp
  rcases hp with ⟨j, _, rfl⟩ | ⟨t, _, rfl⟩ <;> simp

lemma strat_Le (hw : 1 ≤ w) (hN : 2 ≤ N) : (c.strat hw hN).Le (2 * N - 1) := by
  intro p hp
  simp only [strat, supp, List.mem_append, List.mem_map, mem_toList, mem_Icc] at hp
  rcases hp with ⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  · have := c.T_range t ht; unfold TrRange at this
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega

/-- The marginal of the strategy: `A₀ βⱼ` at `2j` and `A₀ (1 + β(N+1-k))` at `2k - 1`. -/
lemma strat_M (hw : 1 ≤ w) (hN : 2 ≤ N) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2 * N - 1) :
    (c.strat hw hN).M v =
      if v % 2 = 0 then A0 w N * c.β (v / 2) else A0 w N * (1 + c.β (N + 1 - (v + 1) / 2)) := by
  simp only [DStrat.M, strat, supp, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  rw [sum_map_toList]
  by_cases hv : v % 2 = 0
  · rw [ite_T hv]
    have e1 : ∑ j ∈ Icc (w + 1) (N - 1), A0 w N * c.β j *
        (([2 * j, 2 * N + 2 * w + 1 - 2 * j].count v : ℕ) : ℚ) =
        ∑ j ∈ Icc (w + 1) (N - 1), if v / 2 = j then A0 w N * c.β j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      rw [DStrat.count_pair]
      by_cases h : v / 2 = j
      · rw [ite_T h, ite_T (by omega), ite_F (by omega)]; ring
      · rw [ite_F h, ite_F (by omega), ite_F (by omega)]; ring
    have e2 : (c.T.map fun t : ℚ × ℕ × ℕ × ℕ => A0 w N * t.1 *
        (([2 * t.2.1 - 1, 2 * t.2.2.1 - 1, 2 * t.2.2.2 - 1].count v : ℕ) : ℚ)).sum = 0 := by
      rw [list_sum_congr (g := fun _ => 0) fun t ht => by
        have := c.T_range t ht; unfold TrRange at this
        rw [count_trip, ite_F (by omega), ite_F (by omega), ite_F (by omega)]; ring]
      simp
    rw [e1, e2, sum_ite_eq]
    split_ifs with h
    · ring
    · simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · rw [c.β_lo _ (by omega)]; ring
      · rw [c.β_hi _ (by omega)]; ring
  · rw [ite_F hv]
    set k := (v + 1) / 2 with hk
    have e1 : ∑ j ∈ Icc (w + 1) (N - 1), A0 w N * c.β j *
        (([2 * j, 2 * N + 2 * w + 1 - 2 * j].count v : ℕ) : ℚ) =
        ∑ j ∈ Icc (w + 1) (N - 1), if N + w + 1 - k = j then A0 w N * c.β j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      rw [DStrat.count_pair]
      by_cases h : N + w + 1 - k = j
      · rw [ite_T h, ite_F (by omega), ite_T (by omega)]; ring
      · rw [ite_F h, ite_F (by omega), ite_F (by omega)]; ring
    have e2 : (c.T.map fun t : ℚ × ℕ × ℕ × ℕ => A0 w N * t.1 *
        (([2 * t.2.1 - 1, 2 * t.2.2.1 - 1, 2 * t.2.2.2 - 1].count v : ℕ) : ℚ)).sum =
        A0 w N * tm c.T k := by
      unfold tm
      rw [← list_sum_mul_left]
      refine list_sum_congr fun t ht => ?_
      have := c.T_range t ht; unfold TrRange at this
      rw [count_trip]; unfold cnt3
      have q1 : (2 * t.2.1 - 1 = v) ↔ (t.2.1 = k) := by omega
      have q2 : (2 * t.2.2.1 - 1 = v) ↔ (t.2.2.1 = k) := by omega
      have q3 : (2 * t.2.2.2 - 1 = v) ↔ (t.2.2.2 = k) := by omega
      simp only [q1, q2, q3]; ring
    rw [e1, e2, sum_ite_eq, c.marg k (by omega) (by omega)]
    unfold tau
    have hb : ite (N + w + 1 - k ∈ Icc (w + 1) (N - 1)) (A0 w N * c.β (N + w + 1 - k)) 0 =
        A0 w N * c.β (N + w + 1 - k) := by
      split_ifs with h
      · rfl
      · simp only [mem_Icc, not_and_or, not_le] at h
        rw [c.β_hi _ (by omega)]; ring
    rw [hb]; ring

end Config

/-! ### The shortfall -/

lemma sum_count_Icc {B : ℕ} (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ d ∧ d ≤ B) :
    ∑ v ∈ Icc 1 B, (l.count v : ℚ) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    push_cast
    rw [sum_add_distrib, ih (fun d hd => h d (by simp [hd])), sum_ite_eq]
    have := h a (by simp)
    simp [mem_Icc, this.1, this.2]

lemma sum_M_Icc {B : ℕ} (L : List (List ℕ × ℚ)) (h : ∀ p ∈ L, ∀ d ∈ p.1, 1 ≤ d ∧ d ≤ B) :
    ∑ v ∈ Icc 1 B, (L.map fun p => p.2 * (p.1.count v : ℚ)).sum =
      (L.map fun p => p.2 * (p.1.length : ℚ)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
    rw [sum_count_Icc p.1 (h p (by simp)), ih (fun q hq => h q (by simp [hq]))]

/-- `δ(B) = 2 ∑ M - M(1)`. -/
lemma Phi_top {B : ℕ} (hB1 : 1 ≤ B) (μ : ℕ → ℚ) : Phi B μ B = 2 * ∑ v ∈ Icc 1 B, μ v - μ 1 := by
  unfold Phi
  have e : ∀ v ∈ Icc 1 B, μ v * hB B (B + v) = 2 * μ v - (if 1 = v then μ v else 0) := by
    intro v hv
    simp only [mem_Icc] at hv
    unfold hB
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_ite_eq]
  simp [mem_Icc, hB1]

namespace Config

variable {w N : ℕ} (c : Config w N)

/-- The shortfall of the strategy of a configuration: `δ(t) = A₀ (t + Γ(t))`. -/
lemma strat_Phi (hw : 1 ≤ w) (hN : 2 ≤ N) {t : ℕ} (ht : t ≤ 2 * N - 1) :
    Phi (2 * N - 1) (c.strat hw hN).M t = A0 w N * (t + Gam N c.β t) := by
  set μ : ℕ → ℚ := fun v => if 1 ≤ v ∧ v ≤ 2 * N - 1 then
      (if v % 2 = 0 then A0 w N * c.β (v / 2) else A0 w N * (1 + c.β (N + 1 - (v + 1) / 2)))
      else 0 with hμ
  rw [Phi_congr (ν := μ) (fun v h1 h2 => by
    rw [c.strat_M hw hN h1 h2]; simp only [hμ, h1, h2, and_self, ite_true]) t]
  have hz : ∀ v, v ∉ Icc 1 (2 * N - 1) → μ v = 0 := fun v hv => by
    simp only [mem_Icc] at hv; simp only [hμ, ite_F hv]
  induction t with
  | zero => rw [Phi_zero, Gam_zero]; ring
  | succ t ih =>
    have hs := Phi_step μ hz (x := t + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    rw [show Phi (2 * N - 1) μ (t + 1) = Phi (2 * N - 1) μ t +
      (μ (2 * N - 1 + 1 - (t + 1)) + μ (2 * N - 1 + 2 - (t + 1))) by linarith, ih (by omega),
      Gam_succ]
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · have ha : μ (2 * N - 1 + 1 - (2 * m + 1)) = A0 w N * (1 + c.β (m + 1)) := by
        simp only [hμ]
        rw [ite_T (by omega), ite_F (by omega),
          show N + 1 - (2 * N - 1 + 1 - (2 * m + 1) + 1) / 2 = m + 1 by omega]
      have hb : μ (2 * N - 1 + 2 - (2 * m + 1)) = A0 w N * c.β (N - m) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [hμ]; rw [ite_F (by omega), Nat.sub_zero, c.β_hi N le_rfl, mul_zero]
        · simp only [hμ]
          rw [ite_T (by omega), ite_T (by omega),
            show (2 * N - 1 + 2 - (2 * m + 1)) / 2 = N - m by omega]
      rw [ha, hb, show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
      push_cast; ring
    · have ha : μ (2 * N - 1 + 1 - (2 * m + 1 + 1)) = A0 w N * c.β (N - (m + 1)) := by
        simp only [hμ]
        rw [ite_T (by omega), ite_T (by omega),
          show (2 * N - 1 + 1 - (2 * m + 1 + 1)) / 2 = N - (m + 1) by omega]
      have hb : μ (2 * N - 1 + 2 - (2 * m + 1 + 1)) = A0 w N * (1 + c.β (m + 1)) := by
        simp only [hμ]
        rw [ite_T (by omega), ite_F (by omega),
          show N + 1 - (2 * N - 1 + 2 - (2 * m + 1 + 1) + 1) / 2 = m + 1 by omega]
      rw [ha, hb, show (2 * m + 1 + 2) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      push_cast; ring

/-- `δ(B) = A₀ (B + 4 ∑ⱼ βⱼ)`. -/
lemma strat_Phi_top (hw : 1 ≤ w) (hN : 2 * w + 2 ≤ N) :
    Phi (2 * N - 1) (c.strat hw (by omega)).M (2 * N - 1) =
      A0 w N * (2 * N - 1 + 4 * ∑ j ∈ Icc 1 N, c.β j) := by
  rw [Phi_top (by omega), c.strat_M hw (by omega) le_rfl (by omega)]
  simp only [DStrat.M]
  rw [sum_M_Icc]
  · simp only [strat, supp, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [sum_map_toList]
    simp only [List.length_cons, List.length_nil]
    have e1 : ∑ j ∈ Icc (w + 1) (N - 1), A0 w N * c.β j * ((0 + 1 + 1 : ℕ) : ℚ) =
        2 * A0 w N * ∑ j ∈ Icc 1 N, c.β j := by
      rw [← sum_beta', mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
    have e2 : (c.T.map fun t : ℚ × ℕ × ℕ × ℕ => A0 w N * t.1 * ((0 + 1 + 1 + 1 : ℕ) : ℚ)).sum =
        3 * A0 w N * tw c.T := by
      unfold tw; rw [← list_sum_mul_left]; exact list_sum_congr fun _ _ => by push_cast; ring
    rw [e1, e2, tw_eq, ite_F (by omega), show N + 1 - (1 + 1) / 2 = N by omega, c.β_hi N le_rfl]
    ring
  · intro p hp
    simp only [strat, supp, List.mem_append, List.mem_map, mem_toList, mem_Icc] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    · have := c.T_range t ht; unfold TrRange at this
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega

/-- A configuration whose `Γ` is superadditive gives the lower bound of Theorem 11 in case (III):
Proposition 22(b) with Lemma 6(b). -/
theorem lower {B C K : ℕ} (hw : 1 ≤ w) (hN : 2 * w + 2 ≤ N) (hB : B + 1 = 2 * N)
    (hC : C = B + 2 * w + 2) (hK : 3 ≤ K) (hsup : SupA (2 * N - 1) (Gam N c.β)) :
    IsLower (K * (B + 1) - C) B K
      (1 - (4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1))) / K ^ 2) := by
  obtain rfl : B = 2 * N - 1 := by omega
  subst hC
  have hN2 : 2 ≤ N := by omega
  have hA : 0 ≤ A0 w N := A0_nonneg hN2
  refine DStrat.lower_of_sup (by omega) (c.strat hw hN2)
    ((c.strat_Sums hw hN2).congr (by omega)) ((c.strat_Len hw hN2).mono hK) (c.strat_Le hw hN2)
    (fun t₁ t₂ h1 h2 h12 => ?_) (le_of_eq ?_)
  · rw [c.strat_Phi hw hN2 (by omega), c.strat_Phi hw hN2 (by omega),
      c.strat_Phi hw hN2 (by omega)]
    have := mul_le_mul_of_nonneg_left (hsup t₁ t₂ h1 h2 h12) hA
    push_cast; nlinarith
  · rw [c.strat_Phi_top hw hN]
    have hs := c.sum_beta
    have hwq : (1 : ℚ) ≤ w := by exact_mod_cast hw
    have hNq : (2 * (w : ℚ) + 2) ≤ N := by exact_mod_cast hN
    have hw0 : (w : ℚ) ≠ 0 := by linarith
    have : ∑ j ∈ Icc 1 N, c.β j = N * (N - 1 - 2 * w) / (6 * w) := by field_simp; linarith
    rw [this]
    have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [hBq]
    unfold A0
    have : (N : ℚ) - 1 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 + 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 2 ≠ 0 := by linarith
    rw [show 2 * (N : ℚ) - 1 - 1 = 2 * (N - 1) by ring, show 2 * (N : ℚ) - 1 + 1 = 2 * N by ring]
    field_simp; ring

end Config

end Blotto
