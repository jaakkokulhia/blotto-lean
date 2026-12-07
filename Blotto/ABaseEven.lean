import Blotto.Deficit

/-!
# Item B5b, part 2: the strategies of A for even `B` (Section 12.1, Lemmas 13 to 15)

`B = 2n` and `μ = C/(n(n+1))`.
-/

namespace Blotto

open Finset DStrat

/-! ### Sums -/

lemma sum_range_ite_ge (N s : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range N, (if s ≤ i then f i else 0) = ∑ j ∈ range (N - s), f (s + j) := by
  rw [← sum_filter]
  have : (range N).filter (fun i => s ≤ i) = Ico s N := by ext i; simp; omega
  rw [this, sum_Ico_eq_sum_range]

lemma sum_range_ite_eq' (N a : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range N, (if i = a then f i else 0) = if a < N then f a else 0 := by
  rw [sum_ite_eq']; simp [mem_range]

lemma sum_lin (m : ℕ) (a b : ℚ) :
    ∑ j ∈ range m, (a + b * j) = m * a + b * (m * (m - 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_quad (m : ℕ) (a b c : ℚ) :
    ∑ j ∈ range m, (a + b * j + c * j ^ 2) =
      m * a + b * (m * (m - 1) / 2) + c * ((m - 1) * m * (2 * m - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### Lemma 13: three even parts -/

/-- The weight `q_z` of Lemma 13. -/
def q13 (n r z : ℕ) : ℚ :=
  2 * ((n : ℚ) - r + 1 + z) * ((n : ℚ) + r - 3 * z) / (n * (n + 1) * ((n : ℚ) - r + 1))

/-- The component `{2z} + U_ee(C - 2z)` of Lemma 13, `C = 2(n + r)`. -/
def X13 (n r z : ℕ) : DStrat :=
  addPart (2 * z) (pairAP (2 * (n + r) - 2 * z) (2 * (r - z)) 2 (n - r + 1 + z) (by omega))

/-- The list of components of Lemma 13. -/
def L13 (n r : ℕ) : List (DStrat × ℚ) :=
  (pairAP (2 * (n + r)) (2 * r) 2 (n - r + 1) (by omega), ((n : ℚ) + 3 - 2 * r) / (n + 1)) ::
    (List.range (r - 1)).map fun i => (X13 n r (i + 1), q13 n r (i + 1))

section L13

variable {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hr3 : 2 * r ≤ n + 3)
include hn hr1 hrn hr3

lemma q13_nonneg {z : ℕ} (hz : z ≤ r - 1) : 0 ≤ q13 n r z := by
  unfold q13
  have h1 : (0 : ℚ) ≤ (n : ℚ) + r - 3 * z := by
    have : 3 * z ≤ n + r := by omega
    have : ((3 * z : ℕ) : ℚ) ≤ ((n + r : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  have h2 : (0 : ℚ) < (n : ℚ) - r + 1 := by
    have : (r : ℚ) ≤ n := by exact_mod_cast hrn
    linarith
  have h3 : (0 : ℚ) < n := by exact_mod_cast hn
  positivity

lemma L13_nonneg : ∀ e ∈ L13 n r, 0 ≤ e.2 := by
  intro e he
  simp only [L13, List.mem_cons, List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨i, hi, rfl⟩
  · have : (2 * r : ℚ) ≤ n + 3 := by exact_mod_cast hr3
    have : (0 : ℚ) ≤ (n : ℚ) + 3 - 2 * r := by linarith
    positivity
  · exact q13_nonneg hn hr1 hrn hr3 (by omega)

omit hr3 in
lemma L13_total : ((L13 n r).map Prod.snd).sum = 1 := by
  simp only [L13, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, list_range_sum]
  have e : ∀ i : ℕ, q13 n r (i + 1) = (2 / (n * (n + 1) * ((n : ℚ) - r + 1))) *
      ((((n : ℚ) - r + 2) * (n + r - 3)) + ((n : ℚ) + r - 3 - 3 * ((n : ℚ) - r + 2)) * i +
        (-3) * (i : ℚ) ^ 2) := by
    intro i; unfold q13; push_cast; ring
  simp only [e]
  rw [← mul_sum, sum_quad]
  have h2 : (0 : ℚ) < (n : ℚ) - r + 1 := by
    have : (r : ℚ) ≤ n := by exact_mod_cast hrn
    linarith
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [Nat.cast_sub hr1]
  field_simp
  ring

lemma M13 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (mix (L13 n r) (L13_nonneg hn hr1 hrn hr3) (L13_total hn hr1 hrn)).M v =
      if v % 2 = 0 then (2 * (n + r) : ℚ) / (n * (n + 1)) else 0 := by
  rw [M_mix]
  simp only [L13, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, list_range_sum]
  rw [M_pair2 _ _ _ _ (by omega)]
  have hk : ((n - r + 1 : ℕ) : ℚ) = (n : ℚ) - r + 1 := by rw [Nat.cast_add, Nat.cast_sub hrn]; simp
  have h2 : (0 : ℚ) < (n : ℚ) - r + 1 := by
    have : (r : ℚ) ≤ n := by exact_mod_cast hrn
    linarith
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  -- each component `X13 z`, in terms of `L(z) = q_z · 2/(k+z)`
  have hX : ∀ i ∈ range (r - 1), q13 n r (i + 1) * (X13 n r (i + 1)).M v =
      (if r - (i + 1) ≤ v / 2 ∧ v % 2 = 0 then
        4 * ((n : ℚ) + r - 3 * (i + 1)) / (n * (n + 1) * ((n : ℚ) - r + 1)) else 0) +
      (if i + 1 = v / 2 ∧ v % 2 = 0 then q13 n r (i + 1) else 0) := by
    intro i hi
    simp only [mem_range] at hi
    rw [X13, M_addPart, M_pair2 _ _ _ _ (by omega), mul_add]
    congr 1
    · by_cases h : r - (i + 1) ≤ v / 2 ∧ v % 2 = 0
      · rw [ite_T (by omega), ite_T h, q13]
        have : ((n - r + 1 + (i + 1) : ℕ) : ℚ) = (n : ℚ) - r + 1 + (i + 1) := by
          rw [Nat.cast_add, hk]; push_cast; ring
        rw [this]
        have : (0 : ℚ) < (n : ℚ) - r + 1 + (i + 1) := by positivity
        field_simp
        push_cast
        ring
      · rw [ite_F (by omega), ite_F h, mul_zero]
    · by_cases h : i + 1 = v / 2 ∧ v % 2 = 0
      · rw [ite_T (by omega), ite_T h, mul_one]
      · rw [ite_F (by omega), ite_F h, mul_zero]
  rw [sum_congr rfl hX, sum_add_distrib]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, and_true,
      show 2 * x / 2 = x by omega, show (2 * r) % 2 = 0 by omega]
    -- the pair sum is over `i ≥ r - 1 - x`, the single part is `i = x - 1`
    have e1 : ∀ i ∈ range (r - 1), (if r - (i + 1) ≤ x then
        4 * ((n : ℚ) + r - 3 * (i + 1)) / (n * (n + 1) * ((n : ℚ) - r + 1)) else 0) =
        if r - 1 - x ≤ i then
          4 * ((n : ℚ) + r - 3 * (i + 1)) / (n * (n + 1) * ((n : ℚ) - r + 1)) else 0 :=
      fun i hi => by simp only [mem_range] at hi; congr 1; apply propext; omega
    have e2 : ∀ i ∈ range (r - 1), (if i + 1 = x then q13 n r (i + 1) else 0) =
        if i = x - 1 then q13 n r (i + 1) else 0 :=
      fun i hi => by congr 1; apply propext; omega
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_range_ite_ge, sum_range_ite_eq']
    set D : ℚ := n * (n + 1) * ((n : ℚ) - r + 1) with hD
    have hD0 : D ≠ 0 := by rw [hD]; positivity
    rcases Nat.lt_or_ge x r with hx | hx
    · rw [ite_F (by omega), mul_zero, zero_add, ite_T (by omega), ite_T trivial,
        show r - 1 - (r - 1 - x) = x by omega, show x - 1 + 1 = x by omega]
      have e3 : ∀ j ∈ range x, 4 * ((n : ℚ) + r - 3 * (((r - 1 - x + j : ℕ) : ℚ) + 1)) / D =
          4 * ((n : ℚ) + r - 3 * ((r : ℚ) - x)) / D + (-12 / D) * j := by
        intro j _
        rw [Nat.cast_add, Nat.cast_sub (show x ≤ r - 1 by omega), Nat.cast_sub hr1]
        field_simp; ring
      rw [sum_congr rfl e3, sum_lin, q13, ← hD]
      field_simp
      ring
    · rw [ite_T (by omega), ite_F (by omega), add_zero, ite_T trivial,
        show r - 1 - x = 0 by omega, Nat.sub_zero, hk]
      have e3 : ∀ j ∈ range (r - 1), 4 * ((n : ℚ) + r - 3 * (((0 + j : ℕ) : ℚ) + 1)) / D =
          4 * ((n : ℚ) + r - 3) / D + (-12 / D) * j := by
        intro j _; push_cast; field_simp; ring
      rw [sum_congr rfl e3, sum_lin, Nat.cast_sub hr1]
      field_simp
      ring
  · have h1 : (2 * x + 1) % 2 = 1 := by omega
    have h2 : 2 * r % 2 = 0 := by omega
    simp only [h1, h2, one_ne_zero, and_false, ite_false, sum_const_zero, mul_zero, add_zero]

/-- Lemma 13: for `C = 2(n + r)`, `1 ≤ r ≤ n`, `2r ≤ n + 3`, a strategy with at most three
deficits, all even, with marginal `μ = C/(n(n+1))` on the even values and `δ(t) = μt`. -/
theorem three_even : ∃ X : DStrat, X.Sums (2 * (n + r)) ∧ X.Len 3 ∧ X.Le (2 * n) ∧
    ∀ t ≤ 2 * n, Phi (2 * n) X.M t = (2 * (n + r) : ℚ) / (n * (n + 1)) * t := by
  refine ⟨mix (L13 n r) (L13_nonneg hn hr1 hrn hr3) (L13_total hn hr1 hrn), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L13, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩
    · exact pairAP_Sums (hm := by omega) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L13, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩
    · exact (pairAP_Len (hm := by omega)).mono (by omega)
    · exact addPart_Len pairAP_Len
  · refine mix_Le fun e he => ?_
    simp only [L13, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩
    · exact pairAP_Le (hm := by omega) (by omega) (by omega)
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))
  · intro t ht
    refine Phi_lin (fun v h1 h2 => ?_) ht
    rw [M13 hn hr1 hrn hr3 h1 h2, show 2 * n % 2 = 0 by omega]

end L13

/-! ### Lemma 14: four even parts -/

/-- The mixture of Lemma 14 for `C = 2n + 2s`, `2 ≤ s ≤ n`. -/
def L14 (n s : ℕ) (hs : 2 ≤ s) : List (DStrat × ℚ) :=
  [(oplus (blkE n) (pairAP (2 * s) 2 2 (s - 1) (by omega)), ((s : ℚ) - 1) / n),
   (pairAP (2 * (n + s)) (2 * s) 2 (n - s + 1) (by omega), 1 - ((s : ℚ) - 1) / n)]

section L14

variable {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
include hs hsn

lemma L14_nonneg : ∀ e ∈ L14 n s hs, 0 ≤ e.2 := by
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℚ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h2 : (s : ℚ) ≤ n := by exact_mod_cast hsn
  intro e he
  simp only [L14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact div_nonneg (by linarith) hn.le
  · rw [sub_nonneg, div_le_one hn]; linarith

omit hsn in
lemma L14_total : ((L14 n s hs).map Prod.snd).sum = 1 := by
  simp [L14]

lemma M14 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (mix (L14 n s hs) (L14_nonneg hs hsn) (L14_total hs)).M v =
      if v % 2 = 0 then (2 * (n + s) : ℚ) / (n * (n + 1)) else 0 := by
  rw [M_mix]
  simp only [L14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [M_oplus, blkE_M n v hv hv', M_pair2 _ _ _ _ (by omega), M_pair2 _ _ _ _ (by omega)]
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc1 : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc2 : ((n - s + 1 : ℕ) : ℚ) = (n : ℚ) - s + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsn]; simp
  have hs1 : (0 : ℚ) < (s : ℚ) - 1 := by
    have : (2 : ℚ) ≤ s := by exact_mod_cast hs
    linarith
  have hs2 : (0 : ℚ) < (n : ℚ) - s + 1 := by
    have : (s : ℚ) ≤ n := by exact_mod_cast hsn
    linarith
  rw [hc1, hc2]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · have h0 : 2 * x % 2 = 0 := by omega
    have h2 : 2 * s % 2 = 0 := by omega
    simp only [h0, h2, ite_true, and_true, show (2 : ℕ) % 2 = 0 from rfl]
    by_cases hx : x ≤ s - 1
    · rw [ite_T (by omega), ite_F (by omega)]
      field_simp; ring
    · rw [ite_F (by omega), ite_T (by omega)]
      field_simp; ring
  · have h1 : (2 * x + 1) % 2 = 1 := by omega
    simp only [h1, show 2 * s % 2 = 0 by omega, show (2 : ℕ) % 2 = 0 from rfl, one_ne_zero,
      and_false, ite_false]
    ring

end L14

/-- Lemma 14: for `C = 2n + 2s`, `1 ≤ s ≤ n + 1`, a strategy with at most four deficits, all
even, with marginal `μ = C/(n(n+1))` on the even values and `δ(t) = μt`.  For `s = 1` it is the
block `𝖯`, for `s = n + 1` it is `𝖤 ⊕ 𝖯`. -/
theorem four_even {n s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) :
    ∃ X : DStrat, X.Sums (2 * (n + s)) ∧ X.Len 4 ∧ X.Le (2 * n) ∧
      ∀ t ≤ 2 * n, Phi (2 * n) X.M t = (2 * (n + s) : ℚ) / (n * (n + 1)) * t := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rcases Nat.eq_or_lt_of_le hs1 with rfl | hs
  · refine ⟨blkP n hn, (blkP_Sums hn).congr (by ring), (blkP_Len hn).mono (by omega),
      blkP_Le hn, fun t ht => Phi_lin (fun v h1 h2 => ?_) ht⟩
    rw [blkP_M hn v h1 h2, show 2 * n % 2 = 0 by omega]
    congr 1; field_simp; ring
  rcases Nat.eq_or_lt_of_le hsn with rfl | hsn'
  · refine ⟨oplus (blkE n) (blkP n hn), (oplus_Sums (blkE_Sums n) (blkP_Sums hn)).congr (by ring),
      oplus_Len (blkE_Len n) (blkP_Len hn), oplus_Le (blkE_Le n) (blkP_Le hn),
      fun t ht => Phi_lin (fun v h1 h2 => ?_) ht⟩
    rw [M_oplus, blkE_M n v h1 h2, blkP_M hn v h1 h2, show 2 * n % 2 = 0 by omega]
    split_ifs
    · push_cast; field_simp
    · ring
  have hs2 : 2 ≤ s := by omega
  have hsn2 : s ≤ n := by omega
  refine ⟨mix (L14 n s hs2) (L14_nonneg hs2 hsn2) (L14_total hs2), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L14, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact (oplus_Sums (blkE_Sums n) (pairAP_Sums (hm := by omega) (by omega))).congr (by ring)
    · exact pairAP_Sums (hm := by omega) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L14, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact oplus_Len (blkE_Len n) (pairAP_Len (hm := by omega))
    · exact (pairAP_Len (hm := by omega)).mono (by omega)
  · refine mix_Le fun e he => ?_
    simp only [L14, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact oplus_Le (blkE_Le n) (pairAP_Le (hm := by omega) (by omega) (by omega))
    · exact pairAP_Le (hm := by omega) (by omega) (by omega)
  · intro t ht
    refine Phi_lin (fun v h1 h2 => ?_) ht
    rw [M14 hs2 hsn2 h1 h2, show 2 * n % 2 = 0 by omega]

/-! ### Odd sums: the target marginals -/

/-- `M^odd` for `B = 2n`: `1/n` at odd `v ≤ B - 1`, `μ - 1/n` at even `v ≤ B - 2`, `μ - 1/(2n)` at
`B`, and `0` outside `[1, B]`. -/
def Modd (n : ℕ) (μ : ℚ) (v : ℕ) : ℚ :=
  if v = 0 ∨ 2 * n < v then 0 else if v = 2 * n then μ - 1 / (2 * n)
  else if v % 2 = 1 then 1 / n else μ - 1 / n

lemma Phi_Modd {n : ℕ} (hn : 1 ≤ n) (μ : ℚ) {t : ℕ} (ht : t ≤ 2 * n) :
    Phi (2 * n) (Modd n μ) t = μ * t - if t = 1 then (1 : ℚ) / (2 * n) else 0 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  induction t with
  | zero => rw [Phi_zero]; simp
  | succ t ih =>
    have hz : ∀ v, v ∉ Icc 1 (2 * n) → Modd n μ v = 0 := fun v hv => by
      simp only [mem_Icc] at hv; unfold Modd; rw [ite_T (by omega)]
    have hs := Phi_step (Modd n μ) hz (x := t + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    rw [show Phi (2 * n) (Modd n μ) (t + 1) =
      Phi (2 * n) (Modd n μ) t + (Modd n μ (2 * n + 1 - (t + 1)) + Modd n μ (2 * n + 2 - (t + 1)))
      by linarith, ih (by omega)]
    unfold Modd
    rcases Nat.lt_trichotomy t 1 with h | rfl | h
    · obtain rfl : t = 0 := by omega
      simp (disch := omega) only [ite_T, ite_F]
      push_cast; ring
    · simp (disch := omega) only [ite_T, ite_F]
      push_cast; field_simp; ring
    · rcases Nat.even_or_odd' t with ⟨p, rfl | rfl⟩ <;>
        simp (disch := omega) only [ite_T, ite_F] <;> push_cast <;> ring

lemma Phi_Modd_le {n : ℕ} (hn : 1 ≤ n) (μ : ℚ) {t : ℕ} (ht : t ≤ 2 * n) :
    Phi (2 * n) (Modd n μ) t ≤ μ * t := by
  rw [Phi_Modd hn μ ht]
  have : (0 : ℚ) ≤ if t = 1 then (1 : ℚ) / (2 * n) else 0 := by split_ifs <;> positivity
  linarith

/-- The marginal of Lemma 15(a): `(B + 1 - v)/(n(n+1))` at odd `v`, `v/(n(n+1))` at even `v`. -/
def Ma (n v : ℕ) : ℚ :=
  if v = 0 ∨ 2 * n < v then 0 else if v % 2 = 1 then ((2 * n + 1 - v : ℕ) : ℚ) / (n * (n + 1))
  else (v : ℚ) / (n * (n + 1))

lemma Phi_Ma {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ≤ 2 * n) :
    Phi (2 * n) (Ma n) t =
      ((2 * n + 1 : ℚ) * t - if t % 2 = 1 then (1 : ℚ) else 0) / (n * (n + 1)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  induction t with
  | zero => rw [Phi_zero]; simp
  | succ t ih =>
    have hz : ∀ v, v ∉ Icc 1 (2 * n) → Ma n v = 0 := fun v hv => by
      simp only [mem_Icc] at hv; unfold Ma; rw [ite_T (by omega)]
    have hs := Phi_step (Ma n) hz (x := t + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    rw [show Phi (2 * n) (Ma n) (t + 1) =
      Phi (2 * n) (Ma n) t + (Ma n (2 * n + 1 - (t + 1)) + Ma n (2 * n + 2 - (t + 1)))
      by linarith, ih (by omega)]
    unfold Ma
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp (disch := omega) only [ite_T, ite_F]
      rw [show 2 * n + 1 - (0 + 1) = 2 * n by omega]
      push_cast; field_simp; ring
    · rcases Nat.even_or_odd' t with ⟨p, rfl | rfl⟩ <;>
        simp (disch := omega) only [ite_T, ite_F, Nat.cast_sub, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] <;>
        field_simp <;> ring

/-! ### Lemma 15(a): `C = B + 1` -/

def L15a (n : ℕ) : List (DStrat × ℚ) :=
  (List.range n).map fun i =>
    (pure [2 * i + 1, 2 * n - 2 * i], ((2 * n - 2 * i : ℕ) : ℚ) / (n * (n + 1)))

lemma L15a_nonneg (n : ℕ) : ∀ e ∈ L15a n, 0 ≤ e.2 := by
  intro e he
  simp only [L15a, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  positivity

lemma L15a_total {n : ℕ} (hn : 1 ≤ n) : ((L15a n).map Prod.snd).sum = 1 := by
  simp only [L15a, List.map_map, Function.comp_def, list_range_sum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have e : ∀ i ∈ range n, ((2 * n - 2 * i : ℕ) : ℚ) / (n * (n + 1)) =
      (2 * n / (n * (n + 1)) + (-2 / (n * (n + 1))) * i) := by
    intro i hi; simp only [mem_range] at hi
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [sum_congr rfl e, sum_lin]
  field_simp; ring

lemma M15a {n : ℕ} (hn : 1 ≤ n) {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (mix (L15a n) (L15a_nonneg n) (L15a_total hn)).M v = Ma n v := by
  rw [M_mix]
  simp only [L15a, List.map_map, Function.comp_def, list_range_sum, M_pure, count_pair]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  unfold Ma
  rw [ite_F (by omega)]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · rw [ite_F (by omega),
      sum_eq_zero (fun i hi => by simp only [mem_range] at hi; rw [ite_F (by omega)]),
      zero_add, sum_eq_single (n - x)]
    · rw [ite_T (by omega), show 2 * n - 2 * (n - x) = 2 * x by omega]; ring
    · intro i hi hne; simp only [mem_range] at hi; rw [ite_F (by omega)]
    · intro h; simp only [mem_range] at h; omega
  · rw [ite_T (by omega), sum_eq_single x, sum_eq_zero (fun i hi => by
      simp only [mem_range] at hi; rw [ite_F (by omega)])]
    · rw [ite_T rfl, show 2 * n - 2 * x = 2 * n + 1 - (2 * x + 1) by omega]; ring
    · intro i hi hne; rw [ite_F (by omega)]
    · intro h; simp only [mem_range] at h; omega

theorem odd_a {n : ℕ} (hn : 1 ≤ n) : ∃ X : DStrat, X.Sums (2 * n + 1) ∧ X.Len 2 ∧ X.Le (2 * n) ∧
    ∀ t ≤ 2 * n, Phi (2 * n) X.M t ≤ (2 * n + 1 : ℚ) / (n * (n + 1)) * t := by
  refine ⟨mix (L15a n) (L15a_nonneg n) (L15a_total hn), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L15a, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact pure_Sums (by simp; omega)
  · refine mix_Len fun e he => ?_
    simp only [L15a, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact pure_Len (by simp)
  · refine mix_Le fun e he => ?_
    simp only [L15a, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact pure_Le (by simp; omega)
  · intro t ht
    rw [Phi_congr (fun v h1 h2 => M15a hn h1 h2), Phi_Ma hn ht]
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    split_ifs <;> linarith

/-! ### Lemma 15(c): `B + 3 ≤ C ≤ 2B + 1`, `C = 2n + 2s + 1` with `1 ≤ s ≤ n` -/

/-- `U(C - B) = U(2s + 1)`, uniform over `[1, 2s]`. -/
def P15 (s : ℕ) (hs : 1 ≤ s) : DStrat := pairAP (2 * s + 1) 1 1 (2 * s) (by omega)

/-- `U(C)` over `[2s + 1, 2n]`; for `s = n` (weight `0`) a placeholder. -/
def Y15 (n s : ℕ) : DStrat :=
  if h : s < n then pairAP (2 * n + 2 * s + 1) (2 * s + 1) 1 (2 * n - 2 * s) (by omega)
  else pure [2 * n, 2 * n, 1]

def L15c (n s : ℕ) (hs : 1 ≤ s) : List (DStrat × ℚ) :=
  [(oplus (blkE n) (P15 s hs), ((2 * s - 1 : ℕ) : ℚ) / (2 * n)),
   (addPart (2 * n) (P15 s hs), (1 : ℚ) / (2 * n)),
   (Y15 n s, ((2 * n - 2 * s : ℕ) : ℚ) / (2 * n))]

section L15c

variable {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
include hs hsn

omit hsn in
lemma P15_M (v : ℕ) : (P15 s hs).M v = if 1 ≤ v ∧ v ≤ 2 * s then (1 : ℚ) / s else 0 := by
  rw [P15, M_pair1 _ _ _ _ (by omega)]
  split_ifs <;> first | omega | (push_cast; field_simp)

lemma Y15_Sums : (Y15 n s).Sums (2 * n + 2 * s + 1) := by
  unfold Y15; split_ifs with h
  · exact pairAP_Sums (by omega)
  · exact pure_Sums (by simp; omega)

omit hs hsn in
lemma Y15_Len : (Y15 n s).Len 4 := by
  unfold Y15; split_ifs with h
  · exact (pairAP_Len).mono (by omega)
  · exact pure_Len (by simp)

lemma Y15_Le : (Y15 n s).Le (2 * n) := by
  unfold Y15; split_ifs with h
  · exact pairAP_Le (by omega) (by omega)
  · exact pure_Le (by simp; omega)

omit hs in
lemma Y15_M (v : ℕ) : ((2 * n - 2 * s : ℕ) : ℚ) / (2 * n) * (Y15 n s).M v =
    if 2 * s + 1 ≤ v ∧ v ≤ 2 * n then (1 : ℚ) / (2 * n) * 2 else 0 := by
  unfold Y15; split_ifs with h h1 h1
  · rw [M_pair1 _ _ _ _ (by omega), ite_T (by omega)]
    have : (0 : ℚ) < ((2 * n - 2 * s : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * n - 2 * s)
    field_simp
  · rw [M_pair1 _ _ _ _ (by omega), ite_F (by omega), mul_zero]
  · omega
  · rw [show 2 * n - 2 * s = 0 by omega]; simp

omit hsn in
lemma L15c_nonneg : ∀ e ∈ L15c n s hs, 0 ≤ e.2 := by
  intro e he
  simp only [L15c, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> positivity

lemma L15c_total : ((L15c n s hs).map Prod.snd).sum = 1 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [L15c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; field_simp; ring

lemma M15c {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (mix (L15c n s hs) (L15c_nonneg hs) (L15c_total hs hsn)).M v =
      Modd n ((2 * n + 2 * s + 1 : ℚ) / (n * (n + 1))) v := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  rw [M_mix]
  simp only [L15c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Y15_M hsn, M_oplus, M_addPart, blkE_M n v hv hv', P15_M hs]
  rw [Nat.cast_sub (by omega)]
  unfold Modd
  split_ifs <;> first | omega | (push_cast; field_simp; done) | (push_cast; field_simp; ring)

end L15c

theorem odd_c {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ∃ X : DStrat, X.Sums (2 * n + 2 * s + 1) ∧ X.Len 4 ∧ X.Le (2 * n) ∧
      ∀ t ≤ 2 * n, Phi (2 * n) X.M t ≤ (2 * n + 2 * s + 1 : ℚ) / (n * (n + 1)) * t := by
  refine ⟨mix (L15c n s hs) (L15c_nonneg hs) (L15c_total hs hsn), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L15c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact (oplus_Sums (blkE_Sums n) (pairAP_Sums (by omega))).congr (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
    · exact Y15_Sums hs hsn
  · refine mix_Len fun e he => ?_
    simp only [L15c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact oplus_Len (blkE_Len n) pairAP_Len
    · exact (addPart_Len pairAP_Len).mono (by omega)
    · exact Y15_Len
  · refine mix_Le fun e he => ?_
    simp only [L15c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact oplus_Le (blkE_Le n) (pairAP_Le (by omega) (by omega))
    · exact addPart_Le le_rfl (pairAP_Le (by omega) (by omega))
    · exact Y15_Le hs hsn
  · intro t ht
    rw [Phi_congr (fun v h1 h2 => M15c hs hsn h1 h2)]
    exact Phi_Modd_le (by omega) _ ht

/-! ### Lemma 15(b): `C = B + 2h + 1`, `1 ≤ h`, `2h + 1 < n` -/

lemma sum_shift_lin (m s : ℕ) (f : ℕ → ℚ) (u w : ℚ) (hf : ∀ i, f i = u + w * i) :
    ∑ j ∈ range m, f (s + j) = m * (u + w * s) + w * (m * (m - 1) / 2) := by
  simp only [hf]
  have : ∀ j ∈ range m, u + w * ((s + j : ℕ) : ℚ) = (u + w * s) + w * j := fun j _ => by
    push_cast; ring
  rw [sum_congr rfl this, sum_lin]

lemma sum_prod_lin (m : ℕ) (p q r s : ℚ) :
    ∑ i ∈ range m, (p + q * i) * (r + s * i) =
      m * (p * r) + (p * s + q * r) * (m * (m - 1) / 2) +
        q * s * ((m - 1) * m * (2 * m - 1) / 6) := by
  rw [← sum_quad]; exact sum_congr rfl fun i _ => by ring

section L15b

variable (n h : ℕ)

def D15 : ℚ := 2 * h * n * (n + 1) * ((n : ℚ) - h)
def al15 (i : ℕ) : ℚ := (2 * h - 1) * ((n : ℚ) - 2 * i - 1) * ((n : ℚ) - h + i + 1) / D15 n h
def be15 (i : ℕ) : ℚ :=
  (2 * h - 1) * ((n : ℚ) + 2 * h - 3 - 4 * i) * ((n : ℚ) - h + i + 1) / D15 n h
def aa15 (i : ℕ) : ℚ := 2 * (2 * h - 1) * ((n : ℚ) - 2 * i - 1) / D15 n h
def bb15 (i : ℕ) : ℚ := (2 * h - 1) * ((n : ℚ) + 2 * h - 3 - 4 * i) / D15 n h
def q15 : ℚ := (2 * (n : ℚ) ^ 2 - (4 * h - 3) * n - 1) / (2 * n * (n + 1))

/-- `{2j - 1} + U_ee(C - 2j + 1)`, `j = i + 1`. -/
def A15 (i : ℕ) : DStrat :=
  addPart (2 * i + 1) (pairAP (2 * n + 2 * h - 2 * i) (2 * (h - i)) 2 (n - h + i + 1) (by omega))
/-- `{2j} + U(C - 2j)`, `j = i + 1`. -/
def B15 (i : ℕ) : DStrat :=
  addPart (2 * i + 2)
    (pairAP (2 * n + 2 * h - 2 * i - 1) (2 * (h - i) - 1) 1 (2 * (n - h + i + 1)) (by omega))

def L15b (h1 : 1 ≤ h) (hhn : h < n) : List (DStrat × ℚ) :=
  (pairAP (2 * n + 2 * h + 1) (2 * h + 1) 1 (2 * n - 2 * h) (by omega), q15 n h) ::
  (addPart (2 * n) (pairAP (2 * h + 1) 1 1 (2 * h) (by omega)), (1 : ℚ) / (2 * n)) ::
  ((List.range h).map fun i => (A15 n h i, al15 n h i)) ++
  ((List.range h).map fun i => (B15 n h i, be15 n h i))

variable {n h} (h1 : 1 ≤ h) (h2 : 2 * h + 1 < n)
include h1 h2

lemma D15_pos : 0 < D15 n h := by
  have : (h : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : h + 1 ≤ n)
  have : (1 : ℚ) ≤ h := by exact_mod_cast h1
  have : (0 : ℚ) < (n : ℚ) - h := by linarith
  have : (0 : ℚ) < h := by linarith
  have : (0 : ℚ) < n := by linarith
  unfold D15; exact mul_pos (by positivity) (by linarith)

lemma L15b_nonneg : ∀ e ∈ L15b n h h1 (by omega), 0 ≤ e.2 := by
  have hD := D15_pos h1 h2
  have hh : (1 : ℚ) ≤ h := by exact_mod_cast h1
  have hn : (2 * h + 2 : ℚ) ≤ n := by exact_mod_cast (by omega : 2 * h + 2 ≤ n)
  intro e he
  simp only [L15b, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · unfold q15
    have : 0 ≤ 2 * (n : ℚ) ^ 2 - (4 * h - 3) * n - 1 := by nlinarith
    positivity
  · positivity
  · have hi' : (i : ℚ) + 1 ≤ h := by exact_mod_cast hi
    unfold al15
    have : 0 ≤ (n : ℚ) - 2 * i - 1 := by linarith
    have : 0 ≤ (n : ℚ) - h + i + 1 := by linarith
    have : 0 ≤ 2 * (h : ℚ) - 1 := by linarith
    positivity
  · have hi' : (i : ℚ) + 1 ≤ h := by exact_mod_cast hi
    unfold be15
    have : 0 ≤ (n : ℚ) + 2 * h - 3 - 4 * i := by linarith
    have : 0 ≤ (n : ℚ) - h + i + 1 := by linarith
    have : 0 ≤ 2 * (h : ℚ) - 1 := by linarith
    positivity

lemma L15b_total : ((L15b n h h1 (by omega)).map Prod.snd).sum = 1 := by
  have hD := D15_pos h1 h2
  simp only [L15b, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
    Function.comp_def, list_range_sum]
  have ea : ∀ i ∈ range h, al15 n h i = (2 * h - 1) / D15 n h *
      (((n : ℚ) - 1) + (-2) * i) * (((n : ℚ) - h + 1) + 1 * i) := fun i _ => by
    unfold al15; ring
  have eb : ∀ i ∈ range h, be15 n h i = (2 * h - 1) / D15 n h *
      (((n : ℚ) + 2 * h - 3) + (-4) * i) * (((n : ℚ) - h + 1) + 1 * i) := fun i _ => by
    unfold be15; ring
  rw [sum_congr rfl ea, sum_congr rfl eb]
  simp only [mul_assoc]
  rw [← mul_sum, ← mul_sum, sum_prod_lin, sum_prod_lin]
  have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (0 : ℚ) < h := by exact_mod_cast h1
  have hnh : (0 : ℚ) < (n : ℚ) - h := by
    have : (h : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : h + 1 ≤ n)
    linarith
  unfold q15 D15
  field_simp
  ring

lemma A15_M {i v : ℕ} (hi : i < h) (_hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    al15 n h i * (A15 n h i).M v = (if v % 2 = 0 ∧ h - v / 2 ≤ i then aa15 n h i else 0) +
      (if i = v / 2 ∧ v % 2 = 1 then al15 n h i else 0) := by
  have hD := D15_pos h1 h2
  have hc : ((n - h + i + 1 : ℕ) : ℚ) = (n : ℚ) - h + i + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (n : ℚ) - h + i + 1 := by rw [← hc]; positivity
  rw [A15, M_addPart, M_pair2 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | simp | (unfold al15 aa15; field_simp)
  · split_ifs <;> first | omega | simp

lemma B15_M {i v : ℕ} (hi : i < h) (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    be15 n h i * (B15 n h i).M v = (if h - (v + 1) / 2 ≤ i then bb15 n h i else 0) +
      (if i = v / 2 - 1 ∧ v % 2 = 0 then be15 n h i else 0) := by
  have hD := D15_pos h1 h2
  have hc : ((2 * (n - h + i + 1) : ℕ) : ℚ) = 2 * ((n : ℚ) - h + i + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (n : ℚ) - h + i + 1 := by
    have : (0 : ℚ) < ((2 * (n - h + i + 1) : ℕ) : ℚ) := by positivity
    rw [hc] at this; linarith
  rw [B15, M_addPart, M_pair1 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | simp | (unfold be15 bb15; field_simp)
  · split_ifs <;> first | omega | simp

lemma UC15_M {v : ℕ} (hv' : v ≤ 2 * n) :
    q15 n h * (pairAP (2 * n + 2 * h + 1) (2 * h + 1) 1 (2 * n - 2 * h) (by omega)).M v =
      if 2 * h + 1 ≤ v then q15 n h / ((n : ℚ) - h) else 0 := by
  have hc : ((2 * n - 2 * h : ℕ) : ℚ) = 2 * ((n : ℚ) - h) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (n : ℚ) - h := by
    have : (0 : ℚ) < ((2 * n - 2 * h : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * n - 2 * h)
    rw [hc] at this; linarith
  rw [M_pair1 _ _ _ _ (by omega), hc]
  split_ifs <;> first | omega | simp | (field_simp)

lemma UP15_M {v : ℕ} (hv : 1 ≤ v) :
    (1 : ℚ) / (2 * n) * (addPart (2 * n) (pairAP (2 * h + 1) 1 1 (2 * h) (by omega))).M v =
      (if v ≤ 2 * h then (1 : ℚ) / (2 * n * h) else 0) +
        (if v = 2 * n then (1 : ℚ) / (2 * n) else 0) := by
  have hh : (0 : ℚ) < h := by exact_mod_cast h1
  have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [M_addPart, M_pair1 _ _ _ _ (by omega), mul_add]
  congr 1
  · split_ifs <;> first | omega | (rw [mul_zero]) | (push_cast; field_simp)
  · split_ifs <;> first | omega | simp

lemma M15b {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (mix (L15b n h h1 (by omega)) (L15b_nonneg h1 h2) (L15b_total h1 h2)).M v =
      Modd n ((2 * n + 2 * h + 1 : ℚ) / (n * (n + 1))) v := by
  have hD := D15_pos h1 h2
  have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (0 : ℚ) < h := by exact_mod_cast h1
  have hnh : (0 : ℚ) < (n : ℚ) - h := by
    have : (h : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : h + 1 ≤ n)
    linarith
  rw [M_mix]
  simp only [L15b, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
    Function.comp_def, list_range_sum]
  rw [UC15_M h1 h2 hv', UP15_M h1 h2 hv,
    sum_congr rfl (fun i hi => A15_M h1 h2 (mem_range.1 hi) hv hv'),
    sum_congr rfl (fun i hi => B15_M h1 h2 (mem_range.1 hi) hv hv'),
    sum_add_distrib, sum_add_distrib]
  have ea : ∀ i, aa15 n h i = 2 * (2 * h - 1) * ((n : ℚ) - 1) / D15 n h +
      (-4 * (2 * h - 1) / D15 n h) * i := fun i => by unfold aa15; ring
  have eb : ∀ i, bb15 n h i = (2 * h - 1) * ((n : ℚ) + 2 * h - 3) / D15 n h +
      (-4 * (2 * h - 1) / D15 n h) * i := fun i => by unfold bb15; ring
  unfold Modd
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(v = 0 ∨ 2 * n < v) by omega))]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · have e0 : (2 * x) % 2 = 0 := by omega
    have e1 : 2 * x / 2 = x := by omega
    have e2 : (2 * x + 1) / 2 = x := by omega
    simp only [e0, e1, e2, true_and, and_true, and_false, zero_ne_one, ite_false,
      sum_const_zero, add_zero]
    rw [sum_range_ite_ge, sum_range_ite_ge, sum_range_ite_eq']
    rcases Nat.lt_or_ge h x with hx | hx
    · rw [show h - x = 0 by omega, Nat.sub_zero, sum_shift_lin _ _ _ _ _ ea,
        sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero, zero_add]
      by_cases hB : x = n
      · subst hB
        simp only [ite_true]
        unfold q15 D15; push_cast; field_simp; ring
      · simp (disch := omega) only [ite_F, zero_add]
        unfold q15 D15; push_cast; field_simp; ring
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, h = y + 1 + k := ⟨h - (y + 1), by omega⟩
      rw [show y + 1 + k - (y + 1) = k by omega, show y + 1 + k - k = y + 1 by omega,
        show y + 1 - 1 = y by omega, sum_shift_lin _ _ _ _ _ ea, sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero, zero_add]
      have h3 : (n : ℚ) - (y + 1 + k) ≠ 0 := by push_cast at hnh; linarith
      unfold be15 D15; push_cast; field_simp; ring
  · have e0 : (2 * x + 1) % 2 = 1 := by omega
    have e1 : (2 * x + 1) / 2 = x := by omega
    have e2 : (2 * x + 1 + 1) / 2 = x + 1 := by omega
    simp only [e0, e1, e2, and_true, and_false, false_and, one_ne_zero, ite_false,
      sum_const_zero, add_zero, zero_add]
    rw [sum_range_ite_ge, sum_range_ite_eq']
    rcases Nat.lt_or_ge x h with hx | hx
    · obtain ⟨k, rfl⟩ : ∃ k, h = x + 1 + k := ⟨h - (x + 1), by omega⟩
      rw [show x + 1 + k - (x + 1) = k by omega, show x + 1 + k - k = x + 1 by omega,
        sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero, zero_add]
      have h3 : (n : ℚ) - (x + 1 + k) ≠ 0 := by push_cast at hnh; linarith
      unfold al15 D15; push_cast; field_simp; ring
    · rw [show h - (x + 1) = 0 by omega, Nat.sub_zero, sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero]
      unfold q15 D15; push_cast; field_simp; ring

end L15b

theorem odd_b {n h : ℕ} (h1 : 1 ≤ h) (h2 : 2 * h + 1 < n) :
    ∃ X : DStrat, X.Sums (2 * n + 2 * h + 1) ∧ X.Len 3 ∧ X.Le (2 * n) ∧
      ∀ t ≤ 2 * n, Phi (2 * n) X.M t ≤ (2 * n + 2 * h + 1 : ℚ) / (n * (n + 1)) * t := by
  refine ⟨mix (L15b n h h1 (by omega)) (L15b_nonneg h1 h2) (L15b_total h1 h2), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L15b, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact pairAP_Sums (hm := by omega) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L15b, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact (pairAP_Len (hm := by omega)).mono (by omega)
    · exact addPart_Len pairAP_Len
    · exact addPart_Len pairAP_Len
    · exact addPart_Len pairAP_Len
  · refine mix_Le fun e he => ?_
    simp only [L15b, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact pairAP_Le (hm := by omega) (by omega) (by omega)
    · exact addPart_Le le_rfl (pairAP_Le (by omega) (by omega))
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))
  · intro t ht
    rw [Phi_congr (fun v hv hv' => M15b h1 h2 hv hv')]
    exact Phi_Modd_le (by omega) _ ht

end Blotto
