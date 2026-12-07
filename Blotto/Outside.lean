import Blotto.Theorem7
import Blotto.UpperB
import Blotto.Deficit
import Blotto.Certificates

/-!
# Item B6: results outside the range (Proposition 8, Corollary 9, Section 16)

* Proposition 8: for `K ≥ 3`, `v(4K - 3, 3, K) = 1 - 9/(4K²)`.
* Corollary 9: for `K ≥ 3`, `ℓ ≥ 1`, `B ≥ ℓ + 1`, `(ℓ, B) ≠ (1, 3)`,
  `v(A, B, K) = 1 - (4/K²)(1 - v(B + ℓ + 1, B, 2))`, and the identity fails at `(ℓ, B) = (1, 3)`.
* Section 16: for `K ≥ 3`, `B = m = ⌊A/K⌋`, `r = A - Km`, `m + r ≥ K` and `r ≤ K - 2`, the value
  is never `r/K²`, and it equals `1 - (K - r)/K²` exactly when `r = K - 2`.
-/

namespace Blotto

open Finset DStrat

/-! ### Proposition 8 -/

/-- A's strategy in deficit form: deficit `3` (the partition `(4^{K-1}, 1)`) with probability
`3/4` and deficits `1, 1, 1` (the partition `(4^{K-3}, 3, 3, 3)`) with probability `1/4`. -/
def xi8 : DStrat :=
  mix [(DStrat.pure [3], 3 / 4), (DStrat.pure [1, 1, 1], 1 / 4)]
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> norm_num)
    (by norm_num)

lemma xi8_supp : xi8.supp = [([3], 3 / 4), ([1, 1, 1], 1 / 4)] := by
  simp [xi8, mix, DStrat.pure]

lemma xi8_Phi {t : ℕ} (ht : t ≤ 3) : Phi 3 xi8.M t ≤ 3 / 4 * t := by
  have e : Icc 1 3 = {1, 2, 3} := by decide
  interval_cases t <;>
  · simp [Phi, e, DStrat.M, xi8_supp, hB]
    try norm_num

theorem prop8_lower {K : ℕ} (hK : 3 ≤ K) :
    IsLower (K * (3 + 1) - 3) 3 K (1 - (9 / 4) / K ^ 2) :=
  lower_of_lin (by omega) xi8
    (by intro p hp; rw [xi8_supp] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl)
    (by intro p hp; rw [xi8_supp] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega)
    (by intro p hp; rw [xi8_supp] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp)
    (lam := 3 / 4) (fun t ht => xi8_Phi ht) (by norm_num)

/-- B's strategy: `(3, 0^{K-1})` with probability `3/4` and `(2, 1, 0^{K-2})` with
probability `1/4`. -/
def eta8 (m : ℕ) : Mixed (m + 2) 3 :=
  Mixed.of2 m 2 0 3 (fun i => if i = 0 then 3 else 2) (fun i => if i = 0 then 0 else 1)
    (fun i => if i = 0 then 3 else 1) 4
    (by intro i hi; interval_cases i <;> simp) (by simp [sum_range_succ]) (by norm_num)

lemma eta8_y (m : ℕ) {c : ℕ} (hc : c ≤ 4) :
    min (3 / 4 * (c : ℚ)) (9 / 4) ≤ (eta8 m).y c := by
  rcases (by omega : c ≤ 3 ∨ c = 4) with h | rfl
  · have e := Mixed.y_of2 (m := m) (N := 2) (B := 3) (x := fun i => if i = 0 then 3 else 2)
      (y := fun i => if i = 0 then 0 else 1) (w := fun i => if i = 0 then 3 else 1) (W := 4)
      (halloc := by intro i hi; interval_cases i <;> simp) (hW := by simp [sum_range_succ])
      (hW0 := by norm_num) h
    change (eta8 m).y c * 4 = _ at e
    have e' : (eta8 m).y c = (Ysum 3 2 (fun i => if i = 0 then 3 else 2)
        (fun i => if i = 0 then 0 else 1) (fun i => if i = 0 then 3 else 1) c : ℚ) / 4 := by
      rw [← e]; ring
    rw [e']
    interval_cases c <;> simp [Ysum, sum_range_succ, gN] <;> norm_num
  · have := Mixed.y_top_of2 (m := m) (N := 2) (B := 3) (x := fun i => if i = 0 then 3 else 2)
      (y := fun i => if i = 0 then 0 else 1) (w := fun i => if i = 0 then 3 else 1) (W := 4)
      (halloc := by intro i hi; interval_cases i <;> simp) (hW := by simp [sum_range_succ])
      (hW0 := by norm_num) (by intro i hi; interval_cases i <;> simp)
    change ((m + 3 : ℕ) : ℚ) ≤ (eta8 m).y (3 + 1) at this
    have h3 : (3 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by push_cast; linarith [(m.cast_nonneg : (0 : ℚ) ≤ m)]
    have : (9 / 4 : ℚ) ≤ (eta8 m).y 4 := by linarith
    exact (min_le_right _ _).trans this

/-- The counting step: `cₖ ∈ [0, 4]`, `∑ cₖ ≥ 3` give `∑ min(3cₖ/4, 9/4) ≥ 9/4`. -/
lemma sum_min_ge {K : ℕ} (c : Fin K → ℕ) (hS : 3 ≤ ∑ k, c k) :
    (9 / 4 : ℚ) ≤ ∑ k, min (3 / 4 * (c k : ℚ)) (9 / 4) := by
  have hnn : ∀ k, 0 ≤ min (3 / 4 * (c k : ℚ)) (9 / 4) := fun k => le_min (by positivity) (by norm_num)
  by_cases h : ∃ k, 3 ≤ c k
  · obtain ⟨k, hk⟩ := h
    have hk' : (3 : ℚ) ≤ c k := by exact_mod_cast hk
    calc (9 / 4 : ℚ) = min (3 / 4 * (c k : ℚ)) (9 / 4) := by
          rw [min_eq_right (by linarith)]
      _ ≤ _ := single_le_sum (fun k _ => hnn k) (mem_univ k)
  · push_neg at h
    have e : ∀ k, min (3 / 4 * (c k : ℚ)) (9 / 4) = 3 / 4 * (c k : ℚ) := fun k => by
      have : (c k : ℚ) ≤ 2 := by have := h k; exact_mod_cast (by omega : c k ≤ 2)
      rw [min_eq_left (by linarith)]
    simp only [e]
    rw [← mul_sum]
    have : (3 : ℚ) ≤ ∑ k, (c k : ℚ) := by exact_mod_cast hS
    linarith

theorem prop8_upper {K : ℕ} (hK : 3 ≤ K) :
    IsUpper (4 * K - 3) 3 K (1 - (9 / 4) / K ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  refine upper_of_deficits (by omega) (eta8 m) fun c hc hS => ?_
  have hCC : CC (4 * (m + 2) - 3) 3 (m + 2) = 3 := by
    unfold CC; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hCC] at hS
  have hS' : 3 ≤ ∑ k, c k := by exact_mod_cast hS
  exact (sum_min_ge c hS').trans (sum_le_sum fun k _ => eta8_y m (hc k))

/-- Proposition 8: for `K ≥ 3`, `v(4K - 3, 3, K) = 1 - 9/(4K²)`, with the strategies of the
paper played in random order. -/
theorem prop8 {K : ℕ} (hK : 3 ≤ K) : IsValue (4 * K - 3) 3 K (1 - 9 / (4 * K ^ 2)) := by
  have h := isValue_of (prop8_lower hK) (prop8_upper hK |> fun h => by
    rwa [show 4 * K - 3 = K * (3 + 1) - 3 by omega] at h)
  rw [show K * (3 + 1) - 3 = 4 * K - 3 by omega] at h
  convert h using 2
  ring

/-! ### Corollary 9 -/

/-- Corollary 9: for `K ≥ 3`, `ℓ = A - (K-1)(B+1) ≥ 1`, `B ≥ ℓ + 1` and `(ℓ, B) ≠ (1, 3)`,
`v(A, B, K) = 1 - (4/K²)(1 - v(B + ℓ + 1, B, 2))`. -/
theorem cor9 {A B K ℓ : ℕ} (hK : 3 ≤ K) (hℓ : (ℓ : ℤ) = ell A B K) (h1 : 1 ≤ ℓ)
    (hB : ℓ + 1 ≤ B) (hex : (ℓ, B) ≠ (1, 3)) :
    ∃ w, IsValue (B + ℓ + 1) B 2 w ∧ IsValue A B K (1 - 4 / K ^ 2 * (1 - w)) := by
  refine ⟨1 - D7 ℓ B / (2 : ℕ) ^ 2, ?_, ?_⟩
  · exact_mod_cast theorem7 (A := B + ℓ + 1) (K := 2) le_rfl
      (by unfold ell; push_cast; ring) h1 hB (by omega)
  · have := theorem7 (by omega) hℓ h1 hB (fun h => hex (by rw [h.2.1, h.2.2]))
    convert this using 2
    push_cast; ring

/-- The identity of Corollary 9 fails at `(ℓ, B) = (1, 3)`: `v(5, 3, 2) = 5/12`, and the
right-hand side `1 - 7/(3K²)` differs from the value `1 - 9/(4K²)`. -/
theorem cor9_fails {K : ℕ} (hK : 3 ≤ K) :
    IsValue 5 3 2 (5 / 12) ∧ IsValue (4 * K - 3) 3 K (1 - 9 / (4 * K ^ 2)) ∧
      1 - 4 / (K : ℚ) ^ 2 * (1 - 5 / 12) ≠ 1 - 9 / (4 * K ^ 2) := by
  refine ⟨?_, prop8 hK, ?_⟩
  · have := theorem7 (A := 5) (B := 3) (K := 2) (ℓ := 1) le_rfl (by unfold ell; norm_num)
      le_rfl (by norm_num) (by omega)
    convert this using 2
    unfold D7 DT; norm_num
  · have hK0 : (K : ℚ) ≠ 0 := by have : (3 : ℚ) ≤ K := by exact_mod_cast hK
                                 positivity
    intro h
    field_simp at h
    nlinarith [sq_nonneg (K : ℚ)]

/-! ### Section 16 -/

lemma D7_lt_four (ℓ B : ℕ) : D7 ℓ B < 4 := by
  unfold D7
  split_ifs
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · unfold DT
    set j : ℚ := ((B / (ℓ + 1) : ℕ) : ℚ)
    have hj : 0 ≤ j := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith

/-- The value in Section 16: `1 - D/K²` with `D = 9/4` (Proposition 8) or `D = D7 ℓ m`,
`ℓ = m + r + 1 - K`, `j = ⌊m/(ℓ+1)⌋`, `s = m mod (ℓ+1)`. -/
lemma sec16_value {A K m r : ℕ} (hK : 3 ≤ K) (hA : A = K * m + r)
    (hmr : K ≤ m + r) (hr : r + 2 ≤ K) :
    ∃ D : ℚ, D < 4 ∧ IsValue A m K (1 - D / K ^ 2) ∧
      ((m + r + 1 - K = 1 ∧ m = 3 ∧ D = 9 / 4) ∨
        (m % (m + r + 2 - K) < m + r + 1 - K ∧
          D = 4 * ((m / (m + r + 2 - K) : ℕ) : ℚ) / ((m / (m + r + 2 - K) : ℕ) + 1)) ∨
        (¬ m % (m + r + 2 - K) < m + r + 1 - K ∧ D = DT (m / (m + r + 2 - K)))) := by
  have hℓ : ((m + r + 1 - K : ℕ) : ℤ) = ell A m K := by
    unfold ell; subst hA
    push_cast [Nat.cast_sub (show K ≤ m + r + 1 by omega)]; ring
  have hl2 : m + r + 1 - K + 1 = m + r + 2 - K := by omega
  by_cases hex : m + r + 1 - K = 1 ∧ m = 3
  · refine ⟨9 / 4, by norm_num, ?_, Or.inl ⟨hex.1, hex.2, rfl⟩⟩
    obtain ⟨h1, rfl⟩ := hex
    have hA' : A = 4 * K - 3 := by omega
    subst hA'
    convert prop8 hK using 2; ring
  · have hv := theorem7 (by omega) hℓ (by omega) (by omega) (fun h => hex ⟨h.2.1, h.2.2⟩)
    refine ⟨D7 (m + r + 1 - K) m, D7_lt_four _ _, hv, Or.inr ?_⟩
    unfold D7; rw [hl2]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

/-- Section 16: for `K ≥ 3`, `B = m = ⌊A/K⌋`, `r = A - Km`, `m + r ≥ K` and `r ≤ K - 2`
(the hypotheses `ℓ ≥ 1`, `B ≥ ℓ + 1` of Theorem 7), the value is never `r/K²`, and it equals
`1 - (K - r)/K²` exactly when `r = K - 2`. -/
theorem sec16 {A K m r : ℕ} (hK : 3 ≤ K) (hA : A = K * m + r)
    (hmr : K ≤ m + r) (hr : r + 2 ≤ K) {v : ℚ} (hv : IsValue A m K v) :
    v ≠ r / K ^ 2 ∧ (v = 1 - ((K : ℚ) - r) / K ^ 2 ↔ r = K - 2) := by
  obtain ⟨D, hD4, hvD, hcase⟩ := sec16_value hK hA hmr hr
  rw [hv.unique hvD]
  have hKq : (3 : ℚ) ≤ K := by exact_mod_cast hK
  have hK2 : (0 : ℚ) < K ^ 2 := by positivity
  have hrq : (r : ℚ) + 2 ≤ K := by exact_mod_cast hr
  refine ⟨fun h => ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- `1 - D/K² > 1 - 4/K² ≥ (K-2)/K² ≥ r/K²`
    have e : (1 - D / K ^ 2) * K ^ 2 = (r / K ^ 2) * K ^ 2 := by rw [h]
    rw [sub_mul, div_mul_cancel₀ _ hK2.ne', div_mul_cancel₀ _ hK2.ne', one_mul] at e
    nlinarith
  · -- `D = K - r` forces `r = K - 2`
    have hDK : D = K - r := by
      have e : (1 - D / K ^ 2) * K ^ 2 = (1 - ((K : ℚ) - r) / K ^ 2) * K ^ 2 := by rw [h]
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hK2.ne', div_mul_cancel₀ _ hK2.ne'] at e
      linarith
    rcases hcase with ⟨-, -, h94⟩ | ⟨-, hD⟩ | ⟨-, hD⟩
    · -- `D = 9/4` is not an integer
      exfalso
      have : (4 : ℚ) * (K - r) = 9 := by rw [← hDK, h94]; norm_num
      have h' : 4 * ((K : ℤ) - r) = 9 := by exact_mod_cast this
      omega
    · set j := m / (m + r + 2 - K) with hj
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have e : 4 * (j : ℚ) = ((K : ℚ) - r) * (j + 1) := by
        rw [hD, div_eq_iff hj1] at hDK; linarith
      have e' : 4 * (j : ℤ) = ((K : ℤ) - r) * (j + 1) := by exact_mod_cast e
      have hKr : 2 ≤ (K : ℤ) - r := by omega
      rcases (by omega : (K : ℤ) - r = 2 ∨ (K : ℤ) - r = 3 ∨ 4 ≤ (K : ℤ) - r) with
        h2 | h3 | h4
      · omega
      · exfalso
        have hj3 : j = 3 := by rw [h3] at e'; omega
        -- `ℓ + 1 = m - 1` and `j = ⌊m/(m-1)⌋ = 3` is impossible for `m ≥ 3`
        have hm : 3 ≤ m := by omega
        have h3m : 3 * (m + r + 2 - K) ≤ m := by
          have := Nat.div_mul_le_self m (m + r + 2 - K); rw [← hj, hj3] at this; linarith
        omega
      · exfalso
        have : (0 : ℤ) ≤ j := by positivity
        nlinarith
    · exfalso
      set j := m / (m + r + 2 - K)
      -- `DT j = K - r` is impossible: `DT j < 4` and `DT j ≠ 2, 3`
      have e : (2 * j * (j + 2) + 2 * (j + 1) ^ 2 : ℚ) = ((K : ℚ) - r) * ((j + 1) * (j + 2)) := by
        rw [hD] at hDK; unfold DT at hDK
        field_simp at hDK; linarith
      have e' : (2 * j * (j + 2) + 2 * (j + 1) ^ 2 : ℤ) = ((K : ℤ) - r) * ((j + 1) * (j + 2)) := by
        exact_mod_cast e
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hKr : 2 ≤ (K : ℤ) - r := by omega
      rcases (by omega : (K : ℤ) - r = 2 ∨ (K : ℤ) - r = 3 ∨ 4 ≤ (K : ℤ) - r) with h2 | h3 | h4
      · rw [h2] at e'
        rcases (by omega : (j : ℤ) = 0 ∨ 1 ≤ (j : ℤ)) with hj | hj
        · rw [hj] at e'; norm_num at e'
        · nlinarith
      · rw [h3] at e'
        have : (j : ℤ) ^ 2 - j - 4 = 0 := by nlinarith
        rcases (by omega : (j : ℤ) ≤ 2 ∨ 3 ≤ (j : ℤ)) with hj | hj
        · interval_cases (j : ℤ) <;> omega
        · nlinarith
      · nlinarith
  · -- `r = K - 2`: `ℓ = m - 1`, `j = 1`, `s = 0 < ℓ`, `D = 2`
    have hm : 2 ≤ m := by clear hv hvD hA; omega
    have hl : m + r + 2 - K = m := by clear hv hvD hA; omega
    rcases hcase with ⟨h1, h3, -⟩ | ⟨-, hD⟩ | ⟨hs, -⟩
    · exfalso; clear hv hvD hA; omega
    · rw [hl, Nat.div_self (by omega)] at hD
      rw [hD, h]; push_cast [show 2 ≤ K by omega]; ring
    · exfalso
      rw [hl, Nat.mod_self] at hs
      omega

/-- The smallest example of Section 16 with `r ≤ K - 3`: `v(9, 3, 3) = 3/4` (Proposition 8),
while `r/K² = 0` and `1 - (K - r)/K² = 2/3`. -/
theorem value_9_3 : IsValue 9 3 3 (3 / 4) := by
  have := prop8 (K := 3) le_rfl
  norm_num at this
  exact this

end Blotto
