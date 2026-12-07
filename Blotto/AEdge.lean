import Blotto.ABaseOdd

/-!
# Item B5b, part 4: the strategies of A at the edges for odd `B` (Sections 12.3, 12.4,
Lemmas 18 to 20)

`B = 2N - 1`.
-/

namespace Blotto

open Finset DStrat

/-! ### The target `M^{α,β}` -/

/-- `M^{α,β}`: `α - β` at odd `v ≥ 3`, `α - 2β` at `1`, `β` at even `v ≤ B - 1`. -/
def Mab (N : ℕ) (α β : ℚ) (v : ℕ) : ℚ :=
  if v = 0 ∨ 2 * N - 1 < v then 0 else if v = 1 then α - 2 * β
  else if v % 2 = 1 then α - β else β

lemma Phi_Mab {N : ℕ} (hN : 2 ≤ N) (α β : ℚ) {t : ℕ} (ht : t ≤ 2 * N - 1) :
    Phi (2 * N - 1) (Mab N α β) t =
      α * t - β * ((if 1 ≤ t then 1 else 0) + (if t = 2 * N - 1 then 1 else 0)) := by
  induction t with
  | zero => rw [Phi_zero]; simp; omega
  | succ t ih =>
    have hz : ∀ v, v ∉ Icc 1 (2 * N - 1) → Mab N α β v = 0 := fun v hv => by
      simp only [mem_Icc] at hv; unfold Mab; rw [ite_T (by omega)]
    have hs := Phi_step (Mab N α β) hz (x := t + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    rw [show Phi (2 * N - 1) (Mab N α β) (t + 1) = Phi (2 * N - 1) (Mab N α β) t +
      (Mab N α β (2 * N - 1 + 1 - (t + 1)) + Mab N α β (2 * N - 1 + 2 - (t + 1))) by linarith,
      ih (by omega)]
    unfold Mab
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring
    · rcases Nat.even_or_odd' t with ⟨p, rfl | rfl⟩
      · by_cases hB : 2 * p + 1 = 2 * N - 1
        · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring
        · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring
      · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring

/-- The shortfall of `M^{α,β}` is superadditive for `β ≥ 0`. -/
lemma Phi_Mab_sup {N : ℕ} (hN : 2 ≤ N) (α : ℚ) {β : ℚ} (hβ : 0 ≤ β) {t₁ t₂ : ℕ} (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) (h12 : t₁ + t₂ ≤ 2 * N - 1) :
    Phi (2 * N - 1) (Mab N α β) t₁ + Phi (2 * N - 1) (Mab N α β) t₂ ≤
      Phi (2 * N - 1) (Mab N α β) (t₁ + t₂) := by
  rw [Phi_Mab hN α β (by omega), Phi_Mab hN α β (by omega), Phi_Mab hN α β h12]
  simp (disch := omega) only [ite_T, ite_F]
  push_cast
  split_ifs <;> nlinarith

/-! ### Lemma 18: upper edge, three parts, `C = 2N + 2g`, `1 ≤ g`, `2g + 1 ≤ N`

Components are indexed by `i < g - 1`: `Uc i` is `{2a - 1} + U(C - 2a + 1)` with `a = i + 2`,
`Vc i` is `{2a} + U_oo(C - 2a)` with `a = i + 1`. -/

section L18

variable (N g : ℕ)

def D18 : ℚ := N * ((N : ℚ) ^ 2 - 1) * ((N : ℚ) - g)
def uu18 (i : ℕ) : ℚ :=
  2 * ((N : ℚ) - g + i + 1) * ((N : ℚ) ^ 2 - 2 * (i + 1) * N + g - 2 * i - 3) / D18 N g
def pu18 (i : ℕ) : ℚ := 2 * ((N : ℚ) ^ 2 - 2 * (i + 1) * N + g - 2 * i - 3) / D18 N g
def vv18 (i : ℕ) : ℚ := 2 * (((g : ℚ) - i - 1) * N - i - 1) * ((N : ℚ) - g + i + 1) / D18 N g
def pv18 (i : ℕ) : ℚ := 4 * (((g : ℚ) - i - 1) * N - i - 1) / D18 N g
def q18 : ℚ := ((N : ℚ) + 1 - 2 * g) / (N + 1)
def u18 : ℚ := 2 * ((N : ℚ) + 1 - g) / (N * (N + 1))

def Uc18 (i : ℕ) : DStrat :=
  addPart (2 * i + 3) (pairAP (2 * N + 2 * g - 2 * i - 3) (2 * (g - i - 1)) 1 (2 * (N - g + i + 1))
    (by omega))
def Vc18 (i : ℕ) : DStrat :=
  addPart (2 * i + 2) (pairAP (2 * N + 2 * g - 2 * i - 2) (2 * (g - i) - 1) 2 (N - g + i + 1)
    (by omega))

def L18 (hgN : g < N) : List (DStrat × ℚ) :=
  (pairAP (2 * N + 2 * g) (2 * g + 1) 2 (N - g) (by omega), q18 N g) ::
  (addPart 1 (pairAP (2 * N + 2 * g - 1) (2 * g) 1 (2 * (N - g)) (by omega)), u18 N g) ::
  ((List.range (g - 1)).map fun i => (Uc18 N g i, uu18 N g i)) ++
  ((List.range (g - 1)).map fun i => (Vc18 N g i, vv18 N g i))

variable {N g} (h1 : 1 ≤ g) (h2 : 2 * g + 1 ≤ N)
include h1 h2

lemma D18_pos : 0 < D18 N g := by
  have : (2 * g + 1 : ℚ) ≤ N := by exact_mod_cast h2
  have : (1 : ℚ) ≤ g := by exact_mod_cast h1
  have h3 : (0 : ℚ) < (N : ℚ) - g := by linarith
  have h4 : (0 : ℚ) < (N : ℚ) ^ 2 - 1 := by nlinarith
  have h5 : (0 : ℚ) < N := by linarith
  unfold D18; positivity

lemma L18_nonneg : ∀ e ∈ L18 N g (by omega), 0 ≤ e.2 := by
  have hD := D18_pos h1 h2
  have hN : (2 * g + 1 : ℚ) ≤ N := by exact_mod_cast h2
  have hg : (1 : ℚ) ≤ g := by exact_mod_cast h1
  intro e he
  simp only [L18, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · unfold q18
    have : (0 : ℚ) ≤ (N : ℚ) + 1 - 2 * g := by linarith
    positivity
  · unfold u18
    have : (0 : ℚ) ≤ (N : ℚ) + 1 - g := by linarith
    have : (0 : ℚ) < N := by linarith
    positivity
  · have hi' : (i : ℚ) + 2 ≤ g := by exact_mod_cast (by omega : i + 2 ≤ g)
    have hi0 : (0 : ℚ) ≤ i := by positivity
    unfold uu18
    have : 0 ≤ (N : ℚ) - g + i + 1 := by linarith
    have : 0 ≤ (N : ℚ) ^ 2 - 2 * (i + 1) * N + g - 2 * i - 3 := by nlinarith
    positivity
  · have hi' : (i : ℚ) + 2 ≤ g := by exact_mod_cast (by omega : i + 2 ≤ g)
    have hi0 : (0 : ℚ) ≤ i := by positivity
    unfold vv18
    have : 0 ≤ (N : ℚ) - g + i + 1 := by linarith
    have : 0 ≤ ((g : ℚ) - i - 1) * N - i - 1 := by nlinarith
    positivity

lemma L18_total : ((L18 N g (by omega)).map Prod.snd).sum = 1 := by
  have hD := D18_pos h1 h2
  simp only [L18, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
    Function.comp_def, list_range_sum]
  have ea : ∀ i ∈ range (g - 1), uu18 N g i = 2 / D18 N g *
      (((N : ℚ) - g + 1) + 1 * i) * (((N : ℚ) ^ 2 - 2 * N + g - 3) + (-2 * N - 2) * i) :=
    fun i _ => by unfold uu18; ring
  have eb : ∀ i ∈ range (g - 1), vv18 N g i = 2 / D18 N g *
      ((((g : ℚ) - 1) * N - 1) + (-N - 1) * i) * (((N : ℚ) - g + 1) + 1 * i) :=
    fun i _ => by unfold vv18; ring
  rw [sum_congr rfl ea, sum_congr rfl eb]
  simp only [mul_assoc]
  rw [← mul_sum, ← mul_sum, sum_prod_lin, sum_prod_lin, Nat.cast_sub h1]
  have hN : (2 * g + 1 : ℚ) ≤ N := by exact_mod_cast h2
  have hg : (1 : ℚ) ≤ g := by exact_mod_cast h1
  have h3 : (N : ℚ) - g ≠ 0 := by linarith
  have h4 : (N : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : (N : ℚ) ≠ 0 := by linarith
  have h6 : (N : ℚ) + 1 ≠ 0 := by linarith
  unfold q18 u18 D18
  field_simp
  ring

lemma Uc18_M {i v : ℕ} (hi : i < g - 1) (hv' : v ≤ 2 * N - 1) :
    uu18 N g i * (Uc18 N g i).M v = (if g - 1 - v / 2 ≤ i then pu18 N g i else 0) +
      (if i = v / 2 - 1 ∧ v % 2 = 1 ∧ 3 ≤ v then uu18 N g i else 0) := by
  have hD := D18_pos h1 h2
  have hc : ((2 * (N - g + i + 1) : ℕ) : ℚ) = 2 * ((N : ℚ) - g + i + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (N : ℚ) - g + i + 1 := by
    have : (0 : ℚ) < ((2 * (N - g + i + 1) : ℕ) : ℚ) := by positivity
    rw [hc] at this; linarith
  rw [Uc18, M_addPart, M_pair1 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | simp | (unfold uu18 pu18; field_simp)
  · split_ifs <;> first | omega | simp

lemma Vc18_M {i v : ℕ} (hi : i < g - 1) (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    vv18 N g i * (Vc18 N g i).M v = (if v % 2 = 1 ∧ g - (v + 1) / 2 ≤ i then pv18 N g i else 0) +
      (if i = v / 2 - 1 ∧ v % 2 = 0 then vv18 N g i else 0) := by
  have hD := D18_pos h1 h2
  have hc : ((N - g + i + 1 : ℕ) : ℚ) = (N : ℚ) - g + i + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (N : ℚ) - g + i + 1 := by rw [← hc]; positivity
  rw [Vc18, M_addPart, M_pair2 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | simp | (unfold vv18 pv18; field_simp; ring)
  · split_ifs <;> first | omega | simp

lemma U118_M {v : ℕ} (hv' : v ≤ 2 * N - 1) :
    u18 N g * (addPart 1 (pairAP (2 * N + 2 * g - 1) (2 * g) 1 (2 * (N - g)) (by omega))).M v =
      (if 2 * g ≤ v then u18 N g / ((N : ℚ) - g) else 0) + (if v = 1 then u18 N g else 0) := by
  have hc : ((2 * (N - g) : ℕ) : ℚ) = 2 * ((N : ℚ) - g) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hp : (0 : ℚ) < (N : ℚ) - g := by
    have : (0 : ℚ) < ((2 * (N - g) : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * (N - g))
    rw [hc] at this; linarith
  rw [M_addPart, M_pair1 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | simp | field_simp
  · split_ifs <;> first | omega | simp

lemma U018_M {v : ℕ} (hv' : v ≤ 2 * N - 1) :
    q18 N g * (pairAP (2 * N + 2 * g) (2 * g + 1) 2 (N - g) (by omega)).M v =
      if 2 * g + 1 ≤ v ∧ v % 2 = 1 then 2 * q18 N g / ((N : ℚ) - g) else 0 := by
  have hc : ((N - g : ℕ) : ℚ) = (N : ℚ) - g := Nat.cast_sub (by omega)
  have hp : (0 : ℚ) < (N : ℚ) - g := by rw [← hc]; exact_mod_cast (by omega : 0 < N - g)
  rw [M_pair2 _ _ _ _ (by omega), hc]
  split_ifs <;> first | omega | simp | field_simp

lemma M18 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    (mix (L18 N g (by omega)) (L18_nonneg h1 h2) (L18_total h1 h2)).M v =
      Mab N ((2 * N + 2 * g - 2 : ℚ) / (N * ((N : ℚ) - 1))) (2 * g / ((N : ℚ) ^ 2 - 1)) v := by
  have hD := D18_pos h1 h2
  have hN : (2 * g + 1 : ℚ) ≤ N := by exact_mod_cast h2
  have hg : (1 : ℚ) ≤ g := by exact_mod_cast h1
  have h3 : (N : ℚ) - g ≠ 0 := by linarith
  have h4 : (N : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : (N : ℚ) ≠ 0 := by linarith
  have h6 : (N : ℚ) + 1 ≠ 0 := by linarith
  have h7 : (N : ℚ) - 1 ≠ 0 := by linarith
  rw [M_mix]
  simp only [L18, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
    Function.comp_def, list_range_sum]
  rw [U018_M h1 h2 hv', U118_M h1 h2 hv',
    sum_congr rfl (fun i hi => Uc18_M h1 h2 (mem_range.1 hi) hv'),
    sum_congr rfl (fun i hi => Vc18_M h1 h2 (mem_range.1 hi) hv hv'),
    sum_add_distrib, sum_add_distrib]
  have ea : ∀ i, pu18 N g i = 2 * ((N : ℚ) ^ 2 - 2 * N + g - 3) / D18 N g +
      (2 * (-2 * N - 2) / D18 N g) * i := fun i => by unfold pu18; ring
  have eb : ∀ i, pv18 N g i = 4 * (((g : ℚ) - 1) * N - 1) / D18 N g +
      (4 * (-N - 1) / D18 N g) * i := fun i => by unfold pv18; ring
  unfold Mab
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(v = 0 ∨ 2 * N - 1 < v) by omega))]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · have e0 : (2 * x) % 2 = 0 := by omega
    have e1 : 2 * x / 2 = x := by omega
    have e2 : (2 * x + 1) / 2 = x := by omega
    simp only [e0, e1, e2, and_true, and_false, false_and, zero_ne_one, ite_false,
      sum_const_zero, add_zero, zero_add]
    rw [sum_range_ite_ge, sum_range_ite_eq']
    rcases Nat.lt_or_ge x g with hx | hx
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, g = y + 1 + 1 + k := ⟨g - (y + 2), by omega⟩
      rw [show y + 1 + 1 + k - 1 - (y + 1) = k by omega,
        show y + 1 + 1 + k - 1 - k = y + 1 by omega, show y + 1 - 1 = y by omega,
        sum_shift_lin _ _ _ _ _ ea]
      simp (disch := omega) only [ite_T, ite_F, add_zero, zero_add]
      have h8 : (N : ℚ) - (y + 1 + 1 + k) ≠ 0 := by push_cast at h3; exact h3
      unfold vv18 D18; push_cast; field_simp; ring
    · rw [show g - 1 - x = 0 by omega, Nat.sub_zero, sum_shift_lin _ _ _ _ _ ea]
      simp (disch := omega) only [ite_T, ite_F, add_zero]
      rw [Nat.cast_sub h1]
      unfold u18 D18; push_cast; field_simp; ring
  · have e0 : (2 * x + 1) % 2 = 1 := by omega
    have e1 : (2 * x + 1) / 2 = x := by omega
    have e2 : (2 * x + 1 + 1) / 2 = x + 1 := by omega
    simp only [e0, e1, e2, true_and, and_true, and_false, one_ne_zero, ite_false,
      sum_const_zero, add_zero]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [sum_eq_zero (fun i hi => by simp only [mem_range] at hi; rw [ite_F (by omega)]),
        sum_eq_zero (fun i hi => by simp only [mem_range] at hi; rw [ite_F (by omega)]),
        sum_eq_zero (fun i hi => by simp only [mem_range] at hi; rw [ite_F (by omega)])]
      simp (disch := omega) only [ite_F, add_zero, zero_add, ite_true]
      unfold u18; field_simp; ring
    have h3x : 3 ≤ 2 * x + 1 := by omega
    simp only [h3x, and_true]
    rw [sum_range_ite_ge, sum_range_ite_eq', sum_range_ite_ge]
    rcases Nat.lt_or_ge x g with hx | hx
    · obtain ⟨k, rfl⟩ : ∃ k, g = x + 1 + k := ⟨g - (x + 1), by omega⟩
      rw [show x + 1 + k - 1 - x = k by omega, show x + 1 + k - (x + 1) = k by omega,
        show x + 1 + k - 1 - k = x by omega, sum_shift_lin _ _ _ _ _ ea,
        sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero, zero_add]
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [show y + 1 - 1 = y by omega]
      have h8 : (N : ℚ) - (y + 1 + 1 + k) ≠ 0 := by push_cast at h3; exact h3
      unfold uu18 D18; push_cast; field_simp; ring
    · rw [show g - 1 - x = 0 by omega, show g - (x + 1) = 0 by omega, Nat.sub_zero,
        sum_shift_lin _ _ _ _ _ ea, sum_shift_lin _ _ _ _ _ eb]
      simp (disch := omega) only [ite_T, ite_F, add_zero]
      rw [Nat.cast_sub h1]
      unfold u18 q18 D18; push_cast; field_simp; ring

end L18

/-- Lemma 18: for `C = 2N + 2g`, `1 ≤ g`, `2g + 1 ≤ N`, a strategy with at most three deficits
and marginal `M^{α,β}`, `α = (C - 2)/(N(N - 1))`, `β = 2g/(N² - 1)`. -/
theorem IV_three {N g : ℕ} (h1 : 1 ≤ g) (h2 : 2 * g + 1 ≤ N) :
    ∃ X : DStrat, X.Sums (2 * N + 2 * g) ∧ X.Len 3 ∧ X.Le (2 * N - 1) ∧ ∀ t,
      Phi (2 * N - 1) X.M t = Phi (2 * N - 1)
        (Mab N ((2 * N + 2 * g - 2 : ℚ) / (N * ((N : ℚ) - 1))) (2 * g / ((N : ℚ) ^ 2 - 1))) t := by
  refine ⟨mix (L18 N g (by omega)) (L18_nonneg h1 h2) (L18_total h1 h2), ?_, ?_, ?_,
    fun t => Phi_congr (fun v hv hv' => M18 h1 h2 hv hv') t⟩
  · refine mix_Sums fun e he => ?_
    simp only [L18, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact pairAP_Sums (hm := by omega) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L18, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact (pairAP_Len (hm := by omega)).mono (by omega)
    · exact addPart_Len pairAP_Len
    · exact addPart_Len pairAP_Len
    · exact addPart_Len pairAP_Len
  · refine mix_Le fun e he => ?_
    simp only [L18, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (rfl | rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact pairAP_Le (hm := by omega) (by omega) (by omega)
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))

/-! ### Lemma 19: upper edge, four parts, `C = 3N + h`, `N = h + 1 + 2m`, `1 ≤ h` -/

lemma sum_range_ite_lt (n s : ℕ) (hs : s ≤ n) (f : ℕ → ℚ) :
    ∑ i ∈ range n, (if i < s then f i else 0) = ∑ i ∈ range s, f i := by
  rw [← sum_filter]
  congr 1; ext i; simp; omega

section L19

variable (h m : ℕ)

/-- `N(N+1)(N+h-1)` with `N = h + 1 + 2m`. -/
def E19 : ℚ := ((h + 1 + 2 * m : ℕ) : ℚ) * ((h + 1 + 2 * m : ℕ) + 1) * ((h + 1 + 2 * m : ℕ) + h - 1)
def ze19 (j : ℕ) : ℚ := 4 * (((h + 1 + 2 * m : ℕ) : ℚ) - j) * ((h : ℚ) + 3 * j) / E19 h m
def pz19 (j : ℕ) : ℚ := 8 * ((h : ℚ) + 3 * j) / E19 h m

/-- `{N + h + 2j} + U_oo(2N - 2j)`; the pair has `N - j = (m - j) + h + 1 + m` values. -/
def Z19 (j : ℕ) : DStrat :=
  addPart (2 * h + 1 + 2 * m + 2 * j)
    (pairAP (2 * ((m - j) + h + 1 + m)) 1 2 ((m - j) + h + 1 + m) (by omega))

/-- `U_oo(N + h - 1) ⊕ U(2N + 1)`. -/
def W19 (h1 : 1 ≤ h) : DStrat :=
  oplus (pairAP (2 * h + 2 * m) 1 2 (h + m) (by omega))
    (pairAP (2 * (h + 1 + 2 * m) + 1) 2 1 (2 * (h + 1 + 2 * m) - 2) (by omega))

def L19 (h1 : 1 ≤ h) : List (DStrat × ℚ) :=
  (W19 h m h1, (h : ℚ) / ((h + 1 + 2 * m : ℕ) + 1)) ::
  (List.range (m + 1)).map fun j => (Z19 h m j, ze19 h m j)

variable {h m} (h1 : 1 ≤ h)
include h1

lemma E19_pos : 0 < E19 h m := by
  have : (1 : ℚ) ≤ h := by exact_mod_cast h1
  unfold E19; push_cast
  have : (0 : ℚ) ≤ m := by positivity
  have : (0 : ℚ) < (h : ℚ) + 1 + 2 * m + h - 1 := by linarith
  positivity

lemma L19_nonneg : ∀ e ∈ L19 h m h1, 0 ≤ e.2 := by
  have hE := E19_pos (m := m) h1
  intro e he
  simp only [L19, List.mem_cons, List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨j, hj, rfl⟩
  · positivity
  · have : (j : ℚ) ≤ ((h + 1 + 2 * m : ℕ) : ℚ) := by exact_mod_cast (by omega : j ≤ h + 1 + 2 * m)
    unfold ze19
    have : (0 : ℚ) ≤ ((h + 1 + 2 * m : ℕ) : ℚ) - j := by linarith
    positivity

lemma L19_total : ((L19 h m h1).map Prod.snd).sum = 1 := by
  have hE := E19_pos (m := m) h1
  simp only [L19, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, list_range_sum]
  have e : ∀ j ∈ range (m + 1), ze19 h m j = 4 / E19 h m *
      ((((h + 1 + 2 * m : ℕ) : ℚ) + (-1) * j) * ((h : ℚ) + 3 * j)) := fun j _ => by
    unfold ze19; ring
  rw [sum_congr rfl e, ← mul_sum, sum_prod_lin]
  have : (1 : ℚ) ≤ h := by exact_mod_cast h1
  have : (0 : ℚ) ≤ m := by positivity
  have h3 : (h : ℚ) + 1 + 2 * m + h - 1 ≠ 0 := by linarith
  have h4 : (h : ℚ) + 1 + 2 * m ≠ 0 := by linarith
  have h5 : (h : ℚ) + 1 + 2 * m + 1 ≠ 0 := by linarith
  unfold E19
  push_cast
  field_simp
  ring

lemma W19_M {v : ℕ} (hv' : v ≤ 2 * (h + 1 + 2 * m) - 1) :
    (h : ℚ) / ((h + 1 + 2 * m : ℕ) + 1) * (W19 h m h1).M v =
      (if v % 2 = 1 ∧ v ≤ 2 * h + 2 * m - 1 then
        (4 : ℚ) * h / (((h + 1 + 2 * m : ℕ) + 1) * (2 * h + 2 * m))
        else 0) +
      (if 2 ≤ v then (h : ℚ) / (((h + 1 + 2 * m : ℕ) : ℚ) ^ 2 - 1) else 0) := by
  have : (1 : ℚ) ≤ h := by exact_mod_cast h1
  have : (0 : ℚ) ≤ m := by positivity
  rw [W19, M_oplus, M_pair2 _ _ _ _ (by omega), M_pair1 _ _ _ _ (by omega), mul_add]
  have h3 : (h : ℚ) + m ≠ 0 := by linarith
  have h4 : (h : ℚ) + 1 + 2 * m + 1 ≠ 0 := by linarith
  have h5 : (h : ℚ) + 2 * m ≠ 0 := by linarith
  have h6 : ((h : ℚ) + 1 + 2 * m) ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : ((2 * (h + 1 + 2 * m) - 2 : ℕ) : ℚ) = 2 * ((h : ℚ) + 2 * m) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc]
  congr 1
  · split_ifs <;> first | omega | (simp only [mul_zero]) | (push_cast; field_simp; ring)
  · split_ifs <;> first | omega | (simp only [mul_zero]) | (push_cast; field_simp; ring)

lemma Z19_M {j v : ℕ} (hj : j ≤ m) (_hv' : v ≤ 2 * (h + 1 + 2 * m) - 1) :
    ze19 h m j * (Z19 h m j).M v =
      (if v % 2 = 1 ∧ j < h + 1 + 2 * m - v / 2 then pz19 h m j else 0) +
      (if j = (v - (2 * h + 1 + 2 * m)) / 2 ∧ v % 2 = 1 ∧ 2 * h + 1 + 2 * m ≤ v then ze19 h m j
        else 0) := by
  have hE := E19_pos (m := m) h1
  have hc : (((m - j) + h + 1 + m : ℕ) : ℚ) = ((h + 1 + 2 * m : ℕ) : ℚ) - j := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hj]; push_cast; ring
  have hp : (0 : ℚ) < ((h + 1 + 2 * m : ℕ) : ℚ) - j := by rw [← hc]; positivity
  rw [Z19, M_addPart, M_pair2 _ _ _ _ (by omega), mul_add, hc]
  congr 1
  · split_ifs <;> first | omega | (simp only [mul_zero]) |
      (unfold ze19 pz19; field_simp; ring)
  · split_ifs <;> first | omega | (simp only [mul_zero, mul_one])

lemma M19 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * (h + 1 + 2 * m) - 1) :
    (mix (L19 h m h1) (L19_nonneg h1) (L19_total h1)).M v =
      Mab (h + 1 + 2 * m)
        ((3 * (h + 1 + 2 * m : ℕ) + h - 3 : ℚ) /
          (((h + 1 + 2 * m : ℕ) : ℚ) * ((h + 1 + 2 * m : ℕ) - 1)))
        ((h : ℚ) / (((h + 1 + 2 * m : ℕ) : ℚ) ^ 2 - 1)) v := by
  have hE := E19_pos (m := m) h1
  have hh : (1 : ℚ) ≤ h := by exact_mod_cast h1
  have hm : (0 : ℚ) ≤ m := by positivity
  have h3 : (h : ℚ) + m ≠ 0 := by linarith
  have h4 : (h : ℚ) + 1 + 2 * m + 1 ≠ 0 := by linarith
  have h5 : (h : ℚ) + 2 * m ≠ 0 := by linarith
  have h6 : ((h : ℚ) + 1 + 2 * m) ^ 2 - 1 ≠ 0 := by nlinarith
  have h7 : (h : ℚ) + 1 + 2 * m ≠ 0 := by linarith
  have h8 : (h : ℚ) + 1 + 2 * m + h - 1 ≠ 0 := by linarith
  have h9 : (h : ℚ) + 1 + 2 * m - 1 ≠ 0 := by linarith
  rw [M_mix]
  simp only [L19, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, list_range_sum]
  rw [W19_M h1 hv', sum_congr rfl (fun j hj => Z19_M h1 (by simp at hj; omega) hv'),
    sum_add_distrib]
  have ez : ∀ j, pz19 h m j = 8 * h / E19 h m + 24 / E19 h m * j :=
    fun j => by unfold pz19; ring
  unfold Mab
  rw [ite_eq_right_of_eq_false _ _
    (eq_false (show ¬(v = 0 ∨ 2 * (h + 1 + 2 * m) - 1 < v) by omega))]
  rcases Nat.even_or_odd' v with ⟨x, rfl | rfl⟩
  · have e0 : (2 * x) % 2 = 0 := by omega
    simp only [e0, zero_ne_one, false_and, and_false, ite_false, sum_const_zero, add_zero,
      zero_add]
    simp (disch := omega) only [ite_T, ite_F]
  · have e0 : (2 * x + 1) % 2 = 1 := by omega
    have e1 : (2 * x + 1) / 2 = x := by omega
    simp only [e0, e1, true_and]
    rcases Nat.lt_or_ge x (h + m) with hx | hx
    · have ep : ∑ j ∈ range (m + 1), (if j < h + 1 + 2 * m - x then pz19 h m j else 0) =
          ∑ j ∈ range (m + 1), pz19 h m j :=
        sum_congr rfl (fun j hj => by simp only [mem_range] at hj; rw [ite_T (by omega)])
      have eq : ∑ j ∈ range (m + 1), (if j = (2 * x + 1 - (2 * h + 1 + 2 * m)) / 2 ∧
          2 * h + 1 + 2 * m ≤ 2 * x + 1 then ze19 h m j else 0) = 0 :=
        sum_eq_zero (fun j hj => by rw [ite_F (by omega)])
      rw [ep, eq, sum_congr rfl (fun j _ => ez j), sum_lin]
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · simp (disch := omega) only [ite_T, ite_F]
        unfold E19; push_cast
        field_simp; ring
      · simp (disch := omega) only [ite_T, ite_F]
        unfold E19; push_cast; field_simp; ring
    · obtain ⟨k, rfl⟩ : ∃ k, x = h + m + k := ⟨x - (h + m), by omega⟩
      rw [sum_range_ite_lt _ _ (by omega),
        show (2 * (h + m + k) + 1 - (2 * h + 1 + 2 * m)) / 2 = k by omega,
        show h + 1 + 2 * m - (h + m + k) = m - k + 1 by omega]
      simp only [show 2 * h + 1 + 2 * m ≤ 2 * (h + m + k) + 1 by omega, and_true]
      rw [sum_range_ite_eq', sum_congr rfl (fun j _ => ez j), sum_lin]
      simp (disch := omega) only [ite_T, ite_F]
      obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
      rw [show k + r - k = r by omega]
      push_cast at h3 h4 h5 h6 h7 h8 h9
      unfold ze19 E19; push_cast; field_simp; ring

end L19

/-- Lemma 19: for `N = h + 1 + 2m`, `1 ≤ h`, and `C = 3N + h`, a strategy with at most four
deficits and marginal `M^{α,β}`, `α = (C - 3)/(N(N - 1))`, `β = h/(N² - 1)`. -/
theorem IV_four {h m : ℕ} (h1 : 1 ≤ h) :
    ∃ X : DStrat, X.Sums (3 * (h + 1 + 2 * m) + h) ∧ X.Len 4 ∧ X.Le (2 * (h + 1 + 2 * m) - 1) ∧
      ∀ t, Phi (2 * (h + 1 + 2 * m) - 1) X.M t = Phi (2 * (h + 1 + 2 * m) - 1)
        (Mab (h + 1 + 2 * m)
          ((3 * (h + 1 + 2 * m : ℕ) + h - 3 : ℚ) /
            (((h + 1 + 2 * m : ℕ) : ℚ) * ((h + 1 + 2 * m : ℕ) - 1)))
          ((h : ℚ) / (((h + 1 + 2 * m : ℕ) : ℚ) ^ 2 - 1))) t := by
  refine ⟨mix (L19 h m h1) (L19_nonneg h1) (L19_total h1), ?_, ?_, ?_,
    fun t => Phi_congr (fun v hv hv' => M19 h1 hv hv') t⟩
  · refine mix_Sums fun e he => ?_
    simp only [L19, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨j, hj, rfl⟩
    · exact (oplus_Sums (pairAP_Sums (by omega)) (pairAP_Sums (by omega))).congr (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L19, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨j, hj, rfl⟩
    · exact oplus_Len pairAP_Len pairAP_Len
    · exact (addPart_Len pairAP_Len).mono (by omega)
  · refine mix_Le fun e he => ?_
    simp only [L19, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨j, hj, rfl⟩
    · exact oplus_Le (pairAP_Le (by omega) (by omega)) (pairAP_Le (by omega) (by omega))
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))

/-! ### Lemma 20: lower edge, `C = B + 2` and `C = B + 4` -/

/-- Lemma 20(a): `U(B + 2)` has marginal `M^{α,β}` with `α = 2/(N-1)`, `β = 1/(N-1)`. -/
theorem III_a {N : ℕ} (hN : 2 ≤ N) :
    ∃ X : DStrat, X.Sums (2 * N + 1) ∧ X.Len 2 ∧ X.Le (2 * N - 1) ∧ ∀ t,
      Phi (2 * N - 1) X.M t =
        Phi (2 * N - 1) (Mab N (2 / ((N : ℚ) - 1)) (1 / ((N : ℚ) - 1))) t := by
  refine ⟨pairAP (2 * N + 1) 2 1 (2 * N - 2) (by omega), pairAP_Sums (by omega), pairAP_Len,
    pairAP_Le (by omega) (by omega), fun t => Phi_congr (fun v hv hv' => ?_) t⟩
  have hc : ((2 * N - 2 : ℕ) : ℚ) = 2 * ((N : ℚ) - 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : (N : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  rw [M_pair1 _ _ _ _ (by omega), hc]
  unfold Mab
  split_ifs <;> first | omega | (field_simp; ring) | field_simp

/-- The marginal of Lemma 20(b): `a + w` at `1`, `0` at `2`, `a` at odd `v ≥ 3`, `w` at even
`v ≥ 4`. -/
def Mlow (N : ℕ) (a w : ℚ) (v : ℕ) : ℚ :=
  if v = 0 ∨ 2 * N - 1 < v then 0 else if v = 1 then a + w else if v = 2 then 0
  else if v % 2 = 1 then a else w

lemma Phi_Mlow {N : ℕ} (hN : 3 ≤ N) (a w : ℚ) {t : ℕ} (ht : t ≤ 2 * N - 1) :
    Phi (2 * N - 1) (Mlow N a w) t = a * t + w * (if 1 ≤ t then (t : ℚ) - 1 -
      (if t = 2 * N - 2 then 1 else 0) - (if t = 2 * N - 1 then 1 else 0) else 0) := by
  induction t with
  | zero => rw [Phi_zero]; simp
  | succ t ih =>
    have hz : ∀ v, v ∉ Icc 1 (2 * N - 1) → Mlow N a w v = 0 := fun v hv => by
      simp only [mem_Icc] at hv; unfold Mlow; rw [ite_T (by omega)]
    have hs := Phi_step (Mlow N a w) hz (x := t + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    rw [show Phi (2 * N - 1) (Mlow N a w) (t + 1) = Phi (2 * N - 1) (Mlow N a w) t +
      (Mlow N a w (2 * N - 1 + 1 - (t + 1)) + Mlow N a w (2 * N - 1 + 2 - (t + 1))) by linarith,
      ih (by omega)]
    unfold Mlow
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring
    · rcases Nat.even_or_odd' t with ⟨p, rfl | rfl⟩
      · by_cases hB : 2 * p = 2 * N - 2
        · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring
        · by_cases hB' : 2 * p = 2 * N - 3
          · omega
          · simp (disch := omega) only [ite_T, ite_F]
            push_cast; ring
      · by_cases hB : 2 * p + 1 = 2 * N - 3
        · simp (disch := omega) only [ite_T, ite_F]
          push_cast; ring
        · simp (disch := omega) only [ite_T, ite_F]; push_cast; ring

lemma Phi_Mlow_sup {N : ℕ} (hN : 3 ≤ N) (a : ℚ) {w : ℚ} (hw : 0 ≤ w) {t₁ t₂ : ℕ} (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) (h12 : t₁ + t₂ ≤ 2 * N - 1) :
    Phi (2 * N - 1) (Mlow N a w) t₁ + Phi (2 * N - 1) (Mlow N a w) t₂ ≤
      Phi (2 * N - 1) (Mlow N a w) (t₁ + t₂) := by
  rw [Phi_Mlow hN a w (by omega), Phi_Mlow hN a w (by omega), Phi_Mlow hN a w h12]
  simp (disch := omega) only [ite_T]
  push_cast
  split_ifs <;> first | omega | nlinarith

/-- The pure pairs `(o, C - o)`, `o = 2i + 5`, of Lemma 20(b). -/
def L20 (N : ℕ) (hN : 4 ≤ N) : List (DStrat × ℚ) :=
  ((List.range (N - 2)).map fun i =>
    (pure [2 * i + 5, 2 * N - 2 - 2 * i], ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2)) ++
  [(addPart 3 (blkO N (by omega)), ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2),
   (addPart 1 (pairAP (2 * N + 2) 3 2 (N - 1) (by omega)), 2 / ((N : ℚ) - 1))]

section L20

variable {N : ℕ} (hN : 4 ≤ N)
include hN

lemma L20_nonneg : ∀ e ∈ L20 N hN, 0 ≤ e.2 := by
  have : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have h3 : (0 : ℚ) ≤ (N : ℚ) - 3 := by linarith
  have h4 : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  intro e he
  simp only [L20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨i, -, rfl⟩ | rfl | rfl <;> positivity

lemma L20_total : ((L20 N hN).map Prod.snd).sum = 1 := by
  have : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℚ) - 1 ≠ 0 := by linarith
  simp only [L20, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    list_range_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_const,
    card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]
  field_simp; push_cast; ring

lemma M20 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    (mix (L20 N hN) (L20_nonneg hN) (L20_total hN)).M v =
      Mlow N (((N : ℚ) ^ 2 + 3 * N - 6) / (N * ((N : ℚ) - 1) ^ 2))
        (((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2) v := by
  have : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℚ) - 1 ≠ 0 := by linarith
  have h5 : (N : ℚ) ≠ 0 := by linarith
  rw [M_mix]
  simp only [L20, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    list_range_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, M_pure,
    count_pair, M_addPart, blkO_M (by omega) v hv hv']
  rw [M_pair2 _ _ _ _ (by omega), Nat.cast_sub (by omega : 1 ≤ N)]
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  -- the pure pairs: `o = 2i + 5` and `C - o = 2N - 2 - 2i`
  have s1 : ∑ i ∈ range (N - 2), (if 2 * i + 5 = v then ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2 else 0) =
      if 5 ≤ v ∧ v % 2 = 1 then ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2 else 0 := by
    split_ifs with h
    · rw [sum_eq_single ((v - 5) / 2)]
      · rw [ite_T (by omega)]
      · intro i _ hi; rw [ite_F (by omega)]
      · intro hi; simp only [mem_range] at hi; omega
    · exact sum_eq_zero fun i _ => by rw [ite_F (by omega)]
  have s2 : ∑ i ∈ range (N - 2),
      (if 2 * N - 2 - 2 * i = v then ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2 else 0) =
      if 4 ≤ v ∧ v % 2 = 0 then ((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2 else 0 := by
    split_ifs with h
    · rw [sum_eq_single ((2 * N - 2 - v) / 2)]
      · rw [ite_T (by omega)]
      · intro i hi hi'; simp only [mem_range] at hi; rw [ite_F (by omega)]
      · intro hi; simp only [mem_range] at hi; omega
    · exact sum_eq_zero fun i hi => by simp only [mem_range] at hi; rw [ite_F (by omega)]
  rw [s1, s2]
  unfold Mlow
  split_ifs <;> first | omega | (push_cast; field_simp; ring)

end L20

/-- Lemma 20(b): for `C = B + 4 = 2N + 3`, `N ≥ 4`, a strategy with at most three deficits and
marginal `Mlow` with `a = (N² + 3N - 6)/(N(N-1)²)`, `w = (N-3)/(N-1)²`. -/
theorem III_b {N : ℕ} (hN : 4 ≤ N) :
    ∃ X : DStrat, X.Sums (2 * N + 3) ∧ X.Len 3 ∧ X.Le (2 * N - 1) ∧ ∀ t,
      Phi (2 * N - 1) X.M t = Phi (2 * N - 1)
        (Mlow N (((N : ℚ) ^ 2 + 3 * N - 6) / (N * ((N : ℚ) - 1) ^ 2))
          (((N : ℚ) - 3) / ((N : ℚ) - 1) ^ 2)) t := by
  refine ⟨mix (L20 N hN) (L20_nonneg hN) (L20_total hN), ?_, ?_, ?_,
    fun t => Phi_congr (fun v hv hv' => M20 hN hv hv') t⟩
  · refine mix_Sums fun e he => ?_
    simp only [L20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨i, hi, rfl⟩ | rfl | rfl
    · exact pure_Sums (by simp; omega)
    · exact addPart_Sums' (blkO_Sums (by omega)) (by omega)
    · exact addPart_Sums' (pairAP_Sums (by omega)) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨i, hi, rfl⟩ | rfl | rfl
    · exact pure_Len (by simp)
    · exact addPart_Len (blkO_Len _)
    · exact addPart_Len pairAP_Len
  · refine mix_Le fun e he => ?_
    simp only [L20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨i, hi, rfl⟩ | rfl | rfl
    · exact pure_Le (by simp; omega)
    · exact addPart_Le (by omega) (blkO_Le _)
    · exact addPart_Le (by omega) (pairAP_Le (by omega) (by omega))

end Blotto
