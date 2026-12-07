import Blotto.LowerPlateau

/-!
# Item B4, part 4: Theorem 7 when `s = ℓ` (Sections 7.2 to 7.4)

Now `B = jd + ℓ = (j+1)d - 1`, and both players use `i = 0, …, j` with weight
`τᵢ = 2(j+1-i)/((j+1)(j+2))`.  In coordinates (`t = qd + r`, `0 ≤ q ≤ j`):
* `W δ_ξ(t) = w(t)`, `w = 2q(j+1) + (j+1-q) g(d-1, r) + q g(0, r)`, which is (15);
* `W y(c) = 2q(j+1) + (j+1-q) g(1, r) + q g(0, r)`, which is (16);
with `W = (j+1)(j+2)/2`.  Here everything is multiplied by 2 to keep integer weights.
-/

namespace Blotto

open Finset

/-- `∑_{i<q} (j+1-i) + ∑_{i<q-1} (i+1) = q(j+1)` for `q ≤ j + 1`. -/
lemma sum_tri {j q : ℕ} (hq : q ≤ j + 1) :
    ∑ i ∈ range q, (j + 1 - i) + ∑ i ∈ range (q - 1), (i + 1) = q * (j + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp
    · rw [sum_range_succ, show q + 1 - 1 = q - 1 + 1 by omega, sum_range_succ, Nat.sub_add_cancel h]
      have := ih (by omega)
      rw [add_one_mul]; omega

lemma sum_tri_total (j : ℕ) : ∑ i ∈ range (j + 1), 2 * (j + 1 - i) = (j + 1) * (j + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ', show j + 1 + 1 - 0 = j + 2 by omega]
    have : ∑ i ∈ range (j + 1), 2 * (j + 1 + 1 - (i + 1)) = ∑ i ∈ range (j + 1), 2 * (j + 1 - i) :=
      sum_congr rfl fun i _ => by congr 1; omega
    rw [this, ih]; ring

/-- The closed forms (15) and (16) (times 1/2). -/
def triC (j c0 q r : ℕ) : ℕ := 2 * (q * (j + 1)) + (j + 1 - q) * gN c0 r + q * gN 0 r

lemma tri_closed {d j c0 q r : ℕ} (hd : 2 ≤ d) (hc0 : c0 < d) (hr : r < d) (hq : q ≤ j) :
    ∑ i ∈ range (j + 1), (j + 1 - i) *
        (gN (i * d + c0) (q * d + r) + gN ((j + 1 - i) * d + 0) (q * d + r)) =
      triC j c0 q r := by
  simp only [mul_add, sum_add_distrib]
  have e1 : ∑ i ∈ range (j + 1), (j + 1 - i) * gN (i * d + c0) (q * d + r) =
      ∑ i ∈ range (j + 1), (j + 1 - i) * gN ((0 + i) * d + c0) (q * d + r) := by simp
  have e2 : ∑ i ∈ range (j + 1), (j + 1 - i) * gN ((j + 1 - i) * d + 0) (q * d + r) =
      ∑ i ∈ range (j + 1), (i + 1) * gN ((1 + i) * d + 0) (q * d + r) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show j + 1 - (j + 1 - 1 - i) = i + 1 by omega, show i + 1 = 1 + i by ring]
  rw [e1, e2, sum_prog _ 0 _ _ _ _ _ hc0 hr, sum_prog (fun i => i + 1) 1 _ _ _ _ _ (by omega) hr]
  have hs := sum_tri (j := j) (q := q) (by omega)
  unfold triC
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp
  · simp only [show ¬ q < 0 by omega, show q < 0 + (j + 1) by omega, show ¬ q < 1 by omega,
      show q < 1 + (j + 1) by omega, ↓reduceIte, Nat.sub_zero, Nat.sub_add_cancel h]
    omega

/-- The total weight `(j+1)(j+2)`. -/
abbrev Wt (j : ℕ) : ℕ := (j + 1) * (j + 2)

/-- The strategy `ξ` of A for `s = ℓ`. -/
def xiT (n ℓ j : ℕ) : Mixed (n + 2) (Av n ℓ j ℓ) :=
  Mixed.of2 n (j + 1) (Bv ℓ j ℓ + 1) (Av n ℓ j ℓ) (fun i => Bv ℓ j ℓ + 1 - i * (ℓ + 1))
    (fun i => ℓ + i * (ℓ + 1)) (fun i => 2 * (j + 1 - i)) (Wt j)
    (fun i hi => by
      have : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Av, Bv, add_mul, one_mul]; omega)
    (sum_tri_total j) (by positivity)

/-- The strategy `η` of B for `s = ℓ`. -/
def etaT (n ℓ j : ℕ) : Mixed (n + 2) (Bv ℓ j ℓ) :=
  Mixed.of2 n (j + 1) 0 (Bv ℓ j ℓ) (fun i => Bv ℓ j ℓ - i * (ℓ + 1)) (fun i => i * (ℓ + 1))
    (fun i => 2 * (j + 1 - i)) (Wt j)
    (fun i hi => by
      have : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Bv]; omega)
    (sum_tri_total j) (by positivity)

variable {n ℓ j : ℕ}

/-- (15): `(j+1)(j+2) δ_ξ(t) = 2 w(t)` for `0 ≤ t ≤ B`. -/
lemma xiT_δ (hℓ : 1 ≤ ℓ) {t : ℕ} (ht : t ≤ Bv ℓ j ℓ) :
    (xiT n ℓ j).δ t * (Wt j : ℚ) = ((2 * triC j ℓ (t / (ℓ + 1)) (t % (ℓ + 1)) : ℕ) : ℚ) := by
  have hd : 0 < ℓ + 1 := by omega
  have hq : t / (ℓ + 1) ≤ j := by rcases coord_le (by omega : ℓ < ℓ + 1) ht with h | h <;> omega
  have key : ∑ i ∈ range (j + 1), 2 * (j + 1 - i) *
      (gN (Bv ℓ j ℓ + 1 - i * (ℓ + 1)) t + gN (ℓ + i * (ℓ + 1)) t) =
      2 * triC j ℓ (t / (ℓ + 1)) (t % (ℓ + 1)) := by
    rw [← tri_closed (by omega) (by omega) (Nat.mod_lt _ hd) hq, ← coord_eq t, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    have h1 : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1 - i) * (ℓ + 1) = j * (ℓ + 1) + (ℓ + 1) - i * (ℓ + 1) := by
      rw [Nat.sub_mul, add_one_mul]
    rw [show Bv ℓ j ℓ + 1 - i * (ℓ + 1) = (j + 1 - i) * (ℓ + 1) + 0 by simp only [Bv]; omega,
      show ℓ + i * (ℓ + 1) = i * (ℓ + 1) + ℓ by ring]
    ring
  have hz : gN (Bv ℓ j ℓ + 1) t = 0 := gN_eq_zero (by omega)
  rw [xiT, Mixed.δ_of2]
  simp only [hz, Nat.cast_zero, mul_zero, add_zero]
  rw [← key]; push_cast
  rfl

/-- (16): `(j+1)(j+2) y(c) = 2 · Wy(c)` for `1 ≤ c ≤ B`, `y(c) = e_η(B + 1 - c)`. -/
lemma etaT_y (hℓ : 1 ≤ ℓ) {c : ℕ} (hc : c ≤ Bv ℓ j ℓ) :
    (etaT n ℓ j).e (Bv ℓ j ℓ + 1 - c) * (Wt j : ℚ) =
      ((2 * triC j 1 (c / (ℓ + 1)) (c % (ℓ + 1)) : ℕ) : ℚ) := by
  have hd : 0 < ℓ + 1 := by omega
  have hq : c / (ℓ + 1) ≤ j := by rcases coord_le (by omega : ℓ < ℓ + 1) hc with h | h <;> omega
  have key : ∑ i ∈ range (j + 1), 2 * (j + 1 - i) *
      (gN (Bv ℓ j ℓ + 1 - c) (Bv ℓ j ℓ - i * (ℓ + 1)) + gN (Bv ℓ j ℓ + 1 - c) (i * (ℓ + 1))) =
      2 * triC j 1 (c / (ℓ + 1)) (c % (ℓ + 1)) := by
    rw [← tri_closed (by omega) (by omega) (Nat.mod_lt _ hd) hq, ← coord_eq c, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    have h1 : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1 - i) * (ℓ + 1) = j * (ℓ + 1) + (ℓ + 1) - i * (ℓ + 1) := by
      rw [Nat.sub_mul, add_one_mul]
    rw [gN_refl (B := Bv ℓ j ℓ) (b := Bv ℓ j ℓ - i * (ℓ + 1)) (c := c) (by omega) (by omega),
      gN_refl (B := Bv ℓ j ℓ) (b := i * (ℓ + 1)) (c := c) (by simp only [Bv]; omega) (by omega),
      show Bv ℓ j ℓ + 1 - (Bv ℓ j ℓ - i * (ℓ + 1)) = i * (ℓ + 1) + 1 by simp only [Bv]; omega,
      show Bv ℓ j ℓ + 1 - i * (ℓ + 1) = (j + 1 - i) * (ℓ + 1) + 0 by simp only [Bv]; omega]
    ring
  have hz : gN (Bv ℓ j ℓ + 1 - c) 0 = 0 := gN_eq_zero (by omega)
  rw [etaT, Mixed.e_of2]
  simp only [hz, Nat.cast_zero, mul_zero, add_zero]
  rw [← key]; push_cast
  rfl

set_option maxHeartbeats 1000000 in
-- `split_ifs` produces many cases, each closed by `omega`.
/-- Condition (a) for `w` (Section 7.2). -/
lemma triC_sup {d j q₁ r₁ q₂ r₂ q r : ℕ} (hd : 2 ≤ d) (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (hc : Carry d q₁ r₁ q₂ r₂ q r) (hq : q ≤ j) :
    triC j (d - 1) q₁ r₁ + triC j (d - 1) q₂ r₂ ≤ triC j (d - 1) q r := by
  unfold Carry at hc; unfold triC gN
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, h3⟩ <;> simp only [add_mul, one_mul] <;>
    split_ifs <;> omega

set_option maxHeartbeats 1000000 in
-- `split_ifs` produces many cases, each closed by `omega`.
/-- Condition (b) for `y` when `ℓ ≥ 2` (Section 7.3). -/
lemma triC_sub {d j q₁ r₁ q₂ r₂ q r : ℕ} (hd : 3 ≤ d) (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (hc : Carry d q₁ r₁ q₂ r₂ q r) (hC : q < j ∨ (q = j ∧ r ≤ 1)) :
    triC j 1 q r ≤ triC j 1 q₁ r₁ + triC j 1 q₂ r₂ := by
  unfold Carry at hc; unfold triC gN
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, h3⟩ <;> simp only [add_mul, one_mul] <;>
    split_ifs <;> omega

/-! ### The theorem for `s = ℓ ≥ 2` -/

/-- `D = 2j/(j+1) + 2(j+1)/(j+2)` for `s = ℓ`. -/
def DT (j : ℕ) : ℚ := 2 * j / (j + 1) + 2 * (j + 1) / (j + 2)

lemma DT_mul (j : ℕ) : DT j * (Wt j : ℚ) = ((2 * (2 * (j * (j + 1)) + 2 * j + 1) : ℕ) : ℚ) := by
  unfold DT Wt; push_cast; field_simp; ring

lemma eq_DT {x : ℚ} {j : ℕ} (h : x * (Wt j : ℚ) = ((2 * (2 * (j * (j + 1)) + 2 * j + 1) : ℕ) : ℚ)) :
    x = DT j := by
  have hW : (0 : ℚ) < (Wt j : ℚ) := by unfold Wt; positivity
  rw [← DT_mul] at h
  exact mul_right_cancel₀ hW.ne' h

lemma xiT_zero (hℓ : 1 ≤ ℓ) : (xiT n ℓ j).δ 0 = 0 := by
  have := xiT_δ (n := n) (j := j) hℓ (Nat.zero_le _)
  have hp : triC j ℓ 0 0 = 0 := by unfold triC gN; split_ifs <;> omega
  simp only [Nat.zero_div, Nat.zero_mod, hp, mul_zero, Nat.cast_zero] at this
  have hW : (0 : ℚ) < (Wt j : ℚ) := by unfold Wt; positivity
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h hW.ne'

/-- Condition (a) for `ξ` (Section 7.2), for every `ℓ ≥ 1`. -/
lemma xiT_sup (hℓ : 1 ≤ ℓ) (t₁ t₂ : ℕ) (ht : t₁ + t₂ ≤ Bv ℓ j ℓ) :
    (xiT n ℓ j).δ t₁ + (xiT n ℓ j).δ t₂ ≤ (xiT n ℓ j).δ (t₁ + t₂) := by
  have hd : 0 < ℓ + 1 := by omega
  have hW : (0 : ℚ) < (Wt j : ℚ) := by unfold Wt; positivity
  have e₁ := xiT_δ (n := n) hℓ (show t₁ ≤ Bv ℓ j ℓ by omega)
  have e₂ := xiT_δ (n := n) hℓ (show t₂ ≤ Bv ℓ j ℓ by omega)
  have e₃ := xiT_δ (n := n) hℓ ht
  have hq : (t₁ + t₂) / (ℓ + 1) ≤ j := by
    rcases coord_le (by omega : ℓ < ℓ + 1) ht with h | h <;> omega
  have k := triC_sup (d := ℓ + 1) (j := j) (by omega) (Nat.mod_lt t₁ hd) (Nat.mod_lt t₂ hd)
    (carry_of hd t₁ t₂) hq
  simp only [Nat.add_sub_cancel] at k
  refine (mul_le_mul_iff_of_pos_right hW).1 ?_
  rw [add_mul, e₁, e₂, e₃]
  exact_mod_cast (by omega)

lemma xiT_B (hℓ : 1 ≤ ℓ) : (xiT n ℓ j).δ (Bv ℓ j ℓ) = DT j := by
  have := xiT_δ (n := n) (j := j) hℓ le_rfl
  have q1 : Bv ℓ j ℓ / (ℓ + 1) = j := (coord_div (by omega : ℓ < ℓ + 1)).1
  have q2 : Bv ℓ j ℓ % (ℓ + 1) = ℓ := (coord_div (by omega : ℓ < ℓ + 1)).2
  rw [q1, q2] at this
  have hv : triC j ℓ j ℓ = 2 * (j * (j + 1)) + 2 * j + 1 := by
    unfold triC gN; split_ifs <;> omega
  rw [hv] at this
  exact eq_DT this

lemma etaT_ell (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j) : (etaT n ℓ j).e ℓ = DT j := by
  have hle := Nat.le_mul_of_pos_left (ℓ + 1) hj
  have hBv : Bv ℓ j ℓ = j * (ℓ + 1) + ℓ := rfl
  have := etaT_y (n := n) (j := j) hℓ (show j * (ℓ + 1) + 1 ≤ Bv ℓ j ℓ by omega)
  rw [show Bv ℓ j ℓ + 1 - (j * (ℓ + 1) + 1) = ℓ by omega,
    (coord_div (by omega : 1 < ℓ + 1)).1, (coord_div (by omega : 1 < ℓ + 1)).2] at this
  have hv : triC j 1 j 1 = 2 * (j * (j + 1)) + 2 * j + 1 := by
    unfold triC gN; split_ifs <;> omega
  rw [hv] at this
  exact eq_DT this

/-- Theorem 7 for `s = ℓ ≥ 2`: `v(A, B, K) = 1 - D/K²` with `D = 2j/(j+1) + 2(j+1)/(j+2)`, and
`ξ`, `η` are optimal (played in random order). -/
theorem triangle (hℓ : 2 ≤ ℓ) (hj : 1 ≤ j) :
    IsValue (Av n ℓ j ℓ) (Bv ℓ j ℓ) (n + 2) (1 - DT j / ((n + 2 : ℕ) : ℚ) ^ 2) := by
  have hd : 0 < ℓ + 1 := by omega
  have hW : (0 : ℚ) < (Wt j : ℚ) := by unfold Wt; positivity
  refine merge_value (by omega) (ell_Av n ℓ j ℓ) (by omega) (Bv_ge hj) (xiT n ℓ j) (etaT n ℓ j)
    (xiT_zero (by omega)) (fun t₁ t₂ _ _ ht => xiT_sup (by omega) t₁ t₂ ht) ?_
    (xiT_B (by omega)) (etaT_ell (by omega) hj)
  intro c₁ c₂ h₁ h₂ hc
  have hle := Nat.le_mul_of_pos_left (ℓ + 1) hj
  have hBv : Bv ℓ j ℓ = j * (ℓ + 1) + ℓ := rfl
  have e₁ := etaT_y (n := n) (j := j) (by omega) (show c₁ ≤ Bv ℓ j ℓ by omega)
  have e₂ := etaT_y (n := n) (j := j) (by omega) (show c₂ ≤ Bv ℓ j ℓ by omega)
  have e₃ := etaT_y (n := n) (j := j) (by omega) (show c₁ + c₂ ≤ Bv ℓ j ℓ by omega)
  have hC := coord_le (by omega : 1 < ℓ + 1) (show c₁ + c₂ ≤ j * (ℓ + 1) + 1 by omega)
  have k := triC_sub (d := ℓ + 1) (j := j) (by omega) (Nat.mod_lt c₁ hd) (Nat.mod_lt c₂ hd)
    (carry_of hd c₁ c₂) hC
  refine (mul_le_mul_iff_of_pos_right hW).1 ?_
  rw [add_mul, e₁, e₂, e₃]
  exact_mod_cast (by omega)

/-! ### `s = ℓ = 1` and `K = 2` (Section 7.4) -/

/-- Theorem 7 for `K = 2` and `s = ℓ = 1`. -/
theorem triangle_K2 (hj : 1 ≤ j) :
    IsValue (Av 0 1 j 1) (Bv 1 j 1) 2 (1 - DT j / ((2 : ℕ) : ℚ) ^ 2) := by
  have hW : (0 : ℚ) < (Wt j : ℚ) := by unfold Wt; positivity
  refine value_of_shortfalls (by omega) (xiT 0 1 j) (etaT 0 1 j) (fun b hb => ?_) (fun a ha => ?_)
  · rw [← xiT_B (n := 0) (j := j) (le_refl 1)]
    exact merge_a _ (xiT_zero le_rfl) (fun t₁ t₂ _ _ ht => xiT_sup le_rfl t₁ t₂ ht) b hb
  · have hBv : Bv 1 j 1 = j * 2 + 1 := rfl
    have hAv : Av 0 1 j 1 = j * 2 + 3 := by simp [Av, Bv]
    unfold IsAlloc at ha
    rw [Fin.sum_univ_two] at ha ⊢
    rw [hAv] at ha
    have hn0 := (etaT 0 1 j).e_nonneg (a 0)
    have hn1 := (etaT 0 1 j).e_nonneg (a 1)
    by_cases h0 : Bv 1 j 1 + 1 ≤ a 0
    · have := (etaT 0 1 j).e_anti (show a 1 ≤ 1 by omega)
      rw [etaT_ell le_rfl hj] at this; linarith
    by_cases h1 : Bv 1 j 1 + 1 ≤ a 1
    · have := (etaT 0 1 j).e_anti (show a 0 ≤ 1 by omega)
      rw [etaT_ell le_rfl hj] at this; linarith
    -- both parts are at most `B`; their deficits `cₖ = B + 1 - aₖ` add up to `B`
    have e₀ := etaT_y (n := 0) (j := j) le_rfl (show Bv 1 j 1 + 1 - a 0 ≤ Bv 1 j 1 by omega)
    have e₁ := etaT_y (n := 0) (j := j) le_rfl (show Bv 1 j 1 + 1 - a 1 ≤ Bv 1 j 1 by omega)
    rw [show Bv 1 j 1 + 1 - (Bv 1 j 1 + 1 - a 0) = a 0 by omega] at e₀
    rw [show Bv 1 j 1 + 1 - (Bv 1 j 1 + 1 - a 1) = a 1 by omega] at e₁
    set c₀ := Bv 1 j 1 + 1 - a 0
    set c₁ := Bv 1 j 1 + 1 - a 1
    have hsum : c₀ + c₁ = j * 2 + 1 := by omega
    have hcar := carry_of (by omega : 0 < 2) c₀ c₁
    rw [hsum, (coord_div (by omega : 1 < 2)).1, (coord_div (by omega : 1 < 2)).2] at hcar
    have hr₀ := Nat.mod_lt c₀ (by omega : 0 < 2)
    have hr₁ := Nat.mod_lt c₁ (by omega : 0 < 2)
    have hv : triC j 1 (c₀ / 2) (c₀ % 2) + triC j 1 (c₁ / 2) (c₁ % 2) =
        2 * (j * (j + 1)) + 2 * j + 1 := by
      unfold Carry at hcar
      have hq : c₀ / 2 + c₁ / 2 = j := by omega
      have hm : c₀ / 2 * (j + 1) + c₁ / 2 * (j + 1) = j * (j + 1) := by rw [← add_mul, hq]
      unfold triC gN
      split_ifs <;> omega
    have : ((etaT 0 1 j).e (a 0) + (etaT 0 1 j).e (a 1)) * (Wt j : ℚ) =
        ((2 * (2 * (j * (j + 1)) + 2 * j + 1) : ℕ) : ℚ) := by
      rw [add_mul, e₀, e₁, ← hv]; push_cast; ring
    rw [eq_DT this]

end Blotto
