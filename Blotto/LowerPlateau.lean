import Blotto.LowerBasic

/-!
# Item B4, part 3: Theorem 7 when `s < ℓ` (Section 7.1)

With `d = ℓ + 1`, `B = jd + s`, `0 ≤ s < ℓ`: A plays `αᵢ = ((B+1)^{K-2}, B+1-id, ℓ+id)` and B plays
`βᵢ = (B-id, id, 0^{K-2})` for `0 ≤ i ≤ j/2`, with weight `2/(j+1)` for `i < j/2` and `1/(j+1)`
for `i = j/2`.  In the coordinates `t = qd + r`, `(j+1)δ_ξ = ψ_{H₁} + ψ_{H₂}` and
`(j+1)y = φ_{H₁} + φ_{H₂}` (`psiC` below with `c₀ = d - 1` and `c₀ = 1`), `H₁ = ⌈j/2⌉`,
`H₂ = ⌊j/2⌋ + 1`, as in (13).
-/

namespace Blotto

open Finset

/-- The weights `(j+1)πᵢ`: 2 for `i < j/2`, 1 for `i = j/2`. -/
def wP (j i : ℕ) : ℕ := if 2 * i < j then 2 else 1

lemma sum_wP {j x : ℕ} (hx : x ≤ j / 2 + 1) :
    ∑ i ∈ range x, wP j i = 2 * x - (if j ≤ 2 * (x - 1) ∧ 1 ≤ x then 1 else 0) := by
  induction x with
  | zero => simp
  | succ x ih => rw [sum_range_succ, ih (by omega)]; unfold wP; split_ifs <;> omega

lemma sum_wR {j x : ℕ} (hx : x ≤ j / 2 + 1) :
    ∑ i ∈ range x, wP j (j / 2 - i) = 2 * x - (if j % 2 = 0 ∧ 1 ≤ x then 1 else 0) := by
  induction x with
  | zero => simp
  | succ x ih => rw [sum_range_succ, ih (by omega)]; unfold wP; split_ifs <;> omega

/-- `ψ_H` (for `c₀ = d - 1`) and `φ_H` (for `c₀ = 1`) of (14), in coordinates. -/
def psiC (s c0 H q r : ℕ) : ℕ := if q < H then 2 * q + gN c0 r else 2 * q + gN (s + 1) r

/-- The closed form (13)–(14). -/
lemma plateau_closed {d j s c0 q r : ℕ} (hs : s + 1 < d) (hc0 : c0 < d) (hr : r < d)
    (hq : q ≤ j) :
    ∑ i ∈ range (j / 2 + 1), wP j i *
        (gN (i * d + c0) (q * d + r) + gN ((j - i) * d + (s + 1)) (q * d + r)) =
      psiC s c0 ((j + 1) / 2) q r + psiC s c0 (j / 2 + 1) q r := by
  simp only [mul_add, sum_add_distrib]
  have e1 : ∑ i ∈ range (j / 2 + 1), wP j i * gN (i * d + c0) (q * d + r) =
      ∑ i ∈ range (j / 2 + 1), wP j i * gN ((0 + i) * d + c0) (q * d + r) := by simp
  have e2 : ∑ i ∈ range (j / 2 + 1), wP j i * gN ((j - i) * d + (s + 1)) (q * d + r) =
      ∑ i ∈ range (j / 2 + 1),
        wP j (j / 2 - i) * gN ((j - j / 2 + i) * d + (s + 1)) (q * d + r) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show j / 2 + 1 - 1 - i = j / 2 - i by omega, show j - (j / 2 - i) = j - j / 2 + i by omega]
  rw [e1, e2, sum_prog _ 0 _ _ _ _ _ hc0 hr, sum_prog _ (j - j / 2) _ _ _ _ _ hs hr]
  split_ifs <;> (try simp (disch := omega) only [sum_wP, sum_wR]) <;> simp only [psiC, wP] <;>
    split_ifs <;> omega

/-- The carry relation between the coordinates of `t₁`, `t₂` and `t₁ + t₂`. -/
def Carry (d q₁ r₁ q₂ r₂ q r : ℕ) : Prop :=
  (r₁ + r₂ < d ∧ q = q₁ + q₂ ∧ r = r₁ + r₂) ∨ (d ≤ r₁ + r₂ ∧ q = q₁ + q₂ + 1 ∧ r + d = r₁ + r₂)

lemma carry_of {d : ℕ} (hd : 0 < d) (t₁ t₂ : ℕ) :
    Carry d (t₁ / d) (t₁ % d) (t₂ / d) (t₂ % d) ((t₁ + t₂) / d) ((t₁ + t₂) % d) := by
  rcases coord_add hd t₁ t₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
-- `split_ifs` produces a few hundred cases, each closed by `omega`.
/-- Condition (a) for `ψ_H`: superadditivity on `[1, B]`. -/
lemma psiC_sup {d j s c0 H q₁ r₁ q₂ r₂ q r : ℕ} (hc0 : c0 + 1 = d) (hs : s + 2 ≤ d)
    (h2H : j ≤ 2 * H)
    (hr₁ : r₁ < d) (hr₂ : r₂ < d) (hc : Carry d q₁ r₁ q₂ r₂ q r)
    (hB : q < j ∨ (q = j ∧ r ≤ s)) :
    psiC s c0 H q₁ r₁ + psiC s c0 H q₂ r₂ ≤ psiC s c0 H q r := by
  unfold Carry at hc; unfold psiC gN
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, h3⟩ <;> split_ifs <;> omega

set_option maxHeartbeats 1000000 in
-- `split_ifs` produces a few hundred cases, each closed by `omega`.
/-- Condition (b) for `φ_H`: subadditivity on `[1, C]`, `C = (j-1)d + s + 2`. -/
lemma psiC_sub {d j s H q₁ r₁ q₂ r₂ q r : ℕ} (hs : s + 2 ≤ d) (h2H : j ≤ 2 * H)
    (hr₁ : r₁ < d) (hr₂ : r₂ < d) (hc : Carry d q₁ r₁ q₂ r₂ q r)
    (hC : q + 1 < j ∨ (q + 1 = j ∧ r ≤ s + 2) ∨ (q = j ∧ r = 0 ∧ s + 2 = d)) :
    psiC s 1 H q r ≤ psiC s 1 H q₁ r₁ + psiC s 1 H q₂ r₂ := by
  unfold Carry at hc; unfold psiC gN
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, h3⟩ <;> split_ifs <;> omega

/-! ### The strategies and the theorem for `s < ℓ` -/

/-- `B = jd + s` with `d = ℓ + 1`. -/
def Bv (ℓ j s : ℕ) : ℕ := j * (ℓ + 1) + s

/-- `A = (K-1)(B+1) + ℓ` with `K = n + 2`. -/
def Av (n ℓ j s : ℕ) : ℕ := (n + 1) * (Bv ℓ j s + 1) + ℓ

lemma sum_wP_total (j : ℕ) : ∑ i ∈ range (j / 2 + 1), wP j i = j + 1 := by
  rw [sum_wP le_rfl]; split_ifs <;> omega

lemma ell_Av (n ℓ j s : ℕ) : (ℓ : ℤ) = ell (Av n ℓ j s) (Bv ℓ j s) (n + 2) := by
  unfold ell Av; push_cast; ring

lemma Bv_ge {ℓ j s : ℕ} (hj : 1 ≤ j) : ℓ + 1 ≤ Bv ℓ j s := by
  have := Nat.le_mul_of_pos_left (ℓ + 1) hj; unfold Bv; omega

/-- The strategy `ξ` of A for `s < ℓ`. -/
def xiP (n ℓ j s : ℕ) : Mixed (n + 2) (Av n ℓ j s) :=
  Mixed.of2 n (j / 2 + 1) (Bv ℓ j s + 1) (Av n ℓ j s) (fun i => Bv ℓ j s + 1 - i * (ℓ + 1))
    (fun i => ℓ + i * (ℓ + 1)) (wP j) (j + 1)
    (fun i hi => by
      have : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Av, Bv, add_mul, one_mul]; omega)
    (sum_wP_total j) (by omega)

/-- The strategy `η` of B for `s < ℓ`. -/
def etaP (n ℓ j s : ℕ) : Mixed (n + 2) (Bv ℓ j s) :=
  Mixed.of2 n (j / 2 + 1) 0 (Bv ℓ j s) (fun i => Bv ℓ j s - i * (ℓ + 1)) (fun i => i * (ℓ + 1))
    (wP j) (j + 1)
    (fun i hi => by
      have : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Bv]; omega)
    (sum_wP_total j) (by omega)

variable {n ℓ j s : ℕ}

/-- (13) for `ξ`: `(j+1)δ_ξ(t) = ψ_{H₁}(t) + ψ_{H₂}(t)` for `0 ≤ t ≤ B`. -/
lemma xiP_δ (hs : s < ℓ) {t : ℕ} (ht : t ≤ Bv ℓ j s) :
    (xiP n ℓ j s).δ t * ((j + 1 : ℕ) : ℚ) =
      ((psiC s ℓ ((j + 1) / 2) (t / (ℓ + 1)) (t % (ℓ + 1)) +
        psiC s ℓ (j / 2 + 1) (t / (ℓ + 1)) (t % (ℓ + 1)) : ℕ) : ℚ) := by
  have hd : 0 < ℓ + 1 := by omega
  have hq : t / (ℓ + 1) ≤ j := by rcases coord_le (by omega : s < ℓ + 1) ht with h | h <;> omega
  have key : ∑ i ∈ range (j / 2 + 1), wP j i *
      (gN (ℓ + i * (ℓ + 1)) t + gN (Bv ℓ j s + 1 - i * (ℓ + 1)) t) =
      psiC s ℓ ((j + 1) / 2) (t / (ℓ + 1)) (t % (ℓ + 1)) +
        psiC s ℓ (j / 2 + 1) (t / (ℓ + 1)) (t % (ℓ + 1)) := by
    rw [← plateau_closed (by omega) (by omega) (Nat.mod_lt _ hd) hq, ← coord_eq t]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    have h1 : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j - i) * (ℓ + 1) = j * (ℓ + 1) - i * (ℓ + 1) := Nat.sub_mul _ _ _
    rw [show Bv ℓ j s + 1 - i * (ℓ + 1) = (j - i) * (ℓ + 1) + (s + 1) by simp only [Bv]; omega,
      show ℓ + i * (ℓ + 1) = i * (ℓ + 1) + ℓ by ring]
  have hz : gN (Bv ℓ j s + 1) t = 0 := gN_eq_zero (by omega)
  rw [xiP, Mixed.δ_of2]
  simp only [hz, Nat.cast_zero, mul_zero, add_zero]
  rw [← key]; push_cast
  refine sum_congr rfl fun i _ => ?_
  ring

/-- (13) for `η`: `(j+1)y(c) = φ_{H₁}(c) + φ_{H₂}(c)` for `1 ≤ c ≤ B`, with
`y(c) = e_η(B + 1 - c)`. -/
lemma etaP_y (hs : s < ℓ) {c : ℕ} (hc : c ≤ Bv ℓ j s) :
    (etaP n ℓ j s).e (Bv ℓ j s + 1 - c) * ((j + 1 : ℕ) : ℚ) =
      ((psiC s 1 ((j + 1) / 2) (c / (ℓ + 1)) (c % (ℓ + 1)) +
        psiC s 1 (j / 2 + 1) (c / (ℓ + 1)) (c % (ℓ + 1)) : ℕ) : ℚ) := by
  have hd : 0 < ℓ + 1 := by omega
  have hq : c / (ℓ + 1) ≤ j := by rcases coord_le (by omega : s < ℓ + 1) hc with h | h <;> omega
  have key : ∑ i ∈ range (j / 2 + 1), wP j i *
      (gN (Bv ℓ j s + 1 - c) (Bv ℓ j s - i * (ℓ + 1)) + gN (Bv ℓ j s + 1 - c) (i * (ℓ + 1))) =
      psiC s 1 ((j + 1) / 2) (c / (ℓ + 1)) (c % (ℓ + 1)) +
        psiC s 1 (j / 2 + 1) (c / (ℓ + 1)) (c % (ℓ + 1)) := by
    rw [← plateau_closed (by omega) (by omega) (Nat.mod_lt _ hd) hq, ← coord_eq c]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    have h1 : i * (ℓ + 1) ≤ j * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j - i) * (ℓ + 1) = j * (ℓ + 1) - i * (ℓ + 1) := Nat.sub_mul _ _ _
    rw [gN_refl (B := Bv ℓ j s) (b := Bv ℓ j s - i * (ℓ + 1)) (c := c) (by omega) (by omega),
      gN_refl (B := Bv ℓ j s) (b := i * (ℓ + 1)) (c := c) (by simp only [Bv]; omega) (by omega),
      show Bv ℓ j s + 1 - (Bv ℓ j s - i * (ℓ + 1)) = i * (ℓ + 1) + 1 by simp only [Bv]; omega,
      show Bv ℓ j s + 1 - i * (ℓ + 1) = (j - i) * (ℓ + 1) + (s + 1) by simp only [Bv]; omega]
  have hz : gN (Bv ℓ j s + 1 - c) 0 = 0 := gN_eq_zero (by omega)
  rw [etaP, Mixed.e_of2]
  simp only [hz, Nat.cast_zero, mul_zero, add_zero]
  rw [← key]; push_cast
  rfl

/-- The coordinates of `C = B + 1 - ℓ = (j-1)d + s + 2`. -/
lemma coord_C (hj : 1 ≤ j) (hs : s < ℓ) {c : ℕ} (hc : c ≤ Bv ℓ j s + 1 - ℓ) :
    c / (ℓ + 1) + 1 < j ∨ (c / (ℓ + 1) + 1 = j ∧ c % (ℓ + 1) ≤ s + 2) ∨
      (c / (ℓ + 1) = j ∧ c % (ℓ + 1) = 0 ∧ s + 2 = ℓ + 1) := by
  have hjd : (j - 1) * (ℓ + 1) + (ℓ + 1) = j * (ℓ + 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel hj]
  have hBv : Bv ℓ j s = j * (ℓ + 1) + s := rfl
  by_cases h : s + 2 < ℓ + 1
  · have := coord_le h (show c ≤ (j - 1) * (ℓ + 1) + (s + 2) by omega)
    omega
  · have := coord_le (by omega : 0 < ℓ + 1) (show c ≤ j * (ℓ + 1) + 0 by omega)
    have := Nat.mod_lt c (by omega : 0 < ℓ + 1)
    omega

/-- Theorem 7 for `s < ℓ`: `v(A, B, K) = 1 - D/K²` with `D = 4j/(j+1)`, and `ξ`, `η` are
optimal (played in random order). -/
theorem plateau (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j) (hs : s < ℓ) :
    IsValue (Av n ℓ j s) (Bv ℓ j s) (n + 2)
      (1 - (4 * j / (j + 1) : ℚ) / ((n + 2 : ℕ) : ℚ) ^ 2) := by
  have hd : 0 < ℓ + 1 := by omega
  have hj1 : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
  have hH1 : j ≤ 2 * ((j + 1) / 2) := by omega
  have hH2 : j ≤ 2 * (j / 2 + 1) := by omega
  refine merge_value (by omega) (ell_Av n ℓ j s) hℓ (Bv_ge hj) (xiP n ℓ j s) (etaP n ℓ j s)
    ?_ ?_ ?_ ?_ ?_
  · -- `δ_ξ(0) = 0`
    have := xiP_δ (n := n) (j := j) hs (Nat.zero_le _)
    have hp : ∀ H, psiC s ℓ H 0 0 = 0 := fun H => by unfold psiC gN; split_ifs <;> omega
    simp only [Nat.zero_div, Nat.zero_mod, hp, add_zero, Nat.cast_zero] at this
    have h0 : (xiP n ℓ j s).δ 0 * ((j + 1 : ℕ) : ℚ) = 0 := this
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h hj1.ne'
  · -- condition (a)
    intro t₁ t₂ h₁ h₂ ht
    have e₁ := xiP_δ (n := n) hs (show t₁ ≤ Bv ℓ j s by omega)
    have e₂ := xiP_δ (n := n) hs (show t₂ ≤ Bv ℓ j s by omega)
    have e₃ := xiP_δ (n := n) hs ht
    have hc := carry_of hd t₁ t₂
    have hB := coord_le (by omega : s < ℓ + 1) ht
    have k₁ := psiC_sup (H := (j + 1) / 2) (by omega : ℓ + 1 = ℓ + 1) (by omega) hH1
      (Nat.mod_lt t₁ hd) (Nat.mod_lt t₂ hd) hc hB
    have k₂ := psiC_sup (H := j / 2 + 1) (by omega : ℓ + 1 = ℓ + 1) (by omega) hH2
      (Nat.mod_lt t₁ hd) (Nat.mod_lt t₂ hd) hc hB
    refine (mul_le_mul_iff_of_pos_right hj1).1 ?_
    rw [add_mul, e₁, e₂, e₃]
    exact_mod_cast (by omega)
  · -- condition (b)
    intro c₁ c₂ h₁ h₂ hc
    have hB : Bv ℓ j s + 1 - ℓ ≤ Bv ℓ j s := by simp only [Bv]; omega
    have e₁ := etaP_y (n := n) hs (show c₁ ≤ Bv ℓ j s by omega)
    have e₂ := etaP_y (n := n) hs (show c₂ ≤ Bv ℓ j s by omega)
    have e₃ := etaP_y (n := n) hs (show c₁ + c₂ ≤ Bv ℓ j s by omega)
    have hcar := carry_of hd c₁ c₂
    have hC := coord_C hj hs hc
    have k₁ := psiC_sub (H := (j + 1) / 2) (by omega : s + 2 ≤ ℓ + 1) hH1
      (Nat.mod_lt c₁ hd) (Nat.mod_lt c₂ hd) hcar hC
    have k₂ := psiC_sub (H := j / 2 + 1) (by omega : s + 2 ≤ ℓ + 1) hH2
      (Nat.mod_lt c₁ hd) (Nat.mod_lt c₂ hd) hcar hC
    refine (mul_le_mul_iff_of_pos_right hj1).1 ?_
    rw [add_mul, e₁, e₂, e₃]
    exact_mod_cast (by omega)
  · -- `δ_ξ(B) = D`
    have := xiP_δ (n := n) (j := j) hs le_rfl
    have q1 : Bv ℓ j s / (ℓ + 1) = j := (coord_div (by omega : s < ℓ + 1)).1
    have q2 : Bv ℓ j s % (ℓ + 1) = s := (coord_div (by omega : s < ℓ + 1)).2
    rw [q1, q2] at this
    have hv : psiC s ℓ ((j + 1) / 2) j s + psiC s ℓ (j / 2 + 1) j s = 4 * j := by
      unfold psiC gN; split_ifs <;> omega
    rw [hv] at this
    push_cast at this
    rw [eq_div_iff (by positivity)]; linarith
  · -- `e_η(ℓ) = D`
    have hle := Nat.le_mul_of_pos_left (ℓ + 1) hj
    have hBv : Bv ℓ j s = j * (ℓ + 1) + s := rfl
    have hCB : Bv ℓ j s + 1 - ℓ ≤ Bv ℓ j s := by omega
    have := etaP_y (n := n) hs hCB
    rw [show Bv ℓ j s + 1 - (Bv ℓ j s + 1 - ℓ) = ℓ by omega] at this
    have hjd : (j - 1) * (ℓ + 1) + (ℓ + 1) = j * (ℓ + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hj]
    have hv : psiC s 1 ((j + 1) / 2) ((Bv ℓ j s + 1 - ℓ) / (ℓ + 1)) ((Bv ℓ j s + 1 - ℓ) % (ℓ + 1)) +
        psiC s 1 (j / 2 + 1) ((Bv ℓ j s + 1 - ℓ) / (ℓ + 1)) ((Bv ℓ j s + 1 - ℓ) % (ℓ + 1)) =
        4 * j := by
      by_cases h : s + 2 < ℓ + 1
      · rw [show Bv ℓ j s + 1 - ℓ = (j - 1) * (ℓ + 1) + (s + 2) by omega,
          (coord_div h).1, (coord_div h).2]
        unfold psiC gN; split_ifs <;> omega
      · rw [show Bv ℓ j s + 1 - ℓ = j * (ℓ + 1) + 0 by omega,
          (coord_div (by omega : 0 < ℓ + 1)).1, (coord_div (by omega : 0 < ℓ + 1)).2]
        simp only [psiC, gN_zero_right]
        split_ifs <;> first | omega | contradiction
    rw [hv] at this
    push_cast at this
    rw [eq_div_iff (by positivity)]; linarith

end Blotto
