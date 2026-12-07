import Blotto.Shortfall
import Blotto.Step

/-!
# Item B4, part 2: tools for the proof of Theorem 7

* `gN v t = 2[v < t] + [v = t]`, the function `g` of Section 7, so that `1 - sgn(a - t) = g(a, t)`;
* the coordinates `t = qd + r` with `0 ≤ r < d`, in which every function of Section 7 has a closed
  form without products of variables;
* sums of `g` over arithmetic progressions (`sum_prog`);
* mixed strategies over partitions with two special parts and `n` equal parts (`Mixed.of2`), and
  their shortfall functions.
-/

namespace Blotto

open Finset

lemma ite_T {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

lemma ite_F {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

/-- `g(v, t) = 2[v < t] + [v = t]`. -/
def gN (v t : ℕ) : ℕ := if v < t then 2 else if v = t then 1 else 0

lemma one_sub_sign_gN (a t : ℕ) : 1 - (Int.sign ((a : ℤ) - t) : ℚ) = gN a t := by
  rw [sign_eq]; unfold gN
  split_ifs <;> norm_num <;> omega

lemma gN_zero_right (v : ℕ) : gN v 0 = if v = 0 then 1 else 0 := by
  unfold gN; split_ifs <;> omega

lemma gN_eq_zero {v t : ℕ} (h : t < v) : gN v t = 0 := by
  unfold gN; split_ifs <;> omega

/-- Reflection: `g(B + 1 - c, b) = g(B + 1 - b, c)` for `b ≤ B` and `c ≤ B + 1`. -/
lemma gN_refl {B b c : ℕ} (hb : b ≤ B) (hc : c ≤ B + 1) : gN (B + 1 - c) b = gN (B + 1 - b) c := by
  unfold gN; split_ifs <;> omega

lemma mul_add_lt {k q c r d : ℕ} (hkq : k < q) (hc : c < d) : k * d + c < q * d + r := by
  have : (k + 1) * d ≤ q * d := Nat.mul_le_mul_right d hkq
  rw [add_mul, one_mul] at this; omega

/-- `g` in coordinates. -/
lemma gN_coord {k q c r d : ℕ} (hc : c < d) (hr : r < d) :
    gN (k * d + c) (q * d + r) = if k < q then 2 else if k = q then gN c r else 0 := by
  rcases lt_trichotomy k q with h | rfl | h
  · have := mul_add_lt (r := r) h hc
    simp only [gN, this, h, ↓reduceIte]
  · simp [gN]
  · have := mul_add_lt (r := c) h hr
    simp only [gN, show ¬ k * d + c < q * d + r by omega, show k * d + c ≠ q * d + r by omega,
      show ¬ k < q by omega, show k ≠ q by omega, ↓reduceIte]

/-- `∑_{i<n} wᵢ g((a+i)d + c, qd + r)` in closed form. -/
lemma sum_prog (w : ℕ → ℕ) (a n c d q r : ℕ) (hc : c < d) (hr : r < d) :
    ∑ i ∈ range n, w i * gN ((a + i) * d + c) (q * d + r) =
      if q < a then 0
      else if q < a + n then 2 * ∑ i ∈ range (q - a), w i + w (q - a) * gN c r
      else 2 * ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ, ih, gN_coord hc hr]
    by_cases h1 : q < a
    · simp only [h1, show ¬ a + n < q by omega, show a + n ≠ q by omega, ↓reduceIte]; ring
    by_cases h2 : q < a + n
    · simp only [h1, h2, show ¬ a + n < q by omega, show a + n ≠ q by omega,
        show q < a + (n + 1) by omega, ↓reduceIte]
      ring
    by_cases h3 : q = a + n
    · subst h3
      simp only [h1, h2, ↓reduceIte, show a + n < a + (n + 1) by omega,
        Nat.add_sub_cancel_left]
    · simp only [h1, h2, show a + n < q by omega, ↓reduceIte, show ¬ q < a + (n + 1) by omega,
        sum_range_succ]
      ring

/-! ### Coordinates -/

lemma coord_div {d j s : ℕ} (hs : s < d) : (j * d + s) / d = j ∧ (j * d + s) % d = s := by
  have hd : 0 < d := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hs, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

lemma coord_eq {d : ℕ} (t : ℕ) : t = t / d * d + t % d := by
  have := Nat.div_add_mod t d; rw [mul_comm] at this; omega

lemma coord_add {d : ℕ} (hd : 0 < d) (t₁ t₂ : ℕ) :
    (t₁ % d + t₂ % d < d ∧ (t₁ + t₂) / d = t₁ / d + t₂ / d ∧
        (t₁ + t₂) % d = t₁ % d + t₂ % d) ∨
      (d ≤ t₁ % d + t₂ % d ∧ (t₁ + t₂) / d = t₁ / d + t₂ / d + 1 ∧
        (t₁ + t₂) % d + d = t₁ % d + t₂ % d) := by
  have h1 := Nat.mod_lt t₁ hd
  have h2 := Nat.mod_lt t₂ hd
  rw [Nat.add_div hd, Nat.add_mod]
  by_cases h : d ≤ t₁ % d + t₂ % d
  · right
    refine ⟨h, by simp [h], ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · left
    exact ⟨by omega, by simp [h], Nat.mod_eq_of_lt (by omega)⟩

lemma coord_le {d j s t : ℕ} (hs : s < d) (ht : t ≤ j * d + s) :
    t / d < j ∨ (t / d = j ∧ t % d ≤ s) := by
  have hd : 0 < d := by omega
  have h1 : t / d ≤ j := by
    have := Nat.div_le_div_right (c := d) ht
    rwa [(coord_div hs).1] at this
  have h2 := coord_eq (d := d) t
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [h] at h2; omega

lemma coord_pos {d t : ℕ} (ht : 1 ≤ t) : 1 ≤ t / d ∨ 1 ≤ t % d := by
  by_contra h
  push Not at h
  have h0 : t / d = 0 := Nat.lt_one_iff.mp h.1
  have h0' : t % d = 0 := Nat.lt_one_iff.mp h.2
  have := coord_eq (d := d) t
  rw [h0, h0', zero_mul] at this; omega

/-! ### Strategies with two special parts -/

/-- The partition `(x, y, zⁿ)` of `x + y + nz` into `n + 2` parts. -/
def part2 (n x y z : ℕ) : Fin (n + 2) → ℕ := Fin.cons x (Fin.cons y fun _ => z)

lemma sum_part2 {M : Type*} [AddCommMonoid M] (n x y z : ℕ) (F : ℕ → M) :
    ∑ k, F (part2 n x y z k) = F x + F y + n • F z := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [part2, add_assoc]

lemma list_range_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The mixed strategy playing `(xᵢ, yᵢ, zⁿ)` with probability `wᵢ/W` for `i < N`. -/
def Mixed.of2 (n N z A : ℕ) (x y w : ℕ → ℕ) (W : ℕ)
    (halloc : ∀ i < N, x i + y i + n * z = A) (hW : ∑ i ∈ range N, w i = W) (hW0 : 0 < W) :
    Mixed (n + 2) A where
  supp := (List.range N).map fun i => (part2 n (x i) (y i) z, (w i : ℚ) / W)
  alloc := by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    change ∑ k, part2 n (x i) (y i) z k = A
    have := sum_part2 n (x i) (y i) z id
    simp only [id, smul_eq_mul] at this
    rw [this]; exact halloc i hi
  nonneg := by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    positivity
  total := by
    rw [List.map_map, list_range_sum]
    simp only [Function.comp_apply]
    rw [← sum_div]
    have : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
    rw [div_eq_one_iff_eq this]
    exact_mod_cast hW

section of2

variable {n N z A : ℕ} {x y w : ℕ → ℕ} {W : ℕ} {halloc : ∀ i < N, x i + y i + n * z = A}
  {hW : ∑ i ∈ range N, w i = W} {hW0 : 0 < W}

/-- `W δ(t) = ∑ᵢ wᵢ (g(xᵢ, t) + g(yᵢ, t) + n g(z, t))`. -/
lemma Mixed.δ_of2 (t : ℕ) :
    (Mixed.of2 n N z A x y w W halloc hW hW0).δ t * W =
      ∑ i ∈ range N, (w i : ℚ) * (gN (x i) t + gN (y i) t + n * gN z t) := by
  have hW' : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
  unfold Mixed.δ
  rw [wavg_one_sub _ (Mixed.of2 n N z A x y w W halloc hW hW0).total
    (fun a k => (Int.sign ((a k : ℤ) - t) : ℚ))]
  simp only [Mixed.of2, List.map_map, list_range_sum, Function.comp_apply, one_sub_sign_gN]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_part2 n (x i) (y i) z (fun v => (gN v t : ℚ)), nsmul_eq_mul]
  field_simp

/-- `W e(t) = ∑ᵢ wᵢ (g(t, xᵢ) + g(t, yᵢ) + n g(t, z))`. -/
lemma Mixed.e_of2 (t : ℕ) :
    (Mixed.of2 n N z A x y w W halloc hW hW0).e t * W =
      ∑ i ∈ range N, (w i : ℚ) * (gN t (x i) + gN t (y i) + n * gN t z) := by
  have hW' : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
  unfold Mixed.e
  rw [wavg_one_sub _ (Mixed.of2 n N z A x y w W halloc hW hW0).total
    (fun b l => (Int.sign ((t : ℤ) - b l) : ℚ))]
  simp only [Mixed.of2, List.map_map, list_range_sum, Function.comp_apply, one_sub_sign_gN]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_part2 n (x i) (y i) z (fun v => (gN t v : ℚ)), nsmul_eq_mul]
  field_simp

end of2

end Blotto
