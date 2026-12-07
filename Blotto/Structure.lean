import Blotto.EdgeConfig

/-!
# Proposition 22 in full: the structure of the optimal strategies of A in case (III)

In case (III) with `B = 2N - 1` and `C = B + 2w + 2` (`1 ≤ w`, `2w + 2 ≤ N`, so `C` is odd
and `B + 4 ≤ C < 3(B+1)/2`), a strategy `ξ` of A with parts in `[1, B+1]` has the marginal
`aₖ = M_ξ(2k-1)` on the odd deficits and `bⱼ = M_ξ(2j)` on the even ones.

(a) If `∑ₗ δ_ξ(bₗ) ≤ D` for every partition `b` of `B`, then every pure strategy of positive
probability has one odd and one even deficit or three odd deficits, with sum `C`, and
`aₖ = A₀ + b_{N+1-k}` (`2 ≤ k ≤ N-1`), `a₁ = 2a_N - A₀` (no assumption on `a_N`).

(b) Conversely, these conditions give `δ_ξ(s) + δ_ξ(B-s) = δ_ξ(B) = D` for `s ∈ [0, B]`,
`s ≠ 1, B-1`, and, with superadditivity, `∑ₗ δ_ξ(bₗ) ≤ D` for every partition `b` of `B`.

The proof compares `ξ` with B's strategy `η_low` of Proposition 12 in both ways (Lemma 4).
-/

namespace Blotto

open Finset

/-! ### Pure strategies -/

/-- The positive deficits of `c` are one odd and one even, or three odd. -/
def PureShape {K : ℕ} (c : Fin K → ℕ) : Prop :=
  ((univ.filter fun k => 0 < c k).card = 2 ∧
      (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card = 1) ∨
    ((univ.filter fun k => 0 < c k).card = 3 ∧
      (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card = 0)

/-- Deficits in `[0, B]` with odd sum `C > B`: the number `P` of positive deficits plus the
number `Q` of positive even deficits is at least 3, with equality exactly for `PureShape`. -/
lemma pq_ge {K B C : ℕ} (c : Fin K → ℕ) (hc : ∀ k, c k ≤ B) (hS : ∑ k, c k = C)
    (hC : C % 2 = 1) (hCB : B < C) :
    3 ≤ (univ.filter fun k => 0 < c k).card +
        (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card ∧
      ((univ.filter fun k => 0 < c k).card +
          (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card = 3 ↔ PureShape c) := by
  rw [PureShape, card_filter, card_filter]
  set p := ∑ k, (if 0 < c k then 1 else 0) with hpdef
  set q := ∑ k, (if 0 < c k ∧ c k % 2 = 0 then 1 else 0) with hqdef
  have hp : ∑ k, c k ≤ B * p := by
    rw [hpdef, mul_sum]
    exact sum_le_sum fun k _ => by have := hc k; split_ifs <;> omega
  have hp2 : 2 ≤ p := by
    by_contra h
    have := Nat.mul_le_mul_left B (show p ≤ 1 by omega)
    omega
  have hpar : ∑ k, c k % 2 + q = p := by
    rw [hqdef, hpdef, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> omega
  have hmod : (∑ k, c k) % 2 = (∑ k, c k % 2) % 2 := Finset.sum_nat_mod _ _ _
  constructor
  · omega
  · constructor
    · intro h; omega
    · intro h; omega

/-! ### The two-way identity against `η_low` -/

/-- For `c ≤ B = 2n + 1`, `n(n+1) y_low(c) = (2n-1)c + [c ≥ 1] + [c ≥ 1, c even]` exactly. -/
lemma etaLow_y_eq (m n : ℕ) (hn : 1 ≤ n) {c : ℕ} (hc : c ≤ 2 * n + 1) :
    (etaLow m n hn).y c * (n * (n + 1) : ℕ) = (LLow n c : ℚ) := by
  unfold etaLow
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [etaOdd_zero]; simp [LLow]
  · rw [etaOdd_y hc]
    have := low_Y hn hc0 hc
    have h2 : (2 * n - 1) * c + c = 2 * (n * c) := by
      rw [← Nat.succ_mul, show (2 * n - 1).succ = 2 * n by omega, mul_assoc]
    have key : Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wLow n) c = LLow n c := by
      unfold LLow; split_ifs at this ⊢ <;> omega
    exact_mod_cast key

/-- `∑_{v=1}^B M_ξ(v) F(v) = E_ξ ∑ₖ F(cₖ)` with the deficits `cₖ = B + 1 - aₖ`, for `F(0) = 0`. -/
lemma M_wsum {K A B : ℕ} (ξ : Mixed K A)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1) (F : ℕ → ℚ) (hF : F 0 = 0) :
    ∑ v ∈ Icc 1 B, ξ.M B v * F v = (ξ.supp.map fun p => p.2 * ∑ k, F (B + 1 - p.1 k)).sum := by
  unfold Mixed.M
  simp only [← List.sum_map_mul_right]
  rw [sum_list_comm]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [sum_eq_count (B := B) (fun k => B + 1 - p.1 k) (fun k => by have := hparts p hp k; omega) F hF,
    mul_sum]
  refine sum_congr rfl fun v hv => ?_
  simp only [mem_Icc] at hv
  have e : (univ.filter fun k => p.1 k + v = B + 1) = univ.filter fun k => B + 1 - p.1 k = v := by
    ext k; simp only [mem_filter, mem_univ, true_and]; have := hparts p hp k; omega
  rw [e]; ring

lemma Mixed.δ_zero' {K A B : ℕ} (ξ : Mixed K A)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1) : ξ.δ 0 = 0 := by
  rw [ξ.δ_eq_Phi hparts (Nat.zero_le B), Phi_zero]

/-- The two ways of computing `E_ξ E_{η_low} S` (Lemma 4), multiplied by `n(n+1)`:
`∑ₛ w_low(s) (δ_ξ(B-s) + δ_ξ(s)) = E_ξ ∑ₖ n(n+1) y_low(cₖ)`. -/
lemma twoways {m n A : ℕ} (hn : 1 ≤ n) (ξ : Mixed (m + 2) A)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ 2 * n + 1 + 1) :
    ∑ s ∈ range (n + 1), (wLow n s : ℚ) * (ξ.δ (2 * n + 1 - s) + ξ.δ s) =
      (ξ.supp.map fun p => p.2 * ∑ k, (LLow n (2 * n + 1 + 1 - p.1 k) : ℚ)).sum := by
  set η := etaLow m n hn with hη
  have hsw := sum_swap ξ.supp η.supp fun a b => (SL a b : ℚ)
  change (ξ.supp.map fun p => p.2 * η.lloss p.1).sum =
    (η.supp.map fun q => q.2 * ξ.lgain q.1).sum at hsw
  simp only [Mixed.lloss_eq, Mixed.lgain_eq, mul_sub, sum_map_sub', sum_wavg_const _ ξ.total,
    sum_wavg_const _ η.total] at hsw
  have hW : (0 : ℚ) < ((n * (n + 1) : ℕ) : ℚ) := by positivity
  have hL : (η.supp.map fun q => q.2 * ∑ l, ξ.δ (q.1 l)).sum * ((n * (n + 1) : ℕ) : ℚ) =
      ∑ s ∈ range (n + 1), (wLow n s : ℚ) * (ξ.δ (2 * n + 1 - s) + ξ.δ s) := by
    simp only [hη, etaLow, etaOdd, Mixed.of2, List.map_map, Function.comp_def, list_range_sum,
      sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_part2 m (xO n s) s 0 ξ.δ, ξ.δ_zero' hparts]
    dsimp only [xO]
    rw [smul_zero, add_zero]
    field_simp
  have hR : (ξ.supp.map fun p => p.2 * ∑ k, η.e (p.1 k)).sum * ((n * (n + 1) : ℕ) : ℚ) =
      (ξ.supp.map fun p => p.2 * ∑ k, (LLow n (2 * n + 1 + 1 - p.1 k) : ℚ)).sum := by
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [η.e_eq_y, hη, etaLow_y_eq m n hn (by have := hparts p hp k; omega)]
  rw [← hL, ← hR]
  congr 1
  linarith

/-- `∑ₖ (2n-1)cₖ + [cₖ ≥ 1] + [cₖ ≥ 1, cₖ even] = (2n-1) ∑ₖ cₖ + P + Q`. -/
lemma sum_LLow {K : ℕ} (n : ℕ) (c : Fin K → ℕ) :
    ∑ k, LLow n (c k) = (2 * n - 1) * ∑ k, c k + (univ.filter fun k => 0 < c k).card +
      (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card := by
  rw [card_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold LLow
  split_ifs <;> omega

/-- The deficits of an allocation of `K(B+1) - C` with parts in `[1, B+1]` add up to `C`. -/
lemma sum_deficits {K B C : ℕ} (hCK : C ≤ K * (B + 1)) {a : Fin K → ℕ}
    (ha : IsAlloc (K * (B + 1) - C) a) (h : ∀ k, 1 ≤ a k ∧ a k ≤ B + 1) :
    ∑ k, (B + 1 - a k) = C := by
  have e : ∑ k, (B + 1 - a k) + ∑ k, a k = K * (B + 1) := by
    rw [← sum_add_distrib, sum_congr rfl fun k _ => Nat.sub_add_cancel (h k).2]
    simp
  rw [ha] at e
  omega

/-! ### Increments of `Φ` -/

section incr

variable {B : ℕ} {μ : ℕ → ℚ}

/-- Lemma 5 in the form `Φ(x) = Φ(y) + μ(u) + μ(v)` with `y = x - 1`, `u = B + 1 - x`,
`v = B + 2 - x`. -/
lemma stepE22 (hμ : ∀ v, v ∉ Icc 1 B → μ v = 0) {x y u v : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ B + 1)
    (hy : y + 1 = x) (hu : u = B + 1 - x) (hv : v = B + 2 - x) :
    Phi B μ x = Phi B μ y + μ u + μ v := by
  have := Phi_step μ hμ hx1 hx2
  rw [show x - 1 = y by omega, ← hu, ← hv] at this
  linarith

/-- The conditions `d(s) = d(B+1-s)` for `3 ≤ s ≤ B - 2` and `d(1) + d(2) = d(B-1) + d(B)` on the
increments `d(x) = μ(B+1-x) + μ(B+2-x)` of `Φ_μ` (with `μ(B+1) = 0`). -/
def DSym (B : ℕ) (μ : ℕ → ℚ) : Prop :=
  (∀ u, 3 ≤ u → u + 2 ≤ B → μ u + μ (u + 1) = μ (B + 1 - u) + μ (B + 2 - u)) ∧
    μ (B - 1) + 2 * μ B = μ 1 + 2 * μ 2 + μ 3

lemma two_end22 (hμ : ∀ v, v ∉ Icc 1 B → μ v = 0) (hB : 5 ≤ B) :
    Phi B μ 2 + Phi B μ (B - 2) - Phi B μ B = μ (B - 1) + 2 * μ B - (μ 1 + 2 * μ 2 + μ 3) := by
  have s1 := stepE22 hμ (x := 1) (y := 0) (u := B) (v := B + 1) le_rfl (by omega) rfl rfl rfl
  have s2 := stepE22 hμ (x := 2) (y := 1) (u := B - 1) (v := B) (by omega) (by omega) rfl
    (by omega) (by omega)
  have s3 := stepE22 hμ (x := B) (y := B - 1) (u := 1) (v := 2) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s4 := stepE22 hμ (x := B - 1) (y := B - 2) (u := 2) (v := 3) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h0 := Phi_zero B μ
  have h1 : μ (B + 1) = 0 := hμ _ (by simp)
  linarith

/-- The symmetry `δ(s) + δ(B-s) = δ(B)` (`s ≠ 1, B-1`) gives `DSym`. -/
lemma DSym_of_sym (hμ : ∀ v, v ∉ Icc 1 B → μ v = 0) (hB : 5 ≤ B)
    (h : ∀ s ≤ B, s ≠ 1 → s ≠ B - 1 → Phi B μ s + Phi B μ (B - s) = Phi B μ B) : DSym B μ := by
  refine ⟨fun u hu1 hu2 => ?_, ?_⟩
  · have e1 := h (B + 1 - u) (by omega) (by omega) (by omega)
    have e2 := h (B - u) (by omega) (by omega) (by omega)
    rw [show B - (B + 1 - u) = u - 1 by omega] at e1
    rw [show B - (B - u) = u by omega] at e2
    have s1 := stepE22 hμ (x := B + 1 - u) (y := B - u) (u := u) (v := u + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have s2 := stepE22 hμ (x := u) (y := u - 1) (u := B + 1 - u) (v := B + 2 - u) (by omega)
      (by omega) (by omega) rfl rfl
    linarith
  · have := two_end22 hμ hB
    have e := h 2 (by omega) (by omega) (by omega)
    linarith

/-- Conversely, `DSym` gives the symmetry. -/
lemma sym_of_DSym (hμ : ∀ v, v ∉ Icc 1 B → μ v = 0) (hB : 5 ≤ B) (h : DSym B μ) :
    ∀ s ≤ B, s ≠ 1 → s ≠ B - 1 → Phi B μ s + Phi B μ (B - s) = Phi B μ B := by
  have mid : ∀ s, 2 ≤ s → s + 2 ≤ B → Phi B μ s + Phi B μ (B - s) = Phi B μ B := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      have := two_end22 hμ hB
      linarith [h.2]
    | succ s hs ih =>
      intro hsB
      have ih := ih (by omega)
      have s1 := stepE22 hμ (x := s + 1) (y := s) (u := B - s) (v := B + 1 - s) (by omega)
        (by omega) rfl (by omega) (by omega)
      have s2 := stepE22 hμ (x := B - s) (y := B - (s + 1)) (u := s + 1) (v := s + 2) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have e := h.1 (s + 1) (by omega) (by omega)
      rw [show B + 1 - (s + 1) = B - s by omega, show B + 2 - (s + 1) = B + 1 - s by omega,
        show s + 1 + 1 = s + 2 by omega] at e
      linarith
  intro s hs h1 h2
  rcases Nat.lt_or_ge s 2 with h0 | h0
  · obtain rfl : s = 0 := by omega
    rw [Phi_zero, Nat.sub_zero, zero_add]
  rcases Nat.lt_or_ge (s + 2) (B + 1) with h3 | h3
  · exact mid s h0 (by omega)
  · obtain rfl : s = B := by omega
    rw [Nat.sub_self, Phi_zero, add_zero]

end incr

/-! ### The identity (22.1) -/

/-- `μ(2k-1) = A + μ(2(N+1-k))` for `2 ≤ k ≤ N-1` and `μ(1) = 2μ(2N-1) - A`. -/
def Ident22 (N : ℕ) (μ : ℕ → ℚ) (A : ℚ) : Prop :=
  (∀ k, 2 ≤ k → k ≤ N - 1 → μ (2 * k - 1) = A + μ (2 * (N + 1 - k))) ∧
    μ 1 = 2 * μ (2 * N - 1) - A

lemma ident_of_DSym {N B : ℕ} {μ : ℕ → ℚ} (hB : B + 1 = 2 * N) (hN : 4 ≤ N) (h2 : μ 2 = 0)
    (h : DSym B μ) : Ident22 N μ (μ 3 - μ (2 * N - 2)) := by
  have G : ∀ k, 2 ≤ k → k ≤ N - 1 →
      μ (2 * k - 1) - μ (2 * (N + 1 - k)) = μ 3 - μ (2 * N - 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [show 2 * 2 - 1 = 3 by rfl, show 2 * (N + 1 - 2) = 2 * N - 2 by omega]
    | succ k hk ih =>
      intro hkN
      have ih := ih (by omega)
      have e1 := h.1 (2 * k) (by omega) (by omega)
      have e2 := h.1 (2 * k - 1) (by omega) (by omega)
      rw [show 2 * k - 1 + 1 = 2 * k by omega, show B + 1 - (2 * k - 1) = B + 2 - 2 * k by omega,
        show B + 2 - (2 * k - 1) = B + 3 - 2 * k by omega] at e2
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (N + 1 - (k + 1)) = B + 1 - 2 * k by omega]
      rw [show 2 * (N + 1 - k) = B + 3 - 2 * k by omega] at ih
      linarith
  refine ⟨fun k h1 h2 => by linarith [G k h1 h2], ?_⟩
  have e := h.2
  rw [show B - 1 = 2 * N - 2 by omega, show B = 2 * N - 1 by omega] at e
  linarith

lemma DSym_of_ident {N B : ℕ} {μ : ℕ → ℚ} {A : ℚ} (hB : B + 1 = 2 * N) (hN : 4 ≤ N)
    (h2 : μ 2 = 0) (h : Ident22 N μ A) : DSym B μ := by
  refine ⟨fun u hu1 hu2 => ?_, ?_⟩
  · rcases Nat.even_or_odd' u with ⟨m, rfl | rfl⟩
    · have e1 := h.1 (m + 1) (by omega) (by omega)
      have e2 := h.1 (N + 1 - m) (by omega) (by omega)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (N + 1 - (m + 1)) = B + 1 - 2 * m by omega] at e1
      rw [show 2 * (N + 1 - m) - 1 = B + 2 - 2 * m by omega,
        show 2 * (N + 1 - (N + 1 - m)) = 2 * m by omega] at e2
      linarith
    · have e1 := h.1 (m + 1) (by omega) (by omega)
      have e2 := h.1 (N - m) (by omega) (by omega)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (N + 1 - (m + 1)) = B + 2 - (2 * m + 1) by omega] at e1
      rw [show 2 * (N - m) - 1 = B + 1 - (2 * m + 1) by omega,
        show 2 * (N + 1 - (N - m)) = 2 * m + 1 + 1 by omega] at e2
      linarith
  · have e1 := h.1 2 (by omega) (by omega)
    have e2 := h.2
    rw [show 2 * 2 - 1 = 3 by rfl, show 2 * (N + 1 - 2) = B - 1 by omega] at e1
    rw [show 2 * N - 1 = B by omega] at e2
    linarith

/-! ### `A* = A₀` -/

lemma sum_split_oe (M : ℕ) (g : ℕ → ℚ) :
    ∑ v ∈ Icc 1 (2 * M + 1), g v =
      ∑ k ∈ Icc 1 (M + 1), g (2 * k - 1) + ∑ j ∈ Icc 1 M, g (2 * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring,
      sum_Icc_succ_top (show 1 ≤ 2 * M + 1 + 1 + 1 by omega),
      sum_Icc_succ_top (show 1 ≤ 2 * M + 1 + 1 by omega), ih,
      sum_Icc_succ_top (show 1 ≤ M + 1 + 1 by omega) (fun k => g (2 * k - 1)),
      sum_Icc_succ_top (show 1 ≤ M + 1 by omega) (fun j => g (2 * j))]
    have a1 : 2 * (M + 1 + 1) - 1 = 2 * M + 1 + 1 + 1 := by omega
    have a2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    simp only [a1, a2]
    ring

lemma sum_Icc_one {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 M, f k = f 1 + ∑ k ∈ Icc 2 M, f k := by
  rw [← insert_Icc_add_one_left_eq_Icc hM, sum_insert (by simp)]
  rfl

lemma sum_Icc_ends {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 (M + 1), f k = f 1 + ∑ k ∈ Icc 2 M, f k + f (M + 1) := by
  rw [sum_Icc_succ_top (by omega), sum_Icc_one hM]

lemma sum_reflect (M : ℕ) (F : ℕ → ℕ → ℚ) :
    ∑ k ∈ Icc 2 M, F k (M + 2 - k) = ∑ j ∈ Icc 2 M, F (M + 2 - j) j := by
  refine sum_nbij' (fun k => M + 2 - k) (fun k => M + 2 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro k hk
    simp only [mem_Icc] at hk
    rw [show M + 2 - (M + 2 - k) = k by omega]

lemma sum_Icc2_one (M : ℕ) (hM : 1 ≤ M) : ∑ _k ∈ Icc 2 M, (1 : ℚ) = M - 1 := by
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  push_cast; ring

lemma sum_Icc2_odd (M : ℕ) (hM : 1 ≤ M) : ∑ k ∈ Icc 2 M, (2 * (k : ℚ) - 1) = M ^ 2 - 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- From (22.1) with some `A`, `μ(2) = 0`, the expected number of deficits
(`∑ μ(v)(1 + [v even]) = 3`) and their expected sum (`∑ v μ(v) = C`), `A = A₀`. -/
lemma Astar_eq {N w : ℕ} {μ : ℕ → ℚ} {A : ℚ} (hN : 4 ≤ N) (hid : Ident22 N μ A) (h2 : μ 2 = 0)
    (hS1 : ∑ v ∈ Icc 1 (2 * N - 1), μ v * (1 + if v % 2 = 0 then 1 else 0) = 3)
    (hS2 : ∑ v ∈ Icc 1 (2 * N - 1), μ v * v = 2 * N + 2 * w + 1) :
    A = Config.A0 w N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega, sum_split_oe] at hS1 hS2
  set T0 := ∑ j ∈ Icc 2 M, μ (2 * j)
  set T1 := ∑ j ∈ Icc 2 M, (j : ℚ) * μ (2 * j)
  have hmid : ∀ k ∈ Icc 2 M, μ (2 * k - 1) = A + μ (2 * (M + 2 - k)) := fun k hk => by
    simp only [mem_Icc] at hk
    rw [hid.1 k hk.1 (by omega)]
  have o1 : ∑ k ∈ Icc 1 (M + 1), μ (2 * k - 1) * (1 + if (2 * k - 1) % 2 = 0 then 1 else 0) =
      μ 1 + ((M : ℚ) - 1) * A + T0 + μ (2 * M + 1) := by
    rw [sum_Icc_ends hM]
    have e : ∑ k ∈ Icc 2 M, μ (2 * k - 1) * (1 + if (2 * k - 1) % 2 = 0 then 1 else 0) =
        ∑ k ∈ Icc 2 M, (A * 1 + (fun k j => μ (2 * j)) k (M + 2 - k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [hmid k hk]; simp only [mem_Icc] at hk; rw [ite_F (by omega)]; ring
    rw [e, sum_add_distrib, ← mul_sum, sum_Icc2_one M hM, sum_reflect M (fun k j => μ (2 * j))]
    rw [ite_F (by omega), ite_F (by omega), show 2 * 1 - 1 = 1 by rfl,
      show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
    ring
  have e1 : ∑ j ∈ Icc 1 M, μ (2 * j) * (1 + if 2 * j % 2 = 0 then 1 else 0) = 2 * T0 := by
    rw [sum_Icc_one hM, show 2 * 1 = 2 by rfl, h2, mul_sum]
    simp only [zero_mul, zero_add]
    exact sum_congr rfl fun j _ => by rw [ite_T (by omega)]; ring
  have o2 : ∑ k ∈ Icc 1 (M + 1), μ (2 * k - 1) * ((2 * k - 1 : ℕ) : ℚ) =
      μ 1 + ((M : ℚ) ^ 2 - 1) * A + ((2 * M + 3) * T0 - 2 * T1) +
        μ (2 * M + 1) * (2 * M + 1) := by
    rw [sum_Icc_ends hM]
    have e : ∑ k ∈ Icc 2 M, μ (2 * k - 1) * ((2 * k - 1 : ℕ) : ℚ) =
        ∑ k ∈ Icc 2 M, (A * (2 * (k : ℚ) - 1) +
          (fun k j => (2 * (k : ℚ) - 1) * μ (2 * j)) k (M + 2 - k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [hmid k hk]; simp only [mem_Icc] at hk
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, sum_add_distrib, ← mul_sum, sum_Icc2_odd M hM,
      sum_reflect M (fun k j => (2 * (k : ℚ) - 1) * μ (2 * j))]
    have e2 : ∑ j ∈ Icc 2 M, (2 * ((M + 2 - j : ℕ) : ℚ) - 1) * μ (2 * j) =
        (2 * M + 3) * T0 - 2 * T1 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e2, show 2 * 1 - 1 = 1 by rfl, show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
    push_cast; ring
  have e2 : ∑ j ∈ Icc 1 M, μ (2 * j) * ((2 * j : ℕ) : ℚ) = 2 * T1 := by
    rw [sum_Icc_one hM, show 2 * 1 = 2 by rfl, h2, mul_sum]
    simp only [zero_mul, zero_add]
    exact sum_congr rfl fun j _ => by push_cast; ring
  rw [o1, e1] at hS1
  rw [o2, e2] at hS2
  have ha1 := hid.2
  rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega] at ha1
  have key : A * ((M : ℚ) * (M + 1)) = 6 * w := by
    push_cast at hS2
    linear_combination (3 : ℚ) * hS2 - (2 * (M : ℚ) + 3) * hS1 + 2 * (M : ℚ) * ha1
  unfold Config.A0
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hM1 : (M : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  rw [show (M : ℚ) + 1 - 1 = M by ring]
  field_simp
  linarith

/-! ### Proposition 22 -/

/-- `P + Q`: the number of positive deficits plus the number of positive even deficits. -/
def pqCount {K : ℕ} (c : Fin K → ℕ) : ℕ :=
  (univ.filter fun k => 0 < c k).card + (univ.filter fun k => 0 < c k ∧ c k % 2 = 0).card

/-- If `P + Q = 3`, no deficit equals 2 (its partner would exceed `B`). -/
lemma no_two {K B C : ℕ} (c : Fin K → ℕ) (hc : ∀ k, c k ≤ B) (hS : ∑ k, c k = C)
    (hCB : B + 3 ≤ C) (h3 : pqCount c = 3) (k : Fin K) : c k ≠ 2 := by
  intro hk
  unfold pqCount at h3
  rw [card_filter, card_filter] at h3
  have hb : ∑ j, (c j + (B - 2) * (if j = k then 1 else 0)) ≤
      ∑ j, B * (if 0 < c j then 1 else 0) :=
    sum_le_sum fun j _ => by
      have := hc j
      by_cases hj : j = k
      · subst hj; rw [ite_T rfl, ite_T (by omega)]; omega
      · rw [ite_F hj]; split_ifs <;> omega
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq', hS] at hb
  simp only [mem_univ, ite_true] at hb
  have hq : 1 ≤ ∑ j, (if 0 < c j ∧ c j % 2 = 0 then 1 else 0) := by
    calc 1 = (if 0 < c k ∧ c k % 2 = 0 then 1 else 0) := by rw [ite_T (by omega)]
      _ ≤ _ := single_le_sum (f := fun j => if 0 < c j ∧ c j % 2 = 0 then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ k)
  have hck := hc k
  have : ∑ j, (if 0 < c j then 1 else 0) ≤ 2 := by omega
  have := Nat.mul_le_mul_left B this
  omega

/-- A weighted average that is at most a lower bound of its terms equals it at every term of
positive weight. -/
lemma eq_of_wavg_le {α : Type*} (L : List (α × ℚ)) (hn : ∀ p ∈ L, 0 ≤ p.2)
    (h1 : (L.map Prod.snd).sum = 1) (c : ℚ) (f : α → ℚ) (h : ∀ p ∈ L, c ≤ f p.1)
    (hs : (L.map fun p => p.2 * f p.1).sum ≤ c) : ∀ p ∈ L, 0 < p.2 → f p.1 = c := by
  intro p hp hp2
  have e : (L.map fun p => p.2 * (f p.1 - c)).sum = (L.map fun p => p.2 * f p.1).sum - c := by
    simp only [mul_sub, sum_map_sub', sum_wavg_const _ h1]
  have hle := List.single_le_sum (l := L.map fun p => p.2 * (f p.1 - c))
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hn q hq) (by linarith [h q hq]))
    _ (List.mem_map_of_mem (f := fun p => p.2 * (f p.1 - c)) hp)
  have h0 : p.2 * (f p.1 - c) ≤ 0 := by linarith
  have := h p hp
  nlinarith

lemma wLow_pos {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) (hs1 : s ≠ 1) : 0 < wLow n s := by
  unfold wLow; split_ifs <;> omega

section main

variable {m n : ℕ}

/-- The two-way identity for a strategy of A with parts in `[1, B+1]` and deficit sum `C`:
`∑ₛ w_low(s) (δ(B-s) + δ(s)) = (2n-1)C + E_ξ (P + Q)`. -/
lemma p22_core {A : ℕ} (hn : 1 ≤ n) (ξ : Mixed (m + 2) A) (C : ℕ)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ 2 * n + 1 + 1)
    (hsum : ∀ p ∈ ξ.supp, ∑ k, (2 * n + 1 + 1 - p.1 k) = C) :
    ∑ s ∈ range (n + 1), (wLow n s : ℚ) * (ξ.δ (2 * n + 1 - s) + ξ.δ s) =
      (((2 * n - 1) * C : ℕ) : ℚ) +
        (ξ.supp.map fun p => p.2 * ((pqCount fun k => 2 * n + 1 + 1 - p.1 k : ℕ) : ℚ)).sum := by
  rw [twoways hn ξ hparts]
  have : ∀ p ∈ ξ.supp, p.2 * ∑ k, (LLow n (2 * n + 1 + 1 - p.1 k) : ℚ) =
      p.2 * (((2 * n - 1) * C : ℕ) : ℚ) + p.2 * ((pqCount fun k => 2 * n + 1 + 1 - p.1 k : ℕ) : ℚ) := by
    intro p hp
    rw [← mul_add]; congr 1
    rw [← Nat.cast_sum, sum_LLow, hsum p hp]; unfold pqCount; push_cast; ring
  rw [List.map_congr_left this, sum_map_add', sum_wavg_const _ ξ.total]

/-- `E_ξ ∑ₖ F(cₖ)` for `F(v) = [v ≥ 1] + [v ≥ 1, v even]` is `E_ξ (P + Q)`. -/
lemma p22_S1 {K A B : ℕ} (ξ : Mixed K A) (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1) :
    ∑ v ∈ Icc 1 B, ξ.M B v * (1 + if v % 2 = 0 then 1 else 0) =
      (ξ.supp.map fun p => p.2 * ((pqCount fun k => B + 1 - p.1 k : ℕ) : ℚ)).sum := by
  have e : ∀ v ∈ Icc 1 B, ξ.M B v * (1 + if v % 2 = 0 then 1 else 0) = ξ.M B v *
      ((if 0 < v then 1 else 0) + (if 0 < v ∧ v % 2 = 0 then 1 else 0)) := by
    intro v hv; simp only [mem_Icc] at hv
    by_cases h : v % 2 = 0 <;> simp [h, show 0 < v by omega]
  rw [sum_congr rfl e, M_wsum ξ hparts _ (by simp)]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  congr 1
  unfold pqCount; rw [card_filter, card_filter, ← sum_add_distrib]; push_cast
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

lemma p22_S2 {K A B C : ℕ} (ξ : Mixed K A) (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    (hsum : ∀ p ∈ ξ.supp, ∑ k, (B + 1 - p.1 k) = C) :
    ∑ v ∈ Icc 1 B, ξ.M B v * v = C := by
  rw [M_wsum ξ hparts (fun v => (v : ℚ)) (by simp)]
  rw [List.map_congr_left (g := fun p => p.2 * (C : ℚ)) fun p hp => by
    rw [← Nat.cast_sum, hsum p hp]]
  exact sum_wavg_const _ ξ.total _

/-- The marginal restricted to `[1, B]`. -/
noncomputable def muR {K A : ℕ} (B : ℕ) (ξ : Mixed K A) (v : ℕ) : ℚ :=
  if 1 ≤ v ∧ v ≤ B then ξ.M B v else 0

lemma muR_eq {K A B : ℕ} (ξ : Mixed K A) {v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ B) :
    muR B ξ v = ξ.M B v := by simp [muR, h1, h2]

lemma muR_zero {K A B : ℕ} (ξ : Mixed K A) : ∀ v, v ∉ Icc 1 B → muR B ξ v = 0 := by
  intro v hv; simp only [mem_Icc] at hv; simp [muR, hv]

lemma δ_eq_muR {K A B : ℕ} (ξ : Mixed K A) (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    {t : ℕ} (ht : t ≤ B) : ξ.δ t = Phi B (muR B ξ) t := by
  rw [ξ.δ_eq_Phi hparts ht]
  exact Phi_congr (fun v h1 h2 => (muR_eq ξ h1 h2).symm) t

lemma muR_two {K A B C : ℕ} (ξ : Mixed K A) (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    (hsum : ∀ p ∈ ξ.supp, ∑ k, (B + 1 - p.1 k) = C) (hCB : B + 3 ≤ C) (hB : 2 ≤ B)
    (h3 : ∀ p ∈ ξ.supp, 0 < p.2 → pqCount (fun k => B + 1 - p.1 k) = 3) : muR B ξ 2 = 0 := by
  rw [muR_eq ξ (by omega) hB]
  unfold Mixed.M
  rw [List.map_congr_left (g := fun _ => (0 : ℚ)) fun p hp => ?_]
  · simp
  rcases (ξ.nonneg p hp).lt_or_eq with h | h
  · have hz : (univ.filter fun k => p.1 k + 2 = B + 1) = ∅ := by
      refine filter_eq_empty_iff.2 fun k _ hk => no_two (fun k => B + 1 - p.1 k)
        (fun k => by have := hparts p hp k; omega) (hsum p hp) hCB (h3 p hp h) k (by
          show B + 1 - p.1 k = 2; omega)
    rw [hz]; simp
  · rw [← h, zero_mul]

end main

/-- `D = 4((B-2)C+3)/((B-1)(B+1))` for `B = 2n+1` is `((2n-1)C + 3)/(n(n+1))`. -/
lemma D22_eq (n C : ℕ) (hn : 1 ≤ n) :
    4 * ((((2 * n + 1 : ℕ) : ℚ) - 2) * C + 3) /
        ((((2 * n + 1 : ℕ) : ℚ) - 1) * (((2 * n + 1 : ℕ) : ℚ) + 1)) =
      ((((2 * n - 1) * C : ℕ) : ℚ) + 3) / ((n * (n + 1) : ℕ) : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_mul (2 * n - 1), Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

lemma C22_le {m n w C : ℕ} (hN : 2 * w + 2 ≤ n + 1) (hC : C = 2 * n + 1 + 2 * w + 2) :
    C ≤ (m + 2) * (2 * n + 1 + 1) := by
  have : 2 * (2 * n + 1 + 1) ≤ (m + 2) * (2 * n + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Proposition 22(a)** (`u:prop:structure`), in full generality.  Let `B = 2N - 1`,
`C = B + 2w + 2` with `1 ≤ w` and `2w + 2 ≤ N` (case (III) with `B + 4 ≤ C < 3(B+1)/2`),
`K ≥ 3`, and let `ξ` be a strategy of A (with `A = K(B+1) - C`) whose parts lie in `[1, B+1]`.
If `∑ₗ δ_ξ(bₗ) ≤ D = 4((B-2)C+3)/((B-1)(B+1))` for every partition `b` of `B`, then every pure
strategy of `ξ` of positive probability has deficits with sum `C` consisting of one odd and one
even deficit or of three odd deficits, and the marginal satisfies (22.1):
`M(2k-1) = A₀ + M(2(N+1-k))` for `2 ≤ k ≤ N-1` and `M(1) = 2M(2N-1) - A₀`, with
`A₀ = 6w/(N(N-1))`.  Nothing is assumed about `M(2N-1) = a_N`. -/
theorem prop22a {K B C N w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) (hN : 2 * w + 2 ≤ N)
    (hB : B + 1 = 2 * N) (hC : C = B + 2 * w + 2) (ξ : Mixed K (K * (B + 1) - C))
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    (hD : ∀ b : Fin K → ℕ, IsAlloc B b →
      ∑ l, ξ.δ (b l) ≤ 4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1))) :
    (∀ p ∈ ξ.supp, 0 < p.2 → ∑ k, (B + 1 - p.1 k) = C ∧ PureShape fun k => B + 1 - p.1 k) ∧
      (∀ k, 2 ≤ k → k ≤ N - 1 →
        ξ.M B (2 * k - 1) = Config.A0 w N + ξ.M B (2 * (N + 1 - k))) ∧
      ξ.M B 1 = 2 * ξ.M B (2 * N - 1) - Config.A0 w N := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain rfl : B = 2 * n + 1 := by omega
  have hn : 1 ≤ n := by omega
  have hsum : ∀ p ∈ ξ.supp, ∑ k, (2 * n + 1 + 1 - p.1 k) = C := fun p hp =>
    sum_deficits (C22_le hN hC) (ξ.alloc p hp) (hparts p hp)
  have hc : ∀ p ∈ ξ.supp, ∀ k, 2 * n + 1 + 1 - p.1 k ≤ 2 * n + 1 := fun p hp k => by
    have := hparts p hp k; omega
  have hCodd : C % 2 = 1 := by omega
  have hPQ : ∀ p ∈ ξ.supp, 3 ≤ pqCount (fun k => 2 * n + 1 + 1 - p.1 k) := fun p hp =>
    (pq_ge _ (hc p hp) (hsum p hp) hCodd (by omega)).1
  set D' : ℚ := ((((2 * n - 1) * C : ℕ) : ℚ) + 3) / ((n * (n + 1) : ℕ) : ℚ) with hD'
  have hW : (0 : ℚ) < ((n * (n + 1) : ℕ) : ℚ) := by positivity
  have hWD : ((n * (n + 1) : ℕ) : ℚ) * D' = (((2 * n - 1) * C : ℕ) : ℚ) + 3 := by
    rw [hD']; field_simp
  have hD2 : ∀ b : Fin (m + 2) → ℕ, IsAlloc (2 * n + 1) b → ∑ l, ξ.δ (b l) ≤ D' :=
    fun b hb => (hD b hb).trans_eq (D22_eq n C hn)
  have hδ0 := ξ.δ_zero' hparts
  have hF : ∀ s ∈ range (n + 1), ξ.δ (2 * n + 1 - s) + ξ.δ s ≤ D' := by
    intro s hs
    simp only [mem_range] at hs
    have := hD2 (part2 m (2 * n + 1 - s) s 0) (by
      unfold IsAlloc
      have := sum_part2 m (2 * n + 1 - s) s 0 id
      simp only [id, smul_eq_mul] at this
      rw [this]; omega)
    rw [sum_part2 m (2 * n + 1 - s) s 0 ξ.δ, hδ0, smul_zero, add_zero] at this
    exact this
  have hcore := p22_core hn ξ C hparts hsum
  set X := (ξ.supp.map fun p => p.2 * ((pqCount fun k => 2 * n + 1 + 1 - p.1 k : ℕ) : ℚ)).sum
    with hXdef
  have hX3 : 3 ≤ X := le_wavg _ ξ.nonneg ξ.total 3
    (fun a => ((pqCount fun k => 2 * n + 1 + 1 - a k : ℕ) : ℚ)) fun p hp => by exact_mod_cast hPQ p hp
  have hLle : ∑ s ∈ range (n + 1), (wLow n s : ℚ) * (ξ.δ (2 * n + 1 - s) + ξ.δ s) ≤
      ((n * (n + 1) : ℕ) : ℚ) * D' := by
    calc _ ≤ ∑ s ∈ range (n + 1), (wLow n s : ℚ) * D' :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hF s hs) (by positivity)
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, sum_wLow]
  have hX : X = 3 := by linarith
  have h3 : ∀ p ∈ ξ.supp, 0 < p.2 → pqCount (fun k => 2 * n + 1 + 1 - p.1 k) = 3 := by
    intro p hp hp2
    have := eq_of_wavg_le ξ.supp ξ.nonneg ξ.total 3
      (fun a => ((pqCount fun k => 2 * n + 1 + 1 - a k : ℕ) : ℚ))
      (fun p hp => by exact_mod_cast hPQ p hp) hX.le p hp hp2
    exact_mod_cast this
  have hFeq : ∀ s ∈ range (n + 1), 0 < wLow n s → ξ.δ (2 * n + 1 - s) + ξ.δ s = D' := by
    have hsum0 : ∑ s ∈ range (n + 1),
        (wLow n s : ℚ) * (D' - (ξ.δ (2 * n + 1 - s) + ξ.δ s)) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, ← Nat.cast_sum, sum_wLow]
      linarith
    have hnn : ∀ s ∈ range (n + 1),
        0 ≤ (wLow n s : ℚ) * (D' - (ξ.δ (2 * n + 1 - s) + ξ.δ s)) :=
      fun s hs => mul_nonneg (by positivity) (by linarith [hF s hs])
    intro s hs hw
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum0 s hs
    have hw' : (0 : ℚ) < wLow n s := by exact_mod_cast hw
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hδB : ξ.δ (2 * n + 1) = D' := by
    have := hFeq 0 (by simp) (wLow_pos hn (by omega) (by omega))
    rw [Nat.sub_zero, hδ0, add_zero] at this; exact this
  have hsym : ∀ s ≤ 2 * n + 1, s ≠ 1 → s ≠ 2 * n + 1 - 1 →
      ξ.δ s + ξ.δ (2 * n + 1 - s) = ξ.δ (2 * n + 1) := by
    intro s hs h1 h2
    rcases Nat.lt_or_ge n s with h | h
    · have := hFeq (2 * n + 1 - s) (by simp only [mem_range]; omega)
        (wLow_pos hn (by omega) (by omega))
      rw [show 2 * n + 1 - (2 * n + 1 - s) = s by omega] at this
      rw [hδB]; linarith
    · have := hFeq s (by simp only [mem_range]; omega) (wLow_pos hn h h1)
      rw [hδB]; linarith
  have hds : DSym (2 * n + 1) (muR (2 * n + 1) ξ) :=
    DSym_of_sym (muR_zero ξ) (by omega) fun s hs h1 h2 => by
      rw [← δ_eq_muR ξ hparts hs, ← δ_eq_muR ξ hparts (by omega), ← δ_eq_muR ξ hparts le_rfl]
      exact hsym s hs h1 h2
  have hμ2 : muR (2 * n + 1) ξ 2 = 0 := muR_two ξ hparts hsum (by omega) (by omega) h3
  have hid := ident_of_DSym (N := n + 1) (by omega) (by omega) hμ2 hds
  have hS1 : ∑ v ∈ Icc 1 (2 * (n + 1) - 1),
      muR (2 * n + 1) ξ v * (1 + if v % 2 = 0 then 1 else 0) = 3 := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ← hX, hXdef, ← p22_S1 ξ hparts]
    exact sum_congr rfl fun v hv => by simp only [mem_Icc] at hv; rw [muR_eq ξ hv.1 hv.2]
  have hS2 : ∑ v ∈ Icc 1 (2 * (n + 1) - 1), muR (2 * n + 1) ξ v * v =
      2 * ((n + 1 : ℕ) : ℚ) + 2 * w + 1 := by
    have e : ∑ v ∈ Icc 1 (2 * n + 1), muR (2 * n + 1) ξ v * v =
        ∑ v ∈ Icc 1 (2 * n + 1), ξ.M (2 * n + 1) v * v :=
      sum_congr rfl fun v hv => by simp only [mem_Icc] at hv; rw [muR_eq ξ hv.1 hv.2]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, e, p22_S2 ξ hparts hsum, hC]
    push_cast; ring
  have hA := Astar_eq (by omega) hid hμ2 hS1 hS2
  rw [hA] at hid
  refine ⟨fun p hp hp2 => ⟨hsum p hp,
    (pq_ge _ (hc p hp) (hsum p hp) hCodd (by omega)).2.1 (h3 p hp hp2)⟩, fun k hk1 hk2 => ?_, ?_⟩
  · have := hid.1 k hk1 hk2
    rwa [muR_eq ξ (by omega) (by omega), muR_eq ξ (by omega) (by omega)] at this
  · have := hid.2
    rwa [muR_eq ξ (by omega) (by omega), muR_eq ξ (by omega) (by omega)] at this

/-- **Proposition 22(b)** (`u:prop:structure`), converse.  In the setting of `prop22a`, if every
pure strategy of `ξ` of positive probability has one odd and one even deficit or three odd
deficits, and the marginal satisfies (22.1) with `A₀ = 6w/(N(N-1))`, then
`δ_ξ(s) + δ_ξ(B-s) = δ_ξ(B)` for every `s ∈ [0, B]` other than `1` and `B-1`,
`δ_ξ(B) = D = 4((B-2)C+3)/((B-1)(B+1))`, and, if `δ_ξ` is moreover superadditive,
`∑ₗ δ_ξ(bₗ) ≤ D` for every partition `b` of `B`. -/
theorem prop22b {K B C N w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) (hN : 2 * w + 2 ≤ N)
    (hB : B + 1 = 2 * N) (hC : C = B + 2 * w + 2) (ξ : Mixed K (K * (B + 1) - C))
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    (hshape : ∀ p ∈ ξ.supp, 0 < p.2 → PureShape fun k => B + 1 - p.1 k)
    (hid1 : ∀ k, 2 ≤ k → k ≤ N - 1 →
      ξ.M B (2 * k - 1) = Config.A0 w N + ξ.M B (2 * (N + 1 - k)))
    (hid2 : ξ.M B 1 = 2 * ξ.M B (2 * N - 1) - Config.A0 w N) :
    (∀ s ≤ B, s ≠ 1 → s ≠ B - 1 → ξ.δ s + ξ.δ (B - s) = ξ.δ B) ∧
      ξ.δ B = 4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1)) ∧
      ((∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → ξ.δ t₁ + ξ.δ t₂ ≤ ξ.δ (t₁ + t₂)) →
        ∀ b : Fin K → ℕ, IsAlloc B b →
          ∑ l, ξ.δ (b l) ≤ 4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain rfl : B = 2 * n + 1 := by omega
  have hn : 1 ≤ n := by omega
  have hsum : ∀ p ∈ ξ.supp, ∑ k, (2 * n + 1 + 1 - p.1 k) = C := fun p hp =>
    sum_deficits (C22_le hN hC) (ξ.alloc p hp) (hparts p hp)
  have hc : ∀ p ∈ ξ.supp, ∀ k, 2 * n + 1 + 1 - p.1 k ≤ 2 * n + 1 := fun p hp k => by
    have := hparts p hp k; omega
  have hCodd : C % 2 = 1 := by omega
  have h3 : ∀ p ∈ ξ.supp, 0 < p.2 → pqCount (fun k => 2 * n + 1 + 1 - p.1 k) = 3 := fun p hp hp2 =>
    (pq_ge _ (hc p hp) (hsum p hp) hCodd (by omega)).2.2 (hshape p hp hp2)
  have hμ2 : muR (2 * n + 1) ξ 2 = 0 := muR_two ξ hparts hsum (by omega) (by omega) h3
  have hid : Ident22 (n + 1) (muR (2 * n + 1) ξ) (Config.A0 w (n + 1)) := by
    refine ⟨fun k hk1 hk2 => ?_, ?_⟩
    · rw [muR_eq ξ (by omega) (by omega), muR_eq ξ (by omega) (by omega)]
      exact hid1 k hk1 hk2
    · rw [muR_eq ξ (by omega) (by omega), muR_eq ξ (by omega) (by omega)]
      exact hid2
  have hds := DSym_of_ident (B := 2 * n + 1) (by omega) (by omega) hμ2 hid
  have hsymΦ := sym_of_DSym (muR_zero ξ) (by omega) hds
  have hsym : ∀ s ≤ 2 * n + 1, s ≠ 1 → s ≠ 2 * n + 1 - 1 →
      ξ.δ s + ξ.δ (2 * n + 1 - s) = ξ.δ (2 * n + 1) := fun s hs h1 h2 => by
    rw [δ_eq_muR ξ hparts hs, δ_eq_muR ξ hparts (by omega), δ_eq_muR ξ hparts le_rfl]
    exact hsymΦ s hs h1 h2
  have hδ0 := ξ.δ_zero' hparts
  have hcore := p22_core hn ξ C hparts hsum
  have hX : (ξ.supp.map fun p => p.2 * ((pqCount fun k => 2 * n + 1 + 1 - p.1 k : ℕ) : ℚ)).sum = 3 := by
    rw [List.map_congr_left (g := fun p => p.2 * (3 : ℚ)) fun p hp => ?_]
    · exact sum_wavg_const _ ξ.total _
    rcases (ξ.nonneg p hp).lt_or_eq with h | h
    · rw [h3 p hp h]; norm_num
    · rw [← h, zero_mul, zero_mul]
  have hL : ∑ s ∈ range (n + 1), (wLow n s : ℚ) * (ξ.δ (2 * n + 1 - s) + ξ.δ s) =
      ((n * (n + 1) : ℕ) : ℚ) * ξ.δ (2 * n + 1) := by
    rw [← sum_wLow, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    simp only [mem_range] at hs
    rcases eq_or_ne s 1 with rfl | h1
    · simp [wLow]
    · rw [add_comm, hsym s (by omega) h1 (by omega)]
  have hW : (0 : ℚ) < ((n * (n + 1) : ℕ) : ℚ) := by positivity
  have hδB : ξ.δ (2 * n + 1) = 4 * ((((2 * n + 1 : ℕ) : ℚ) - 2) * C + 3) /
      ((((2 * n + 1 : ℕ) : ℚ) - 1) * (((2 * n + 1 : ℕ) : ℚ) + 1)) := by
    rw [D22_eq n C hn, eq_div_iff hW.ne']
    linarith
  refine ⟨hsym, hδB, fun hsup b hb => ?_⟩
  rw [← hδB]
  exact merge_a ξ hδ0 hsup b hb

end Blotto
