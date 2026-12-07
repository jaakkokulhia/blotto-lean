import Blotto.Range32Defs
import Blotto.Lotto

/-!
# Theorem 32, `K = 4`: a checker for value certificates

A strategy is a list of partitions (lists of four parts) with whole-number weights, played in the
Lotto form (Lemma 1, `lotto_form`).  Against an allocation `b` of B, the strategy `L` of A obtains
`∑ₗ F(bₗ) / (16 W)` with `F(t) = ∑_a w_a ∑ₖ sgn(aₖ - t)` and `W` the total weight (the function
`t ↦ ∑_a w_a ∑ₖ sgn(aₖ - t)` of the paper); for B, symmetrically, with
`G(t) = ∑_b w_b ∑ₗ sgn(t - bₗ)`.

A certificate gives, besides the strategies and the value `p / q`, the table `T` of `F` on
`0, …, B` and a table `H` with `H(s) ≤ F(c) + F(s - c)` for all `c ≤ s ≤ B`; then
`∑ₗ F(bₗ) ≥ H(b₀ + b₁) + H(b₂ + b₃)`, and it suffices to check `p·16W ≤ q·(H(s) + H(B - s))` for
`s ≤ B`.  All checks are in integer arithmetic, with `O(B²)` comparisons, and are evaluated by
the kernel (`decide +kernel`).  `isValue4_of_check` proves them sound.
-/

namespace Blotto

namespace K4

open Finset

/-- `∑ₖ sgn(aₖ - t)`. -/
def sgnRow (a : List ℕ) (t : ℕ) : ℤ := (a.map fun x => Int.sign ((x : ℤ) - t)).sum

/-- `∑ₗ sgn(t - bₗ)`. -/
def sgnCol (b : List ℕ) (t : ℕ) : ℤ := (b.map fun y => Int.sign ((t : ℤ) - y)).sum

/-- `F(t) = ∑_a w_a ∑ₖ sgn(aₖ - t)` for a strategy of A. -/
def fA (L : List (List ℕ × ℕ)) (t : ℕ) : ℤ := (L.map fun p => (p.2 : ℤ) * sgnRow p.1 t).sum

/-- `G(t) = ∑_b w_b ∑ₗ sgn(t - bₗ)` for a strategy of B. -/
def fB (M : List (List ℕ × ℕ)) (t : ℕ) : ℤ := (M.map fun q => (q.2 : ℤ) * sgnCol q.1 t).sum

/-- The total weight. -/
def wt (L : List (List ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

/-- Every partition has four parts summing to `A`, and the weights are not all zero. -/
def valid4 (A : ℕ) (L : List (List ℕ × ℕ)) : Bool :=
  0 < wt L && L.all fun p => p.1.length == 4 && p.1.sum == A

/-- `T` tabulates `f` on `0, …, n`. -/
def tabOK (f : ℕ → ℤ) (T : List ℤ) (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun t => T.getD t 0 == f t

/-- `H(s) ≤ T(c) + T(s - c)` for `c ≤ s ≤ n`. -/
def lowOK (T H : List ℤ) (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun s =>
    (List.range (s + 1)).all fun c => H.getD s 0 ≤ T.getD c 0 + T.getD (s - c) 0

/-- `T(c) + T(s - c) ≤ H(s)` for `c ≤ s ≤ n`. -/
def upOK (T H : List ℤ) (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun s =>
    (List.range (s + 1)).all fun c => T.getD c 0 + T.getD (s - c) 0 ≤ H.getD s 0

/-- `p · 16 W ≤ q · (H(s) + H(n - s))` for `s ≤ n`. -/
def finA (H : List ℤ) (n : ℕ) (p q : ℤ) (W : ℕ) : Bool :=
  (List.range (n + 1)).all fun s => p * (16 * W) ≤ q * (H.getD s 0 + H.getD (n - s) 0)

/-- `q · (H(s) + H(n - s)) ≤ p · 16 W` for `s ≤ n`. -/
def finB (H : List ℤ) (n : ℕ) (p q : ℤ) (W : ℕ) : Bool :=
  (List.range (n + 1)).all fun s => q * (H.getD s 0 + H.getD (n - s) 0) ≤ p * (16 * W)

lemma tabOK_spec {f : ℕ → ℤ} {T : List ℤ} {n : ℕ} (h : tabOK f T n = true) {t : ℕ}
    (ht : t ≤ n) : T.getD t 0 = f t := by
  simp only [tabOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h t (by omega)

lemma lowOK_spec {T H : List ℤ} {n : ℕ} (h : lowOK T H n = true) {s c : ℕ} (hs : s ≤ n)
    (hc : c ≤ s) : H.getD s 0 ≤ T.getD c 0 + T.getD (s - c) 0 := by
  simp only [lowOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (by omega) c (by omega)

lemma upOK_spec {T H : List ℤ} {n : ℕ} (h : upOK T H n = true) {s c : ℕ} (hs : s ≤ n)
    (hc : c ≤ s) : T.getD c 0 + T.getD (s - c) 0 ≤ H.getD s 0 := by
  simp only [upOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (by omega) c (by omega)

lemma finA_spec {H : List ℤ} {n : ℕ} {p q : ℤ} {W : ℕ} (h : finA H n p q W = true) {s : ℕ}
    (hs : s ≤ n) : p * (16 * W) ≤ q * (H.getD s 0 + H.getD (n - s) 0) := by
  simp only [finA, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (by omega)

lemma finB_spec {H : List ℤ} {n : ℕ} {p q : ℤ} {W : ℕ} (h : finB H n p q W = true) {s : ℕ}
    (hs : s ≤ n) : q * (H.getD s 0 + H.getD (n - s) 0) ≤ p * (16 * W) := by
  simp only [finB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (by omega)

/-- A list read as an allocation to four battlefields. -/
def toFun4 (l : List ℕ) : Fin 4 → ℕ := ![l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]

lemma valid4_spec {A : ℕ} {L : List (List ℕ × ℕ)} (h : valid4 A L = true) :
    0 < wt L ∧ ∀ p ∈ L, p.1.length = 4 ∧ p.1.sum = A := by
  simp only [valid4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact h

lemma wt_cast (L : List (List ℕ × ℕ)) : ((wt L : ℕ) : ℚ) = (L.map fun p => (p.2 : ℚ)).sum := by
  simp [wt, Nat.cast_list_sum]
  rfl

/-- The mixed strategy (in the Lotto form) described by `L`. -/
def mixed4 (A : ℕ) (L : List (List ℕ × ℕ)) (hL : valid4 A L = true) : Mixed 4 A where
  supp := L.map fun p => (toFun4 p.1, (p.2 : ℚ) / wt L)
  alloc := by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := (valid4_spec hL).2 p hp
    match p, h1, h2 with
    | ([a, b, c, d], _), _, h2 =>
      simp only [List.sum_cons, List.sum_nil] at h2
      simp [IsAlloc, toFun4, Fin.sum_univ_four]
      omega
  nonneg := by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨p, _, rfl⟩ := hr
    positivity
  total := by
    have hw : (0 : ℚ) < wt L := by exact_mod_cast (valid4_spec hL).1
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [sum_map_div L (fun p => (p.2 : ℚ)), ← wt_cast]
    field_simp

lemma SL_toFun4_left {a : List ℕ} (ha : a.length = 4) (b : Fin 4 → ℕ) :
    (SL (toFun4 a) b : ℚ) = ∑ l, (sgnRow a (b l) : ℚ) := by
  match a, ha with
  | [a0, a1, a2, a3], _ =>
    simp [SL, toFun4, sgnRow, Fin.sum_univ_four]
    ring

lemma SL_toFun4_right (x : Fin 4 → ℕ) {b : List ℕ} (hb : b.length = 4) :
    (SL x (toFun4 b) : ℚ) = ∑ k, (sgnCol b (x k) : ℚ) := by
  match b, hb with
  | [b0, b1, b2, b3], _ =>
    simp [SL, toFun4, sgnCol, Fin.sum_univ_four]
    ring

lemma lgain_mixed4 {A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid4 A L = true) (b : Fin 4 → ℕ) :
    (mixed4 A L hL).lgain b = (∑ l, (fA L (b l) : ℚ)) / wt L := by
  simp only [Mixed.lgain, mixed4, List.map_map, Function.comp_def]
  have e : ∀ l, (fA L (b l) : ℚ) = (L.map fun p => (p.2 : ℚ) * sgnRow p.1 (b l)).sum := by
    intro l; simp [fA, Int.cast_list_sum, List.map_map, Function.comp_def]
  simp only [e]
  rw [sum_list_comm, ← sum_map_div]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [SL_toFun4_left ((valid4_spec hL).2 p hp).1, ← mul_sum]
  ring

lemma lloss_mixed4 {B : ℕ} {M : List (List ℕ × ℕ)} (hM : valid4 B M = true) (x : Fin 4 → ℕ) :
    (mixed4 B M hM).lloss x = (∑ k, (fB M (x k) : ℚ)) / wt M := by
  simp only [Mixed.lloss, mixed4, List.map_map, Function.comp_def]
  have e : ∀ k, (fB M (x k) : ℚ) = (M.map fun q => (q.2 : ℚ) * sgnCol q.1 (x k)).sum := by
    intro k; simp [fB, Int.cast_list_sum, List.map_map, Function.comp_def]
  simp only [e]
  rw [sum_list_comm, ← sum_map_div]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [SL_toFun4_right x ((valid4_spec hM).2 q hq).1, ← mul_sum]
  ring

/-- The checks are sound: they certify that `p / q` is the value of the game with `K = 4`. -/
theorem isValue4_of_check {A B : ℕ} {L M : List (List ℕ × ℕ)} {TA HA TB HB : List ℤ} {p q : ℤ}
    (hq : 0 < q) (hL : valid4 A L = true) (hM : valid4 B M = true)
    (h1 : tabOK (fA L) TA B = true) (h2 : lowOK TA HA B = true)
    (h3 : finA HA B p q (wt L) = true)
    (h4 : tabOK (fB M) TB A = true) (h5 : upOK TB HB A = true)
    (h6 : finB HB A p q (wt M) = true) : IsValue A B 4 (p / q) := by
  have wL : (0 : ℚ) < wt L := by exact_mod_cast (valid4_spec hL).1
  have wM : (0 : ℚ) < wt M := by exact_mod_cast (valid4_spec hM).1
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  refine (lotto_form (by norm_num)).1 ⟨mixed4 A L hL, mixed4 B M hM, fun b hb => ?_, fun a ha => ?_⟩
  · rw [lgain_mixed4, le_div_iff₀ wL]
    unfold IsAlloc at hb
    rw [Fin.sum_univ_four] at hb
    rw [Fin.sum_univ_four]
    have k1 := lowOK_spec h2 (s := b 0 + b 1) (c := b 0) (by omega) (by omega)
    have k2 := lowOK_spec h2 (s := b 2 + b 3) (c := b 2) (by omega) (by omega)
    have k3 := finA_spec h3 (s := b 0 + b 1) (by omega)
    have e3 : B - (b 0 + b 1) = b 2 + b 3 := by omega
    rw [e3] at k3
    simp only [Nat.add_sub_cancel_left] at k1 k2
    rw [tabOK_spec h1 (by omega), tabOK_spec h1 (by omega)] at k1 k2
    have : p * (16 * wt L) ≤ q * (fA L (b 0) + fA L (b 1) + fA L (b 2) + fA L (b 3)) := by
      nlinarith
    have : ((p * (16 * wt L) : ℤ) : ℚ) ≤
        ((q * (fA L (b 0) + fA L (b 1) + fA L (b 2) + fA L (b 3)) : ℤ) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq']
    push_cast
    nlinarith
  · rw [lloss_mixed4, div_le_iff₀ wM]
    unfold IsAlloc at ha
    rw [Fin.sum_univ_four] at ha
    rw [Fin.sum_univ_four]
    have k1 := upOK_spec h5 (s := a 0 + a 1) (c := a 0) (by omega) (by omega)
    have k2 := upOK_spec h5 (s := a 2 + a 3) (c := a 2) (by omega) (by omega)
    have k3 := finB_spec h6 (s := a 0 + a 1) (by omega)
    have e3 : A - (a 0 + a 1) = a 2 + a 3 := by omega
    rw [e3] at k3
    simp only [Nat.add_sub_cancel_left] at k1 k2
    rw [tabOK_spec h4 (by omega), tabOK_spec h4 (by omega)] at k1 k2
    have : q * (fB M (a 0) + fB M (a 1) + fB M (a 2) + fB M (a 3)) ≤ p * (16 * wt M) := by
      nlinarith
    have : ((q * (fB M (a 0) + fB M (a 1) + fB M (a 2) + fB M (a 3)) : ℤ) : ℚ) ≤
        ((p * (16 * wt M) : ℤ) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq']
    push_cast
    nlinarith

end K4

end Blotto
