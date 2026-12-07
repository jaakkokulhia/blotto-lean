import Blotto.Lotto
import Blotto.Range32Defs

/-!
# Theorem 32: a checker for value certificates with any number of battlefields

A strategy is a list of partitions (lists of `K` parts, zeros included) with whole-number weights.
Played in random order (Lemma 1, `lotto_form`), the strategy `L` of A obtains, against a partition
`b` of B, `(1/W) ∑ₗ h_L(bₗ)` in the Lotto form, where `W` is the total weight and
`h_L(t) = ∑ₚ wₚ ∑ₖ sgn(aₚₖ - t)`; symmetrically, B's strategy `M` concedes `-(1/U) ∑ₖ h_M(aₖ)`
against a partition `a` of A.  So both guarantees reduce to a lower bound on
`min { ∑ₗ f(bₗ) : b ∈ ℕ^K, ∑ b = N }` for `f = h_L` or `f = h_M`, which the checker computes by
dynamic programming over the battlefields, in integer arithmetic.  `isValue_of_checkK` proves the
checker sound once; each certificate is then evaluated by the kernel (`decide +kernel`).
-/

namespace Blotto

namespace R32

open Finset

/-- `∑ₖ sgn(aₖ - t)` for a list `a`. -/
def sgnRow (a : List ℕ) (t : ℕ) : ℤ := (a.map fun x : ℕ => Int.sign ((x : ℤ) - t)).sum

/-- `h_L(t) = ∑ₚ wₚ ∑ₖ sgn(aₚₖ - t)`. -/
def hfun (L : List (List ℕ × ℕ)) (t : ℕ) : ℤ := (L.map fun p => (p.2 : ℤ) * sgnRow p.1 t).sum

/-- The values `f 0, …, f N` as a list. -/
def tab (f : ℕ → ℤ) (N : ℕ) : List ℤ := (List.range (N + 1)).map f

/-- The minimum of a list (`0` for the empty list). -/
def mn : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (mn (b :: l))

lemma mn_le : ∀ {l : List ℤ} {x : ℤ}, x ∈ l → mn l ≤ x
  | [a], x, h => by simp at h; simp [mn, h]
  | a :: b :: l, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (mn_le (List.mem_cons.2 h))

/-- One step of the dynamic programme: from the minima over `j` battlefields to those over
`j + 1` battlefields. -/
def step (ft row : List ℤ) (N : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun n =>
    mn ((List.range (n + 1)).map fun c => ft.getD c 0 + row.getD (n - c) 0)

/-- `rows ft N j`: entry `n` bounds `∑ f(bₗ)` from below over the `b ∈ ℕ^(j+1)` with sum `n`. -/
def rows (ft : List ℤ) (N : ℕ) : ℕ → List ℤ
  | 0 => ft
  | j + 1 => step ft (rows ft N j) N

lemma getD_map_range (g : ℕ → ℤ) {N n : ℕ} (h : n ≤ N) :
    ((List.range (N + 1)).map g).getD n 0 = g n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma rows_sound (f : ℕ → ℤ) (N : ℕ) :
    ∀ (j : ℕ) (b : Fin (j + 1) → ℕ) (n : ℕ), ∑ i, b i = n → n ≤ N →
      (rows (tab f N) N j).getD n 0 ≤ ∑ i, f (b i) := by
  intro j
  induction j with
  | zero =>
    intro b n hb hn
    rw [Fin.sum_univ_one] at hb
    rw [Fin.sum_univ_one, ← hb]
    subst hb
    exact (getD_map_range f hn).le
  | succ j ih =>
    intro b n hb hn
    rw [Fin.sum_univ_succ] at hb ⊢
    simp only [rows, step, getD_map_range _ hn]
    have h0 : b 0 ≤ n := by omega
    refine (mn_le (List.mem_map.2 ⟨b 0, List.mem_range.2 (by omega), rfl⟩)).trans ?_
    have e : (tab f N).getD (b 0) 0 = f (b 0) := getD_map_range f (h0.trans hn)
    rw [e]
    have := ih (fun i => b i.succ) (n - b 0) (by omega) (by omega)
    linarith

/-- A lower bound on `∑ₗ f(bₗ)` over the `b ∈ ℕ^K` with sum `N` (for `K ≥ 1`). -/
def minDP (f : ℕ → ℤ) (K N : ℕ) : ℤ := (rows (tab f N) N (K - 1)).getD N 0

lemma minDP_le (f : ℕ → ℤ) {K N : ℕ} (hK : 0 < K) (b : Fin K → ℕ) (hb : ∑ i, b i = N) :
    minDP f K N ≤ ∑ i, f (b i) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  exact rows_sound f N j b N hb le_rfl

/-- The total weight. -/
def wt (L : List (List ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

/-- Every partition has `K` parts summing to `A`, and the weights are not all zero. -/
def validK (K A : ℕ) (L : List (List ℕ × ℕ)) : Bool :=
  0 < wt L && L.all fun p => p.1.length == K && p.1.sum == A

/-- The check: `L` (for A) and `M` (for B) certify the value `v`. -/
def checkK (K A B : ℕ) (L M : List (List ℕ × ℕ)) (v : ℚ) : Bool :=
  validK K A L && validK K B M &&
    decide (v.num * ((K : ℤ) ^ 2 * wt L) ≤ v.den * minDP (hfun L) K B) &&
    decide (-(v.num * ((K : ℤ) ^ 2 * wt M)) ≤ v.den * minDP (hfun M) K A)

/-- A list read as a vector of `K` entries. -/
def toF (K : ℕ) (l : List ℕ) : Fin K → ℕ := fun i => l.getD i 0

lemma sum_toF {K : ℕ} {l : List ℕ} (h : l.length = K) {β : Type*} [AddCommMonoid β]
    (g : ℕ → β) : ∑ i, g (toF K l i) = (l.map g).sum := by
  subst h
  simp only [toF]
  rw [← Fin.sum_univ_fun_getElem l g]
  refine sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem]

lemma mem_valid {K A : ℕ} {L : List (List ℕ × ℕ)} (hL : validK K A L = true) {p : List ℕ × ℕ}
    (hp : p ∈ L) : p.1.length = K ∧ p.1.sum = A := by
  simp only [validK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  exact hL.2 p hp

lemma wt_pos {K A : ℕ} {L : List (List ℕ × ℕ)} (hL : validK K A L = true) : (0 : ℚ) < wt L := by
  simp only [validK, Bool.and_eq_true, decide_eq_true_eq] at hL
  exact_mod_cast hL.1

/-- The strategy described by `L` (in the given order; Lemma 1 shuffles it). -/
def mixedK (K A : ℕ) (L : List (List ℕ × ℕ)) (hL : validK K A L = true) : Mixed K A where
  supp := L.map fun p => (toF K p.1, (p.2 : ℚ) / wt L)
  alloc := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := mem_valid hL hp
    show ∑ i, toF K p.1 i = A
    rw [sum_toF h1 (fun x => x)]
    simpa using h2
  nonneg := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, _, rfl⟩ := hq
    have := wt_pos hL
    positivity
  total := by
    have hw := wt_pos hL
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [show (L.map fun p => (p.2 : ℚ) / wt L) = L.map fun p => (p.2 : ℚ) * ((wt L : ℚ))⁻¹ from rfl,
      List.sum_map_mul_right]
    have e : (L.map fun p => (p.2 : ℚ)).sum = wt L := by
      simp only [wt, Nat.cast_list_sum, List.map_map]; rfl
    rw [e]
    field_simp

lemma cast_list_map_sum {α : Type*} (l : List α) (g : α → ℤ) :
    (((l.map g).sum : ℤ) : ℚ) = (l.map fun x => (g x : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma sum_map_neg' {α : Type*} (l : List α) (g : α → ℚ) :
    (l.map fun x => -g x).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

lemma SL_toF {K : ℕ} {l : List ℕ} (h : l.length = K) (b : Fin K → ℕ) :
    (SL (toF K l) b : ℚ) = ∑ m, (sgnRow l (b m) : ℚ) := by
  simp only [SL, Int.cast_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sgnRow, cast_list_map_sum, ← sum_toF h (fun x => ((Int.sign ((x : ℤ) - b m) : ℤ) : ℚ))]

lemma SL_toF' {K : ℕ} {l : List ℕ} (h : l.length = K) (a : Fin K → ℕ) :
    (SL a (toF K l) : ℚ) = -∑ k, (sgnRow l (a k) : ℚ) := by
  simp only [SL, Int.cast_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sgnRow, cast_list_map_sum, ← sum_toF h (fun x => ((Int.sign ((x : ℤ) - a k) : ℤ) : ℚ)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_neg, ← Int.sign_neg, neg_sub]

lemma lgain_mixedK {K A : ℕ} {L : List (List ℕ × ℕ)} (hL : validK K A L = true)
    (b : Fin K → ℕ) :
    (mixedK K A L hL).lgain b = (∑ m, (hfun L (b m) : ℚ)) / wt L := by
  have e1 : (mixedK K A L hL).lgain b =
      (L.map fun p => ∑ m, (((p.2 : ℤ) * sgnRow p.1 (b m) : ℤ) : ℚ) / wt L).sum := by
    simp only [Mixed.lgain, mixedK, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [SL_toF (mem_valid hL hp).1, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast; ring
  rw [e1, ← sum_list_comm, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [hfun, cast_list_map_sum, sum_map_div]

lemma lloss_mixedK {K B : ℕ} {M : List (List ℕ × ℕ)} (hM : validK K B M = true)
    (a : Fin K → ℕ) :
    (mixedK K B M hM).lloss a = -(∑ k, (hfun M (a k) : ℚ)) / wt M := by
  have e1 : (mixedK K B M hM).lloss a =
      (M.map fun q => ∑ k, -(((q.2 : ℤ) * sgnRow q.1 (a k) : ℤ) : ℚ) / wt M).sum := by
    simp only [Mixed.lloss, mixedK, List.map_map]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp_apply]
    rw [SL_toF' (mem_valid hM hq).1, mul_neg, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [e1, ← sum_list_comm, neg_div, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hfun, cast_list_map_sum, ← sum_map_div, ← sum_map_neg']
  congr 1
  refine List.map_congr_left fun q _ => ?_
  ring

/-- The checker is sound: it certifies that `v` is the value. -/
theorem isValue_of_checkK {K A B : ℕ} {L M : List (List ℕ × ℕ)} {v : ℚ} (hK : 0 < K)
    (h : checkK K A B L M v = true) : IsValue A B K v := by
  simp only [checkK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hM⟩, hA⟩, hB⟩ := h
  have wL := wt_pos hL
  have wM := wt_pos hM
  have hden : (0 : ℚ) < v.den := by exact_mod_cast v.den_pos
  have hv : v = v.num / v.den := (Rat.num_div_den v).symm
  rw [← lotto_form hK]
  refine ⟨mixedK K A L hL, mixedK K B M hM, fun b hb => ?_, fun a ha => ?_⟩
  · rw [lgain_mixedK, le_div_iff₀ wL]
    have h1 := minDP_le (hfun L) hK b hb
    have h2 : ((v.num * ((K : ℤ) ^ 2 * wt L) : ℤ) : ℚ) ≤
        ((v.den * minDP (hfun L) K B : ℤ) : ℚ) := by exact_mod_cast hA
    have h3 : ((minDP (hfun L) K B : ℤ) : ℚ) ≤ ∑ m, (hfun L (b m) : ℚ) := by
      exact_mod_cast h1
    push_cast at h2
    rw [hv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  · rw [lloss_mixedK, div_le_iff₀ wM]
    have h1 := minDP_le (hfun M) hK a ha
    have h2 : ((-(v.num * ((K : ℤ) ^ 2 * wt M)) : ℤ) : ℚ) ≤
        ((v.den * minDP (hfun M) K A : ℤ) : ℚ) := by exact_mod_cast hB
    have h3 : ((minDP (hfun M) K A : ℤ) : ℚ) ≤ ∑ k, (hfun M (a k) : ℚ) := by
      exact_mod_cast h1
    push_cast at h2
    rw [hv, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith

end R32

end Blotto
