import Blotto.Defs

/-!
# A checker for value certificates with three battlefields

A strategy is given as a list of partitions (lists of three parts) with whole-number weights,
each partition played in a uniformly random order, that is, spread evenly over its `3! = 6`
orderings (counted with repetition).  `checkA` and `checkB` compare, in integer arithmetic, what
the strategies obtain against every allocation of the opponent with the claimed value `p / q`.
`isValue_of_check` proves that the checks are sound for `IsValue`.
-/

namespace Blotto

open Finset

/-- `∑ sgn(aᵢ - bᵢ)` for lists. -/
def sgnSum : List ℕ → List ℕ → ℤ
  | a :: as, b :: bs => Int.sign ((a : ℤ) - b) + sgnSum as bs
  | _, _ => 0

/-- The six orderings of three parts, with repetition. -/
def perms3 : List ℕ → List (List ℕ)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

/-- Each partition in each of its orderings, with its weight. -/
def expand (L : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  L.flatMap fun p => (perms3 p.1).map fun π => (π, p.2)

lemma mem_perms3 {l π : List ℕ} (h : π ∈ perms3 l) : π.length = 3 ∧ π.sum = l.sum := by
  match l, h with
  | [a, b, c], h =>
    simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

lemma length_perms3 {l : List ℕ} (h : l.length = 3) : (perms3 l).length = 6 := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 h
  rfl

/-- The total weight. -/
def wsum (L : List (List ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

/-- `18 · wsum L` times what the strategy `L` of A obtains against `y`. -/
def scoreA (L : List (List ℕ × ℕ)) (y : List ℕ) : ℤ :=
  ((expand L).map fun p => (p.2 : ℤ) * sgnSum p.1 y).sum

/-- `18 · wsum M` times what the strategy `M` of B concedes against `x`. -/
def scoreB (M : List (List ℕ × ℕ)) (x : List ℕ) : ℤ :=
  ((expand M).map fun q => (q.2 : ℤ) * sgnSum x q.1).sum

/-- All allocations of `B` units to three battlefields. -/
def alloc3 (B : ℕ) : List (List ℕ) :=
  (List.range (B + 1)).flatMap fun a => (List.range (B + 1 - a)).map fun b => [a, b, B - a - b]

/-- Every partition has three parts summing to `A`, and the weights are not all zero. -/
def valid (A : ℕ) (L : List (List ℕ × ℕ)) : Bool :=
  0 < wsum L && L.all fun p => p.1.length == 3 && p.1.sum == A

/-- `L` obtains at least `p / q` against every allocation of `B` units. -/
def checkA (B : ℕ) (L : List (List ℕ × ℕ)) (p q : ℤ) : Bool :=
  (alloc3 B).all fun y => p * (18 * wsum L) ≤ q * scoreA L y

/-- `M` concedes at most `p / q` against every allocation of `A` units. -/
def checkB (A : ℕ) (M : List (List ℕ × ℕ)) (p q : ℤ) : Bool :=
  (alloc3 A).all fun x => q * scoreB M x ≤ p * (18 * wsum M)

/-- A list read as an allocation to three battlefields. -/
def toFun (l : List ℕ) : Fin 3 → ℕ := ![l.getD 0 0, l.getD 1 0, l.getD 2 0]

/-- An allocation to three battlefields as a list. -/
def ofFun (y : Fin 3 → ℕ) : List ℕ := [y 0, y 1, y 2]

lemma mem_alloc3 {B : ℕ} {y : Fin 3 → ℕ} (h : IsAlloc B y) : ofFun y ∈ alloc3 B := by
  unfold IsAlloc at h
  rw [Fin.sum_univ_three] at h
  simp only [alloc3, ofFun, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
    and_true]
  exact ⟨y 0, by omega, y 1, by omega, rfl, rfl, by omega⟩

lemma S_toFun {π : List ℕ} (hπ : π.length = 3) (y : Fin 3 → ℕ) :
    S (toFun π) y = sgnSum π (ofFun y) := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hπ
  simp [S, toFun, ofFun, sgnSum, Fin.sum_univ_three]
  ring

lemma S_toFun' (x : Fin 3 → ℕ) {π : List ℕ} (hπ : π.length = 3) :
    S x (toFun π) = sgnSum (ofFun x) π := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hπ
  simp [S, toFun, ofFun, sgnSum, Fin.sum_univ_three]
  ring

lemma mem_expand {L : List (List ℕ × ℕ)} {A : ℕ} (hL : valid A L = true) {p : List ℕ × ℕ}
    (hp : p ∈ expand L) : p.1.length = 3 ∧ p.1.sum = A := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  simp only [expand, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨r, hr, π, hπ, rfl⟩ := hp
  obtain ⟨-, h2⟩ := hL.2 r hr
  obtain ⟨k1, k2⟩ := mem_perms3 hπ
  exact ⟨k1, k2.trans h2⟩

lemma sum_expand (L : List (List ℕ × ℕ)) (hL : ∀ p ∈ L, p.1.length = 3) (f : ℕ → ℚ) :
    ((expand L).map fun p => f p.2).sum = 6 * (L.map fun p => f p.2).sum := by
  induction L with
  | nil => simp [expand]
  | cons a L ih =>
    have ha := hL a (by simp)
    have := ih fun p hp => hL p (by simp [hp])
    simp only [expand, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at this ⊢
    rw [this, List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, length_perms3 ha,
      nsmul_eq_mul]
    norm_num
    ring

lemma sum_map_div {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ) :
    (L.map fun a => f a / c).sum = (L.map f).sum / c := by
  simp only [div_eq_mul_inv, List.sum_map_mul_right]

/-- The mixed strategy described by `L`. -/
def mixedOf (A : ℕ) (L : List (List ℕ × ℕ)) (hL : valid A L = true) : Mixed 3 A where
  supp := (expand L).map fun p => (toFun p.1, (p.2 : ℚ) / (6 * wsum L))
  alloc := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := mem_expand hL hr
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 h1
    rw [e] at h2
    simp [IsAlloc, toFun, e, Fin.sum_univ_three, ← h2]
    omega
  nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    positivity
  total := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
    rw [List.map_map]
    have := sum_expand L (fun p hp => (hL.2 p hp).1) fun w => (w : ℚ) / (6 * wsum L)
    simp only [Function.comp_def]
    rw [this, sum_map_div L (fun p => (p.2 : ℚ))]
    have hw : (0 : ℚ) < wsum L := by exact_mod_cast hL.1
    have e : (L.map fun p => (p.2 : ℚ)).sum = wsum L := by simp [wsum, Nat.cast_list_sum]; rfl
    rw [e]
    field_simp

lemma gain_mixedOf {A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid A L = true) (y : Fin 3 → ℕ) :
    (mixedOf A L hL).gain y = scoreA L (ofFun y) / (18 * wsum L) := by
  simp only [Mixed.gain, mixedOf, List.map_map, Function.comp_def, scoreA]
  rw [Int.cast_list_sum, List.map_map, ← sum_map_div]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [payoff, S_toFun (mem_expand hL hp).1, Function.comp_apply, Int.cast_mul,
    Int.cast_natCast]
  push_cast
  ring

lemma loss_mixedOf {B : ℕ} {M : List (List ℕ × ℕ)} (hM : valid B M = true) (x : Fin 3 → ℕ) :
    (mixedOf B M hM).loss x = scoreB M (ofFun x) / (18 * wsum M) := by
  simp only [Mixed.loss, mixedOf, List.map_map, Function.comp_def, scoreB]
  rw [Int.cast_list_sum, List.map_map, ← sum_map_div]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [payoff, S_toFun' x (mem_expand hM hp).1, Function.comp_apply, Int.cast_mul,
    Int.cast_natCast]
  push_cast
  ring

/-- The checks are sound: they certify that `p / q` is the value. -/
theorem isValue_of_check {A B : ℕ} {L M : List (List ℕ × ℕ)} {p q : ℤ} (hq : 0 < q)
    (hL : valid A L = true) (hM : valid B M = true) (hA : checkA B L p q = true)
    (hB : checkB A M p q = true) : IsValue A B 3 (p / q) := by
  have wL : (0 : ℚ) < wsum L := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hL; exact_mod_cast hL.1
  have wM : (0 : ℚ) < wsum M := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hM; exact_mod_cast hM.1
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  refine ⟨mixedOf A L hL, mixedOf B M hM, fun y hy => ?_, fun x hx => ?_⟩
  · rw [gain_mixedOf, div_le_div_iff₀ hq' (by positivity)]
    simp only [checkA, List.all_eq_true, decide_eq_true_eq] at hA
    have := hA _ (mem_alloc3 hy)
    have : ((p * (18 * wsum L) : ℤ) : ℚ) ≤ ((q * scoreA L (ofFun y) : ℤ) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  · rw [loss_mixedOf, div_le_div_iff₀ (by positivity) hq']
    simp only [checkB, List.all_eq_true, decide_eq_true_eq] at hB
    have := hB _ (mem_alloc3 hx)
    have : ((q * scoreB M (ofFun x) : ℤ) : ℚ) ≤ ((p * (18 * wsum M) : ℤ) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    linarith

end Blotto
