import Blotto.Range32Defs

/-!
# Theorem 32, `K = 3`: a faster checker for value certificates

The checker `isValue_of_check` of `Check3.lean` expands each partition into its six orderings.  A
partition `a` played in a uniformly random order obtains `(1/9) ∑_{k,l} sgn(a_k - y_l)` against
`y`, so a strategy `L` of A obtains `∑_l f(y_l) / (9 · wsum L)` against `y`, where
`f(t) = ∑_{a} w_a ∑_k sgn(a_k - t)` (`profA`); likewise a strategy `M` of B concedes
`∑_k g(x_k) / (9 · wsum M)` against `x`, where `g(t) = ∑_b w_b ∑_l sgn(t - b_l)` (`profB`).
`checkA3` and `checkB3` tabulate `f` on `0, …, B` and `g` on `0, …, A` once and compare, in
integer arithmetic, with the claimed value `p / q` for every allocation of the opponent.
`isValue_of_check3` proves the checks sound.
-/

namespace Blotto

/-- `∑_k sgn(a_k - t)`. -/
def rowSum (a : List ℕ) (t : ℕ) : ℤ := (a.map fun x : ℕ => Int.sign ((x : ℤ) - t)).sum

/-- `∑_l sgn(t - b_l)`. -/
def colSum (b : List ℕ) (t : ℕ) : ℤ := (b.map fun x : ℕ => Int.sign ((t : ℤ) - x)).sum

/-- `f(t) = ∑_a w_a ∑_k sgn(a_k - t)`. -/
def profA (L : List (List ℕ × ℕ)) (t : ℕ) : ℤ := (L.map fun p => (p.2 : ℤ) * rowSum p.1 t).sum

/-- `g(t) = ∑_b w_b ∑_l sgn(t - b_l)`. -/
def profB (M : List (List ℕ × ℕ)) (t : ℕ) : ℤ := (M.map fun q => (q.2 : ℤ) * colSum q.1 t).sum

/-- The sum of a table at the three entries of an allocation. -/
def tri (T : List ℤ) (y : List ℕ) : ℤ :=
  T.getD (y.getD 0 0) 0 + T.getD (y.getD 1 0) 0 + T.getD (y.getD 2 0) 0

/-- `L` obtains at least `p / q` against every allocation of `B` units. -/
def checkA3 (B : ℕ) (L : List (List ℕ × ℕ)) (p q : ℤ) : Bool :=
  let T := (List.range (B + 1)).map (profA L)
  let c := p * (9 * wsum L)
  (alloc3 B).all fun y => c ≤ q * tri T y

/-- `M` concedes at most `p / q` against every allocation of `A` units. -/
def checkB3 (A : ℕ) (M : List (List ℕ × ℕ)) (p q : ℤ) : Bool :=
  let T := (List.range (A + 1)).map (profB M)
  let c := p * (9 * wsum M)
  (alloc3 A).all fun x => q * tri T x ≤ c

lemma rowSum3 (a b c t : ℕ) :
    rowSum [a, b, c] t = Int.sign ((a : ℤ) - t) + Int.sign ((b : ℤ) - t) + Int.sign ((c : ℤ) - t) := by
  simp only [rowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma colSum3 (a b c t : ℕ) :
    colSum [a, b, c] t = Int.sign ((t : ℤ) - a) + Int.sign ((t : ℤ) - b) + Int.sign ((t : ℤ) - c) := by
  simp only [colSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma perms3_sgn (a b c y0 y1 y2 : ℕ) :
    ((perms3 [a, b, c]).map fun π => sgnSum π [y0, y1, y2]).sum =
      2 * (rowSum [a, b, c] y0 + rowSum [a, b, c] y1 + rowSum [a, b, c] y2) := by
  rw [rowSum3, rowSum3, rowSum3]
  simp only [perms3, sgnSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma perms3_sgn' (a b c x0 x1 x2 : ℕ) :
    ((perms3 [a, b, c]).map fun π => sgnSum [x0, x1, x2] π).sum =
      2 * (colSum [a, b, c] x0 + colSum [a, b, c] x1 + colSum [a, b, c] x2) := by
  rw [colSum3, colSum3, colSum3]
  simp only [perms3, sgnSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma scoreA_eq (L : List (List ℕ × ℕ)) (hL : ∀ p ∈ L, p.1.length = 3) (y0 y1 y2 : ℕ) :
    scoreA L [y0, y1, y2] = 2 * (profA L y0 + profA L y1 + profA L y2) := by
  induction L with
  | nil => simp [scoreA, profA, expand]
  | cons r L ih =>
    have ih := ih fun p hp => hL p (by simp [hp])
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (hL r (by simp))
    obtain ⟨l, w⟩ := r
    simp only at e
    subst e
    simp only [scoreA, profA, expand, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.map_map]
    have h := perms3_sgn a b c y0 y1 y2
    have : ((perms3 [a, b, c]).map ((fun p : List ℕ × ℕ => (p.2 : ℤ) * sgnSum p.1 [y0, y1, y2]) ∘
        fun π => (π, w))).sum = w * ((perms3 [a, b, c]).map fun π => sgnSum π [y0, y1, y2]).sum := by
      rw [← List.sum_map_mul_left]; rfl
    rw [this, h]
    ring

lemma scoreB_eq (M : List (List ℕ × ℕ)) (hM : ∀ p ∈ M, p.1.length = 3) (x0 x1 x2 : ℕ) :
    scoreB M [x0, x1, x2] = 2 * (profB M x0 + profB M x1 + profB M x2) := by
  induction M with
  | nil => simp [scoreB, profB, expand]
  | cons r M ih =>
    have ih := ih fun p hp => hM p (by simp [hp])
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (hM r (by simp))
    obtain ⟨l, w⟩ := r
    simp only at e
    subst e
    simp only [scoreB, profB, expand, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.map_map]
    have h := perms3_sgn' a b c x0 x1 x2
    have : ((perms3 [a, b, c]).map ((fun p : List ℕ × ℕ => (p.2 : ℤ) * sgnSum [x0, x1, x2] p.1) ∘
        fun π => (π, w))).sum = w * ((perms3 [a, b, c]).map fun π => sgnSum [x0, x1, x2] π).sum := by
      rw [← List.sum_map_mul_left]; rfl
    rw [this, h]
    ring

lemma getD_table (f : ℕ → ℤ) {n t : ℕ} (ht : t ≤ n) :
    ((List.range (n + 1)).map f).getD t 0 = f t := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma valid_length {A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid A L = true) :
    ∀ p ∈ L, p.1.length = 3 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  exact fun p hp => (hL.2 p hp).1

lemma checkA_of_checkA3 {A B : ℕ} {L : List (List ℕ × ℕ)} {p q : ℤ} (hL : valid A L = true)
    (h : checkA3 B L p q = true) : checkA B L p q = true := by
  simp only [checkA3, checkA, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro y hy
  have hy' := hy
  simp only [alloc3, List.mem_flatMap, List.mem_range, List.mem_map] at hy'
  obtain ⟨a, ha, b, hb, rfl⟩ := hy'
  have := h _ hy
  simp only [tri, List.getD_cons_zero, List.getD_cons_succ] at this
  rw [getD_table _ (by omega), getD_table _ (by omega), getD_table _ (by omega)] at this
  rw [scoreA_eq L (valid_length hL)]
  nlinarith

lemma checkB_of_checkB3 {A B : ℕ} {M : List (List ℕ × ℕ)} {p q : ℤ} (hM : valid B M = true)
    (h : checkB3 A M p q = true) : checkB A M p q = true := by
  simp only [checkB3, checkB, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro x hx
  have hx' := hx
  simp only [alloc3, List.mem_flatMap, List.mem_range, List.mem_map] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  have := h _ hx
  simp only [tri, List.getD_cons_zero, List.getD_cons_succ] at this
  rw [getD_table _ (by omega), getD_table _ (by omega), getD_table _ (by omega)] at this
  rw [scoreB_eq M (valid_length hM)]
  nlinarith

/-- The faster checks are sound: they certify that `p / q` is the value. -/
theorem isValue_of_check3 {A B : ℕ} {L M : List (List ℕ × ℕ)} {p q : ℤ} (hq : 0 < q)
    (hL : valid A L = true) (hM : valid B M = true) (hA : checkA3 B L p q = true)
    (hB : checkB3 A M p q = true) : IsValue A B 3 (p / q) :=
  isValue_of_check hq hL hM (checkA_of_checkA3 hL hA) (checkB_of_checkB3 hM hB)

/-- With `K = 3`, `R = A mod 3` is 1 or 2 in every case of Theorem 5, so `2R ≠ K` and the printed
formula exceeds `V*` by `1/((A-R)(A+3-R))`. -/
theorem printed_sub_Vstar_K3 {A B : ℕ} (h : Thm5Hyp A B 3) :
    printed A B 3 - Vstar A B 3 = 1 / (((A : ℚ) - (A % 3 : ℕ)) * (A + 3 - (A % 3 : ℕ))) := by
  obtain ⟨-, hA, hd, -⟩ := h
  have hR : A % 3 = 1 ∨ A % 3 = 2 := by omega
  unfold printed Vstar
  rcases hR with hR | hR <;> rw [hR] <;> push_cast
  · rw [show max (1 : ℚ) (3 - 1) = 2 by norm_num, show min (1 : ℚ) (3 - 1) = 1 by norm_num]
    ring
  · rw [show max (2 : ℚ) (3 - 2) = 2 by norm_num, show min (2 : ℚ) (3 - 2) = 1 by norm_num]
    ring

/-- In every case of Theorem 5 with `K = 3` the printed formula differs from `V*`. -/
theorem printed_ne_Vstar_K3 {A B : ℕ} (h : Thm5Hyp A B 3) : printed A B 3 ≠ Vstar A B 3 := by
  have e := printed_sub_Vstar_K3 h
  obtain ⟨-, hA, hd, -⟩ := h
  have hA' : (3 : ℚ) < A := by exact_mod_cast hA
  have hR : ((A % 3 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast (by omega : A % 3 ≤ 2)
  intro h'
  rw [h', sub_self] at e
  have : (0 : ℚ) < 1 / (((A : ℚ) - (A % 3 : ℕ)) * (A + 3 - (A % 3 : ℕ))) := by
    apply div_pos one_pos; apply mul_pos <;> linarith
  linarith

end Blotto
