import Blotto.UpperB

/-!
# Item B5b, part 1: strategies of A given by their deficits (Section 9)

A strategy of A is described by the deficits of its parts below `B + 1`; the other battlefields
receive `B + 1` units.  `DStrat` is a finite list of deficit lists with nonnegative weights summing
to one.  We define mixtures, `{z} + X`, the independent combination `X ⊕ Y`, uniform pairs
`(x, T - x)` over arithmetic progressions, the marginal `M(v)` (the expected number of deficits
equal to `v`), and the passage to a mixed strategy of A, with the lower bound of Lemma 6.
-/

namespace Blotto

open Finset

/-- A strategy of A in deficit form. -/
structure DStrat where
  supp : List (List ℕ × ℚ)
  nonneg : ∀ p ∈ supp, 0 ≤ p.2
  total : (supp.map Prod.snd).sum = 1

lemma sum_map_add' {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

namespace DStrat

/-- Every pure strategy has deficits summing to `C`. -/
def Sums (X : DStrat) (C : ℕ) : Prop := ∀ p ∈ X.supp, p.1.sum = C

/-- Every pure strategy has at most `k` deficits. -/
def Len (X : DStrat) (k : ℕ) : Prop := ∀ p ∈ X.supp, p.1.length ≤ k

/-- Every deficit is at most `B`. -/
def Le (X : DStrat) (B : ℕ) : Prop := ∀ p ∈ X.supp, ∀ d ∈ p.1, d ≤ B

/-- The marginal: the expected number of deficits equal to `v`. -/
def M (X : DStrat) (v : ℕ) : ℚ := (X.supp.map fun p => p.2 * (p.1.count v : ℚ)).sum

lemma Len.mono {X : DStrat} {k k' : ℕ} (h : X.Len k) (hk : k ≤ k') : X.Len k' :=
  fun p hp => (h p hp).trans hk

/-! ### Mixtures -/

/-- The mixture of the strategies `e.1` with weights `e.2`. -/
def mix (L : List (DStrat × ℚ)) (h0 : ∀ e ∈ L, 0 ≤ e.2) (h1 : (L.map Prod.snd).sum = 1) :
    DStrat where
  supp := L.flatMap fun e => e.1.supp.map fun p => (p.1, e.2 * p.2)
  nonneg := by
    intro p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, he, q, hq, rfl⟩ := hp
    exact mul_nonneg (h0 e he) (e.1.nonneg q hq)
  total := by
    rw [sum_flatMap_map]
    rw [← h1]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [List.sum_map_mul_left]
    change e.2 * (e.1.supp.map Prod.snd).sum = e.2
    rw [e.1.total, mul_one]

lemma M_mix (L : List (DStrat × ℚ)) (h0) (h1) (v : ℕ) :
    (mix L h0 h1).M v = (L.map fun e => e.2 * e.1.M v).sum := by
  unfold M mix
  rw [sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  ring

lemma mix_Sums {L : List (DStrat × ℚ)} {h0} {h1} {C : ℕ} (h : ∀ e ∈ L, e.1.Sums C) :
    (mix L h0 h1).Sums C := by
  intro p hp
  simp only [mix, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, he, q, hq, rfl⟩ := hp
  exact h e he q hq

lemma mix_Len {L : List (DStrat × ℚ)} {h0} {h1} {k : ℕ} (h : ∀ e ∈ L, e.1.Len k) :
    (mix L h0 h1).Len k := by
  intro p hp
  simp only [mix, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, he, q, hq, rfl⟩ := hp
  exact h e he q hq

lemma mix_Le {L : List (DStrat × ℚ)} {h0} {h1} {B : ℕ} (h : ∀ e ∈ L, e.1.Le B) :
    (mix L h0 h1).Le B := by
  intro p hp
  simp only [mix, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, he, q, hq, rfl⟩ := hp
  exact h e he q hq

/-! ### Adding a part, independent combination -/

/-- `{z} + X`. -/
def addPart (z : ℕ) (X : DStrat) : DStrat where
  supp := X.supp.map fun p => (z :: p.1, p.2)
  nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact X.nonneg q hq
  total := by rw [List.map_map]; exact X.total

lemma M_addPart (z : ℕ) (X : DStrat) (v : ℕ) :
    (addPart z X).M v = X.M v + if z = v then 1 else 0 := by
  unfold M addPart
  rw [List.map_map]
  simp only [Function.comp_def, List.count_cons, beq_iff_eq]
  have e : ∀ p : List ℕ × ℚ, p.2 * (((p.1.count v + if z = v then 1 else 0 : ℕ)) : ℚ) =
      p.2 * (p.1.count v : ℚ) + p.2 * (if z = v then 1 else 0) := by
    intro p; split_ifs <;> push_cast <;> ring
  simp only [e]
  rw [sum_map_add', List.sum_map_mul_right]
  have := X.total
  rw [show (X.supp.map fun p => p.2) = X.supp.map Prod.snd from rfl, this, one_mul]

lemma addPart_Sums {X : DStrat} {C z : ℕ} (h : X.Sums C) : (addPart z X).Sums (z + C) := by
  intro p hp
  simp only [addPart, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp [h q hq]

lemma addPart_Sums' {X : DStrat} {C z C' : ℕ} (h : X.Sums C) (e : z + C = C') :
    (addPart z X).Sums C' := e ▸ addPart_Sums h

lemma Sums.congr {X : DStrat} {C C' : ℕ} (h : X.Sums C) (e : C = C') : X.Sums C' := e ▸ h

lemma addPart_Len {X : DStrat} {k z : ℕ} (h : X.Len k) : (addPart z X).Len (k + 1) := by
  intro p hp
  simp only [addPart, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp [h q hq]

lemma addPart_Le {X : DStrat} {B z : ℕ} (hz : z ≤ B) (h : X.Le B) : (addPart z X).Le B := by
  intro p hp
  simp only [addPart, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact hz
  · exact h q hq d hd

/-- `X ⊕ Y`: the independent combination. -/
def oplus (X Y : DStrat) : DStrat where
  supp := X.supp.flatMap fun p => Y.supp.map fun q => (p.1 ++ q.1, p.2 * q.2)
  nonneg := by
    intro e he
    simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨p, hp, q, hq, rfl⟩ := he
    exact mul_nonneg (X.nonneg p hp) (Y.nonneg q hq)
  total := by
    rw [sum_flatMap_map]
    have : ∀ p ∈ X.supp, ((Y.supp.map fun q => (p.1 ++ q.1, p.2 * q.2)).map Prod.snd).sum =
        p.2 := by
      intro p _
      rw [List.map_map]
      simp only [Function.comp_def]
      rw [List.sum_map_mul_left]
      have := Y.total
      rw [show (Y.supp.map fun q => q.2) = Y.supp.map Prod.snd from rfl, this, mul_one]
    rw [List.map_congr_left this]
    exact X.total

lemma M_oplus (X Y : DStrat) (v : ℕ) : (oplus X Y).M v = X.M v + Y.M v := by
  unfold M oplus
  rw [sum_flatMap_map]
  have hY := Y.total
  have hX := X.total
  have : ∀ p ∈ X.supp, ((Y.supp.map fun q => (p.1 ++ q.1, p.2 * q.2)).map
      fun e => e.2 * (e.1.count v : ℚ)).sum =
      p.2 * (p.1.count v : ℚ) + p.2 * (Y.supp.map fun q => q.2 * (q.1.count v : ℚ)).sum := by
    intro p _
    rw [List.map_map]
    simp only [Function.comp_def, List.count_append, Nat.cast_add]
    have e : ∀ q : List ℕ × ℚ, p.2 * q.2 * ((p.1.count v : ℚ) + q.1.count v) =
        p.2 * (p.1.count v : ℚ) * q.2 + p.2 * (q.2 * q.1.count v) := by intro q; ring
    simp only [e]
    rw [sum_map_add', List.sum_map_mul_left, List.sum_map_mul_left]
    rw [show (Y.supp.map fun q => q.2) = Y.supp.map Prod.snd from rfl, hY, mul_one]
  rw [List.map_congr_left this, sum_map_add', List.sum_map_mul_right]
  rw [show (X.supp.map fun p => p.2) = X.supp.map Prod.snd from rfl, hX, one_mul]

lemma oplus_Sums {X Y : DStrat} {C₁ C₂ : ℕ} (h₁ : X.Sums C₁) (h₂ : Y.Sums C₂) :
    (oplus X Y).Sums (C₁ + C₂) := by
  intro e he
  simp only [oplus, List.mem_flatMap, List.mem_map] at he
  obtain ⟨p, hp, q, hq, rfl⟩ := he
  simp [h₁ p hp, h₂ q hq]

lemma oplus_Len {X Y : DStrat} {k₁ k₂ : ℕ} (h₁ : X.Len k₁) (h₂ : Y.Len k₂) :
    (oplus X Y).Len (k₁ + k₂) := by
  intro e he
  simp only [oplus, List.mem_flatMap, List.mem_map] at he
  obtain ⟨p, hp, q, hq, rfl⟩ := he
  simp only [List.length_append]
  exact Nat.add_le_add (h₁ p hp) (h₂ q hq)

lemma oplus_Le {X Y : DStrat} {B : ℕ} (h₁ : X.Le B) (h₂ : Y.Le B) : (oplus X Y).Le B := by
  intro e he
  simp only [oplus, List.mem_flatMap, List.mem_map] at he
  obtain ⟨p, hp, q, hq, rfl⟩ := he
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with hd | hd
  · exact h₁ p hp d hd
  · exact h₂ q hq d hd

/-- A pure strategy. -/
def pure (l : List ℕ) : DStrat where
  supp := [(l, 1)]
  nonneg := by simp
  total := by simp

lemma M_pure (l : List ℕ) (v : ℕ) : (pure l).M v = l.count v := by simp [M, pure]
lemma pure_Sums {l : List ℕ} {C : ℕ} (h : l.sum = C) : (pure l).Sums C := by simp [Sums, pure, h]
lemma pure_Len {l : List ℕ} {k : ℕ} (h : l.length ≤ k) : (pure l).Len k := by simp [Len, pure, h]
lemma pure_Le {l : List ℕ} {B : ℕ} (h : ∀ d ∈ l, d ≤ B) : (pure l).Le B := by
  simpa [Le, pure] using h

/-! ### Uniform pairs over arithmetic progressions -/

/-- The pair `(x, T - x)` with `x = lo + step·i`, `i < m`, uniform (`m ≥ 1`). -/
def pairAP (T lo step m : ℕ) (hm : 1 ≤ m) : DStrat where
  supp := (List.range m).map fun i => ([lo + step * i, T - (lo + step * i)], (1 : ℚ) / m)
  nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    positivity
  total := by
    rw [List.map_map, list_range_sum]
    simp only [Function.comp_apply, sum_const, card_range, nsmul_eq_mul]
    have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp

lemma pairAP_Sums {T lo step m : ℕ} {hm : 1 ≤ m} (h : lo + step * (m - 1) ≤ T) :
    (pairAP T lo step m hm).Sums T := by
  intro p hp
  simp only [pairAP, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have : step * i ≤ step * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  simp; omega

lemma pairAP_Len {T lo step m : ℕ} {hm : 1 ≤ m} : (pairAP T lo step m hm).Len 2 := by
  intro p hp
  simp only [pairAP, List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  simp

lemma pairAP_Le {T lo step m B : ℕ} {hm : 1 ≤ m} (h1 : lo + step * (m - 1) ≤ B) (h2 : T ≤ B + lo) :
    (pairAP T lo step m hm).Le B := by
  intro p hp
  simp only [pairAP, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have : step * i ≤ step * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

lemma count_pair (a b v : ℕ) :
    ([a, b].count v : ℚ) = (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> norm_num

/-- The marginal of a pair: `(1/m) ∑ᵢ ([xᵢ = v] + [T - xᵢ = v])`. -/
lemma M_pairAP (T lo step m : ℕ) (hm : 1 ≤ m) (v : ℕ) :
    (pairAP T lo step m hm).M v = (1 / m : ℚ) * ∑ i ∈ range m,
      (((if lo + step * i = v then 1 else 0) +
        (if T - (lo + step * i) = v then 1 else 0)) : ℚ) := by
  unfold M pairAP
  rw [List.map_map, list_range_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, count_pair]

lemma pickQ (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (a : ℕ)
    (hP : ∀ i < N, P i ↔ Q ∧ i = a) :
    ∑ i ∈ range N, ((if P i then 1 else 0 : ℚ)) = if Q ∧ a < N then 1 else 0 := by
  split_ifs with h
  · rw [sum_eq_single a]
    · rw [ite_T ((hP a h.2).2 ⟨h.1, rfl⟩)]
    · intro i hi hia
      simp only [mem_range] at hi
      rw [ite_F (fun hp => hia ((hP i hi).1 hp).2)]
    · intro ha; simp only [mem_range] at ha; exact absurd h.2 ha
  · refine sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    rw [ite_F]
    intro hp
    obtain ⟨hq, rfl⟩ := (hP i hi).1 hp
    exact h ⟨hq, hi⟩

/-- `U(T)` over `x ∈ [lo, lo + m - 1]` with `T = 2lo + m - 1`: marginal `2/m` on the range. -/
lemma M_pair1 (T lo m : ℕ) (hm : 1 ≤ m) (hT : T = 2 * lo + (m - 1)) (v : ℕ) :
    (pairAP T lo 1 m hm).M v = if lo ≤ v ∧ v < lo + m then (2 : ℚ) / m else 0 := by
  rw [M_pairAP]
  simp only [one_mul]
  rw [sum_add_distrib, pickQ m _ (lo ≤ v) (v - lo) (fun i hi => by omega),
    pickQ m _ (v ≤ T - lo) (T - lo - v) (fun i hi => by omega)]
  split_ifs <;> first | omega | ring

/-- A pair with both parts of the parity of `lo`, `x ∈ {lo, lo + 2, …, lo + 2(m-1)}`,
`T = 2lo + 2(m-1)`: marginal `2/m` on the progression. -/
lemma M_pair2 (T lo m : ℕ) (hm : 1 ≤ m) (hT : T = 2 * lo + 2 * (m - 1)) (v : ℕ) :
    (pairAP T lo 2 m hm).M v =
      if lo ≤ v ∧ v < lo + 2 * m ∧ v % 2 = lo % 2 then (2 : ℚ) / m else 0 := by
  rw [M_pairAP]
  rw [sum_add_distrib, pickQ m _ (lo ≤ v ∧ v % 2 = lo % 2) ((v - lo) / 2) (fun i hi => by omega),
    pickQ m _ (v ≤ T - lo ∧ v % 2 = lo % 2) ((T - lo - v) / 2) (fun i hi => by omega)]
  split_ifs <;> first | omega | ring

/-! ### Strategies of A -/

lemma getD_cases (l : List ℕ) (k : ℕ) : l.getD k 0 ∈ l ∨ l.getD k 0 = 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getD_cons_succ]
      rcases ih k with h | h
      · exact Or.inl (List.mem_cons_of_mem a h)
      · exact Or.inr h

lemma sum_getD (l : List ℕ) {K : ℕ} (h : l.length ≤ K) : ∑ k : Fin K, l.getD k 0 = l.sum := by
  induction l generalizing K with
  | nil => simp
  | cons a t ih =>
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.sum_cons]
    rw [ih (by simp at h; omega)]

lemma card_getD (l : List ℕ) {K : ℕ} (h : l.length ≤ K) {v : ℕ} (hv : v ≠ 0) :
    ((univ.filter fun k : Fin K => l.getD k 0 = v).card : ℚ) = l.count v := by
  rw [Finset.card_filter]
  push_cast
  induction l generalizing K with
  | nil => simp [Ne.symm hv]
  | cons a t ih =>
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.count_cons, beq_iff_eq]
    rw [ih (by simp at h; omega)]
    split_ifs <;> push_cast <;> ring

/-- The mixed strategy of A with the deficits of `X` and `B + 1` units elsewhere. -/
def toMixed (X : DStrat) (K B C : ℕ) (hS : X.Sums C) (hL : X.Len K) (hB : X.Le B) :
    Mixed K (K * (B + 1) - C) where
  supp := X.supp.map fun p => (fun k : Fin K => B + 1 - p.1.getD k 0, p.2)
  alloc := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    change ∑ k : Fin K, (B + 1 - p.1.getD k 0) = K * (B + 1) - C
    have hle : ∀ k : Fin K, p.1.getD k 0 ≤ B + 1 := fun k => by
      rcases getD_cases p.1 k with h | h
      · have := hB p hp _ h; omega
      · omega
    have e : ∑ k : Fin K, (B + 1 - p.1.getD k 0) + ∑ k : Fin K, p.1.getD k 0 = K * (B + 1) := by
      rw [← sum_add_distrib]
      rw [sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)]
      simp
    rw [sum_getD p.1 (hL p hp), hS p hp] at e
    omega
  nonneg := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact X.nonneg p hp
  total := by rw [List.map_map]; exact X.total

lemma toMixed_parts {X : DStrat} {K B C : ℕ} {hS : X.Sums C} {hL : X.Len K} {hB : X.Le B} :
    ∀ p ∈ (toMixed X K B C hS hL hB).supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1 := by
  intro q hq k
  simp only [toMixed, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rcases getD_cases p.1 k with h | h
  · have := hB p hp _ h; simp only; omega
  · simp only; omega

lemma toMixed_M {X : DStrat} {K B C : ℕ} {hS : X.Sums C} {hL : X.Len K} {hB : X.Le B}
    {v : ℕ} (hv : 1 ≤ v) : (toMixed X K B C hS hL hB).M B v = X.M v := by
  unfold Mixed.M DStrat.M toMixed
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply]
  congr 1
  have e : (univ.filter fun k : Fin K => B + 1 - p.1.getD k 0 + v = B + 1) =
      univ.filter fun k : Fin K => p.1.getD k 0 = v := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    rcases getD_cases p.1 k with h | h
    · have := hB p hp _ h; omega
    · omega
  rw [e, card_getD p.1 (hL p hp) (by omega)]

/-- `v` is a lower bound for the value: some strategy of A gains at least `v` against every
allocation of B. -/
def _root_.Blotto.IsLower (A B K : ℕ) (v : ℚ) : Prop :=
  ∃ ξ : Mixed K A, ∀ y : Fin K → ℕ, IsAlloc B y → v ≤ ξ.gain y

lemma _root_.Blotto.isValue_of {A B K : ℕ} {v : ℚ} (h₁ : IsLower A B K v) (h₂ : IsUpper A B K v) :
    IsValue A B K v := by
  obtain ⟨ξ, hξ⟩ := h₁
  obtain ⟨η, hη⟩ := h₂
  exact ⟨ξ, η, hξ, hη⟩

/-- The first half of Lemma 4 for deficit strategies: if `∑ₗ Φ_M(bₗ) ≤ D` for every partition `b`
of `B`, then `v(A, B, K) ≥ 1 - D/K²` with `A = K(B+1) - C`. -/
theorem lower_of_Phi {K : ℕ} (hK : 0 < K) {B C : ℕ} (X : DStrat) (hS : X.Sums C) (hL : X.Len K)
    (hB : X.Le B) {D : ℚ} (h : ∀ b : Fin K → ℕ, IsAlloc B b → ∑ l, Phi B X.M (b l) ≤ D) :
    IsLower (K * (B + 1) - C) B K (1 - D / K ^ 2) := by
  set ξ := toMixed X K B C hS hL hB
  refine ⟨ξ.shuffle, fun y hy => ?_⟩
  have hK2 : (0 : ℚ) < K ^ 2 := by positivity
  rw [Mixed.gain_shuffle hK, le_div_iff₀ hK2, Mixed.lgain_deficit ξ toMixed_parts y hy]
  have e : ∀ x, Phi B (ξ.M B) x = Phi B X.M x := fun x =>
    sum_congr rfl fun v hv => by simp only [mem_Icc] at hv; rw [toMixed_M hv.1]
  simp only [e]
  have := h y hy
  have e2 : (1 - D / K ^ 2) * K ^ 2 = K ^ 2 - D := by field_simp
  rw [e2]; linarith

/-- With Lemma 6(a): `δ(t) ≤ λt` on `[0, B]` and `λB ≤ D`. -/
theorem lower_of_lin {K : ℕ} (hK : 0 < K) {B C : ℕ} (X : DStrat) (hS : X.Sums C) (hL : X.Len K)
    (hB : X.Le B) {lam D : ℚ} (hlin : ∀ t ≤ B, Phi B X.M t ≤ lam * t) (hD : lam * B ≤ D) :
    IsLower (K * (B + 1) - C) B K (1 - D / K ^ 2) :=
  lower_of_Phi hK X hS hL hB fun b hb => (cert_a _ lam hlin b hb).trans hD

/-- With Lemma 6(b): `δ` superadditive and `δ(B) ≤ D`. -/
theorem lower_of_sup {K : ℕ} (hK : 0 < K) {B C : ℕ} (X : DStrat) (hS : X.Sums C) (hL : X.Len K)
    (hB : X.Le B) {D : ℚ}
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B →
      Phi B X.M t₁ + Phi B X.M t₂ ≤ Phi B X.M (t₁ + t₂)) (hD : Phi B X.M B ≤ D) :
    IsLower (K * (B + 1) - C) B K (1 - D / K ^ 2) :=
  lower_of_Phi hK X hS hL hB fun b hb => (cert_b_Phi _ hsup b hb).trans hD

/-! ### Blocks and shortfalls -/

/-- `𝖤 = (2i, B - 2i)`, `0 ≤ i ≤ n`, for `B = 2n`. -/
def blkE (n : ℕ) : DStrat := pairAP (2 * n) 0 2 (n + 1) (by omega)

/-- `𝖯 = U_ee(B + 2)` for `B = 2n`. -/
def blkP (n : ℕ) (hn : 1 ≤ n) : DStrat := pairAP (2 * n + 2) 2 2 n hn

/-- `𝖮 = U_oo(B + 1)` for `B = 2N - 1`. -/
def blkO (N : ℕ) (hN : 1 ≤ N) : DStrat := pairAP (2 * N) 1 2 N hN

lemma blkE_Sums (n : ℕ) : (blkE n).Sums (2 * n) := pairAP_Sums (by omega)
lemma blkE_Len (n : ℕ) : (blkE n).Len 2 := pairAP_Len
lemma blkE_Le (n : ℕ) : (blkE n).Le (2 * n) := pairAP_Le (by omega) (by omega)
lemma blkE_M (n v : ℕ) (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (blkE n).M v = if v % 2 = 0 then (2 : ℚ) / (n + 1) else 0 := by
  rw [blkE, M_pair2 _ _ _ _ (by omega)]
  split_ifs <;> first | omega | push_cast; ring

lemma blkP_Sums {n : ℕ} (hn : 1 ≤ n) : (blkP n hn).Sums (2 * n + 2) := pairAP_Sums (by omega)
lemma blkP_Len {n : ℕ} (hn : 1 ≤ n) : (blkP n hn).Len 2 := pairAP_Len
lemma blkP_Le {n : ℕ} (hn : 1 ≤ n) : (blkP n hn).Le (2 * n) := pairAP_Le (by omega) (by omega)
lemma blkP_M {n : ℕ} (hn : 1 ≤ n) (v : ℕ) (hv : 1 ≤ v) (hv' : v ≤ 2 * n) :
    (blkP n hn).M v = if v % 2 = 0 then (2 : ℚ) / n else 0 := by
  rw [blkP, M_pair2 _ _ _ _ (by omega)]
  split_ifs <;> first | omega | rfl

lemma blkO_Sums {N : ℕ} (hN : 1 ≤ N) : (blkO N hN).Sums (2 * N) := pairAP_Sums (by omega)
lemma blkO_Len {N : ℕ} (hN : 1 ≤ N) : (blkO N hN).Len 2 := pairAP_Len
lemma blkO_Le {N : ℕ} (hN : 1 ≤ N) : (blkO N hN).Le (2 * N - 1) := pairAP_Le (by omega) (by omega)
lemma blkO_M {N : ℕ} (hN : 1 ≤ N) (v : ℕ) (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    (blkO N hN).M v = if v % 2 = 1 then (2 : ℚ) / N else 0 := by
  rw [blkO, M_pair2 _ _ _ _ (by omega)]
  split_ifs <;> first | omega | rfl

end DStrat

lemma Phi_congr {B : ℕ} {μ ν : ℕ → ℚ} (h : ∀ v, 1 ≤ v → v ≤ B → μ v = ν v) (x : ℕ) :
    Phi B μ x = Phi B ν x :=
  sum_congr rfl fun v hv => by simp only [mem_Icc] at hv; rw [h v hv.1 hv.2]

lemma Phi_add (B : ℕ) (μ ν : ℕ → ℚ) (x : ℕ) :
    Phi B (fun v => μ v + ν v) x = Phi B μ x + Phi B ν x := by
  unfold Phi; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

lemma Phi_oplus (B : ℕ) (X Y : DStrat) (x : ℕ) :
    Phi B (DStrat.oplus X Y).M x = Phi B X.M x + Phi B Y.M x := by
  rw [← Phi_add]; exact Phi_congr (fun v _ _ => DStrat.M_oplus X Y v) x

/-- A marginal equal to `λ` on the values of the parity of `B` has `δ(t) = λt` (Lemma 5). -/
lemma Phi_lin {B : ℕ} {μ : ℕ → ℚ} {lam : ℚ}
    (h : ∀ v, 1 ≤ v → v ≤ B → μ v = if v % 2 = B % 2 then lam else 0) {x : ℕ} (hx : x ≤ B) :
    Phi B μ x = lam * x := by
  rw [← Phi_parity B lam hx]
  exact Phi_congr (fun v h1 h2 => by rw [h v h1 h2]; simp [h1, h2]) x

namespace DStrat

end DStrat

end Blotto
