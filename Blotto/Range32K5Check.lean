import Blotto.Lotto
import Blotto.Range32Defs

/-!
# Theorem 32: a checker for value certificates with `K` battlefields

Used for `K = 5` and `K = 6`.  A strategy is a list of partitions (lists of `K` parts) with
whole-number weights; by Lemma 1 (`lotto_form`) it suffices to certify the Lotto form, in which a
partition `a` of A meets a partition `b` of B with payoff `S(a,b)/K²`,
`S(a,b) = ∑ₖ ∑ₗ sgn(aₖ - bₗ)`.

Against an allocation `b` of B, the strategy `L = (aₚ, wₚ)` of A obtains `∑ₗ f(bₗ) / (K² W)`
with `W = ∑ wₚ` and `f(t) = ∑ₚ wₚ ∑ₖ sgn(aₚₖ - t)`, as the paper describes.  We use the
natural-number function `F(t) = f(t) + K W` (each sign shifted by one).  The minimum of
`∑ₗ F(bₗ)` over the allocations of `B` units is bounded below through tables `H₁, …, H_K`
supplied with the certificate (a min-plus dynamic programme): `H₁(s) ≤ F(s)` and
`H_{j+1}(s) ≤ F(t) + H_j(s - t)` for `t ≤ s ≤ B`; then `∑ₗ F(bₗ) ≥ H_K(B)`.  The other player is
treated in the same way with upper bounds.  All checks are in natural-number or integer
arithmetic and are evaluated by the kernel (`decide +kernel`).
-/

namespace Blotto.R32K56

open Finset

/-- `sgn(a - t) + 1`. -/
def cS (a t : ℕ) : ℕ := if t < a then 2 else if a = t then 1 else 0

/-- `∑ₖ (sgn(aₖ - t) + 1)`. -/
def rowF (l : List ℕ) (t : ℕ) : ℕ := (l.map fun a => cS a t).sum

/-- `∑ₗ (sgn(t - bₗ) + 1)`. -/
def colF (l : List ℕ) (t : ℕ) : ℕ := (l.map fun b => cS t b).sum

/-- `F(t) = ∑ₚ wₚ ∑ₖ (sgn(aₚₖ - t) + 1)` for the strategy `L` of A. -/
def fA (L : List (List ℕ × ℕ)) (t : ℕ) : ℕ := (L.map fun p => p.2 * rowF p.1 t).sum

/-- `G(t) = ∑_q w_q ∑ₗ (sgn(t - b_{ql}) + 1)` for the strategy `M` of B. -/
def fB (M : List (List ℕ × ℕ)) (t : ℕ) : ℕ := (M.map fun q => q.2 * colF q.1 t).sum

/-- The total weight. -/
def wsum (L : List (List ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

/-- Every partition has `K` parts summing to `A`, and the weights are not all zero. -/
def valid (K A : ℕ) (L : List (List ℕ × ℕ)) : Bool :=
  0 < wsum L && L.all fun p => p.1.length == K && p.1.sum == A

/-- The table `F` agrees with `f` on `0, …, S`. -/
def tabOK (F : List ℕ) (f : ℕ → ℕ) (S : ℕ) : Bool :=
  (List.range (S + 1)).all fun t => F.getD t 0 == f t

/-- One step of the min-plus programme. -/
def stepLow (F prev cur : List ℕ) (S : ℕ) : Bool :=
  (List.range (S + 1)).all fun s => (List.range (s + 1)).all fun t =>
    cur.getD s 0 ≤ F.getD t 0 + prev.getD (s - t) 0

/-- One step of the max-plus programme. -/
def stepHigh (F prev cur : List ℕ) (S : ℕ) : Bool :=
  (List.range (S + 1)).all fun s => (List.range (s + 1)).all fun t =>
    F.getD t 0 + prev.getD (s - t) 0 ≤ cur.getD s 0

def chainLow (F : List ℕ) (S : ℕ) : List (List ℕ) → Bool
  | a :: b :: r => stepLow F a b S && chainLow F S (b :: r)
  | _ => true

def chainHigh (F : List ℕ) (S : ℕ) : List (List ℕ) → Bool
  | a :: b :: r => stepHigh F a b S && chainHigh F S (b :: r)
  | _ => true

/-- The last table. -/
def lastD : List (List ℕ) → List ℕ
  | [] => []
  | [a] => a
  | _ :: b :: r => lastD (b :: r)

/-- The tables `T = [H₁, …, H_K]` are lower bounds. -/
def lowOK (F : List ℕ) (T : List (List ℕ)) (S K : ℕ) : Bool :=
  T.length == K && ((List.range (S + 1)).all fun s => (T.headD []).getD s 0 ≤ F.getD s 0) &&
    chainLow F S T

/-- The tables `T = [H₁, …, H_K]` are upper bounds. -/
def highOK (F : List ℕ) (T : List (List ℕ)) (S K : ℕ) : Bool :=
  T.length == K && ((List.range (S + 1)).all fun s => F.getD s 0 ≤ (T.headD []).getD s 0) &&
    chainHigh F S T

/-! ### Soundness of the tables -/

/-- `cur` bounds `∑ F(yᵢ)` below for lists of length `n` with sum at most `S`. -/
def GoodLow (F : List ℕ) (S : ℕ) (cur : List ℕ) (n : ℕ) : Prop :=
  ∀ ys : List ℕ, ys.length = n → ys.sum ≤ S → cur.getD ys.sum 0 ≤ (ys.map (F.getD · 0)).sum

def GoodHigh (F : List ℕ) (S : ℕ) (cur : List ℕ) (n : ℕ) : Prop :=
  ∀ ys : List ℕ, ys.length = n → ys.sum ≤ S → (ys.map (F.getD · 0)).sum ≤ cur.getD ys.sum 0

lemma goodLow_step {F prev cur : List ℕ} {S n : ℕ} (hp : GoodLow F S prev n)
    (h : stepLow F prev cur S = true) : GoodLow F S cur (n + 1) := by
  intro ys hl hs
  match ys, hl with
  | y :: zs, hl =>
    simp only [List.length_cons, add_left_inj] at hl
    simp only [List.sum_cons, List.map_cons] at hs ⊢
    simp only [stepLow, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h1 := h (y + zs.sum) (by omega) y (by omega)
    have h2 := hp zs hl (by omega)
    rw [show y + zs.sum - y = zs.sum by omega] at h1
    omega

lemma goodHigh_step {F prev cur : List ℕ} {S n : ℕ} (hp : GoodHigh F S prev n)
    (h : stepHigh F prev cur S = true) : GoodHigh F S cur (n + 1) := by
  intro ys hl hs
  match ys, hl with
  | y :: zs, hl =>
    simp only [List.length_cons, add_left_inj] at hl
    simp only [List.sum_cons, List.map_cons] at hs ⊢
    simp only [stepHigh, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h1 := h (y + zs.sum) (by omega) y (by omega)
    have h2 := hp zs hl (by omega)
    rw [show y + zs.sum - y = zs.sum by omega] at h1
    omega

lemma goodLow_chain {F : List ℕ} {S : ℕ} :
    ∀ (r : List (List ℕ)) (a : List ℕ) (n : ℕ), GoodLow F S a n → chainLow F S (a :: r) = true →
      GoodLow F S (lastD (a :: r)) (n + r.length)
  | [], a, n, h, _ => by simpa [lastD] using h
  | b :: r, a, n, h, hc => by
    simp only [chainLow, Bool.and_eq_true] at hc
    have := goodLow_chain r b (n + 1) (goodLow_step h hc.1) hc.2
    simpa [lastD, Nat.add_assoc, Nat.add_comm 1] using this

lemma goodHigh_chain {F : List ℕ} {S : ℕ} :
    ∀ (r : List (List ℕ)) (a : List ℕ) (n : ℕ), GoodHigh F S a n →
      chainHigh F S (a :: r) = true → GoodHigh F S (lastD (a :: r)) (n + r.length)
  | [], a, n, h, _ => by simpa [lastD] using h
  | b :: r, a, n, h, hc => by
    simp only [chainHigh, Bool.and_eq_true] at hc
    have := goodHigh_chain r b (n + 1) (goodHigh_step h hc.1) hc.2
    simpa [lastD, Nat.add_assoc, Nat.add_comm 1] using this

lemma goodLow_of_lowOK {F : List ℕ} {T : List (List ℕ)} {S K : ℕ} (h : lowOK F T S K = true) :
    GoodLow F S (lastD T) K := by
  simp only [lowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hlen, h0⟩, hc⟩ := h
  match T, hlen, h0, hc with
  | [], hlen, _, _ =>
    intro ys hl _
    simp only [List.length_nil] at hlen
    subst hlen
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [lastD]
  | a :: r, hlen, h0, hc =>
    have base : GoodLow F S a 1 := by
      intro ys hl hs
      match ys, hl with
      | [y], _ => simpa using h0 y (by simpa using hs)
    have := goodLow_chain r a 1 base hc
    simp only [List.length_cons] at hlen
    rwa [Nat.add_comm, hlen] at this

lemma goodHigh_of_highOK {F : List ℕ} {T : List (List ℕ)} {S K : ℕ}
    (h : highOK F T S K = true) : GoodHigh F S (lastD T) K := by
  simp only [highOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hlen, h0⟩, hc⟩ := h
  match T, hlen, h0, hc with
  | [], hlen, _, _ =>
    intro ys hl _
    simp only [List.length_nil] at hlen
    subst hlen
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [lastD]
  | a :: r, hlen, h0, hc =>
    have base : GoodHigh F S a 1 := by
      intro ys hl hs
      match ys, hl with
      | [y], _ => simpa using h0 y (by simpa using hs)
    have := goodHigh_chain r a 1 base hc
    simp only [List.length_cons] at hlen
    rwa [Nat.add_comm, hlen] at this

/-! ### From lists to allocations -/

variable {K : ℕ}

/-- A list read as an allocation to `K` battlefields. -/
def toF (K : ℕ) (l : List ℕ) : Fin K → ℕ := fun i => l.getD i 0

lemma sum_getD {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ (l : List ℕ), ∑ i : Fin l.length, g (l.getD i 0) = (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.map_cons, List.sum_cons]
    rw [sum_getD g l]

lemma sum_toF {M : Type*} [AddCommMonoid M] (g : ℕ → M) {l : List ℕ} (h : l.length = K) :
    ∑ i : Fin K, g (toF K l i) = (l.map g).sum := by
  subst h; exact sum_getD g l

lemma cS_cast (a t : ℕ) : (cS a t : ℚ) = (Int.sign ((a : ℤ) - t) : ℚ) + 1 := by
  unfold cS
  rcases lt_trichotomy t a with h | rfl | h
  · have : (0 : ℤ) < a - t := by omega
    simp [h, Int.sign_eq_one_of_pos this]; norm_num
  · simp
  · have : (a : ℤ) - t < 0 := by omega
    simp [show ¬ t < a by omega, show a ≠ t by omega, Int.sign_eq_neg_one_of_neg this]

lemma sum_list_add_one (l : List ℕ) (g : ℕ → ℚ) :
    (l.map fun a => g a + 1).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

lemma rowF_cast {l : List ℕ} (h : l.length = K) (t : ℕ) :
    ∑ k : Fin K, (Int.sign ((toF K l k : ℤ) - t) : ℚ) = rowF l t - K := by
  rw [sum_toF (fun a => (Int.sign ((a : ℤ) - t) : ℚ)) h, rowF, Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, cS_cast]
  rw [sum_list_add_one, h]; ring

lemma colF_cast {l : List ℕ} (h : l.length = K) (t : ℕ) :
    ∑ k : Fin K, (Int.sign ((t : ℤ) - toF K l k) : ℚ) = colF l t - K := by
  rw [sum_toF (fun b => (Int.sign ((t : ℤ) - b) : ℚ)) h, colF, Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, cS_cast]
  rw [sum_list_add_one, h]; ring

lemma sum_map_div {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ) :
    (L.map fun a => f a / c).sum = (L.map f).sum / c := by
  simp only [div_eq_mul_inv, List.sum_map_mul_right]

lemma wsum_cast (L : List (List ℕ × ℕ)) : (L.map fun p => (p.2 : ℚ)).sum = wsum L := by
  unfold wsum; rw [Nat.cast_list_sum, List.map_map]; rfl

lemma sum_map_sub' {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The mixed strategy described by `L` (each partition in the order given). -/
def mixedOf (K A : ℕ) (L : List (List ℕ × ℕ)) (hL : valid K A L = true) : Mixed K A where
  supp := L.map fun p => (toF K p.1, (p.2 : ℚ) / wsum L)
  alloc := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
    obtain ⟨h1, h2⟩ := hL.2 r hr
    unfold IsAlloc
    have := sum_toF (M := ℕ) id h1
    simpa [← h2] using this
  nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    positivity
  total := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hL
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [sum_map_div L (fun p => (p.2 : ℚ)), wsum_cast]
    have hw : (0 : ℚ) < wsum L := by exact_mod_cast hL.1
    field_simp

lemma valid_len {K A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid K A L = true) :
    ∀ p ∈ L, p.1.length = K := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  exact fun p hp => (hL.2 p hp).1

lemma valid_pos {K A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid K A L = true) :
    (0 : ℚ) < wsum L := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hL; exact_mod_cast hL.1

lemma wsum_mul (L : List (List ℕ × ℕ)) (c : ℚ) :
    (L.map fun p => (p.2 : ℚ) * c).sum = wsum L * c := by
  rw [List.sum_map_mul_right, wsum_cast]

lemma lgain_mixedOf {A : ℕ} {L : List (List ℕ × ℕ)} (hL : valid K A L = true)
    (b : Fin K → ℕ) :
    (mixedOf K A L hL).lgain b = ((∑ l, (fA L (b l) : ℚ)) - K * K * wsum L) / wsum L := by
  have hw := valid_pos hL
  simp only [Mixed.lgain, mixedOf, List.map_map, Function.comp_def]
  have e : ∀ p ∈ L, (p.2 : ℚ) / wsum L * (SL (toF K p.1) b : ℚ) =
      ((p.2 : ℚ) * ∑ l, (rowF p.1 (b l) : ℚ) - p.2 * (K * K)) / wsum L := by
    intro p hp
    have : (SL (toF K p.1) b : ℚ) = ∑ l, ((rowF p.1 (b l) : ℚ) - K) := by
      unfold SL; push_cast; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => rowF_cast (valid_len hL p hp) (b l)
    rw [this, Finset.sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [List.map_congr_left e, sum_map_div]
  congr 1
  rw [sum_map_sub', wsum_mul, mul_comm (wsum _ : ℚ)]
  congr 1
  simp only [fA, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul]
  rw [Blotto.sum_list_comm]
  congr 1; refine List.map_congr_left fun p _ => ?_; rw [Finset.mul_sum]

lemma lloss_mixedOf {B : ℕ} {M : List (List ℕ × ℕ)} (hM : valid K B M = true)
    (a : Fin K → ℕ) :
    (mixedOf K B M hM).lloss a = ((∑ k, (fB M (a k) : ℚ)) - K * K * wsum M) / wsum M := by
  have hw := valid_pos hM
  simp only [Mixed.lloss, mixedOf, List.map_map, Function.comp_def]
  have e : ∀ q ∈ M, (q.2 : ℚ) / wsum M * (SL a (toF K q.1) : ℚ) =
      ((q.2 : ℚ) * ∑ k, (colF q.1 (a k) : ℚ) - q.2 * (K * K)) / wsum M := by
    intro q hq
    have : (SL a (toF K q.1) : ℚ) = ∑ k, ((colF q.1 (a k) : ℚ) - K) := by
      unfold SL; push_cast
      exact Finset.sum_congr rfl fun k _ => colF_cast (valid_len hM q hq) (a k)
    rw [this, Finset.sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [List.map_congr_left e, sum_map_div]
  congr 1
  rw [sum_map_sub', wsum_mul, mul_comm (wsum _ : ℚ)]
  congr 1
  simp only [fB, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul]
  rw [Blotto.sum_list_comm]
  congr 1; refine List.map_congr_left fun q _ => ?_; rw [Finset.mul_sum]

/-- `∑ₗ F(bₗ)` as a list sum through the table. -/
lemma sum_tab {F : List ℕ} {f : ℕ → ℕ} {S : ℕ} (hF : tabOK F f S = true) (b : Fin K → ℕ)
    (hb : ∑ l, b l = S) :
    ∑ l, (f (b l) : ℚ) = (((List.ofFn b).map (F.getD · 0)).sum : ℕ) := by
  simp only [tabOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hF
  rw [List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Function.comp_apply]
  rw [hF (b l) (by
    have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega)]

/-- The checks are sound: they certify that `p / q` is the value. -/
theorem isValue_of_checkK (hK : 0 < K) {A B : ℕ} {L M : List (List ℕ × ℕ)} {F G : List ℕ}
    {T U : List (List ℕ)} {p q : ℤ} (hq : 0 < q)
    (hL : valid K A L = true) (hM : valid K B M = true)
    (hF : tabOK F (fA L) B = true) (hG : tabOK G (fB M) A = true)
    (hT : lowOK F T B K = true) (hU : highOK G U A K = true)
    (hA : p * (K * K * wsum L) ≤ q * (((lastD T).getD B 0 : ℤ) - K * K * wsum L))
    (hB : q * (((lastD U).getD A 0 : ℤ) - K * K * wsum M) ≤ p * (K * K * wsum M)) :
    IsValue A B K (p / q) := by
  rw [← lotto_form hK]
  have wL := valid_pos hL
  have wM := valid_pos hM
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hA' : (p : ℚ) * (K * K * wsum L) ≤ q * (((lastD T).getD B 0 : ℚ) - K * K * wsum L) := by
    exact_mod_cast hA
  have hB' : (q : ℚ) * (((lastD U).getD A 0 : ℚ) - K * K * wsum M) ≤ p * (K * K * wsum M) := by
    exact_mod_cast hB
  refine ⟨mixedOf K A L hL, mixedOf K B M hM, fun b hb => ?_, fun a ha => ?_⟩
  · rw [lgain_mixedOf, le_div_iff₀ wL]
    have hlow := goodLow_of_lowOK hT (List.ofFn b) (by simp)
      (by rw [List.sum_ofFn]; exact le_of_eq hb)
    rw [List.sum_ofFn, hb] at hlow
    have hlow' : ((lastD T).getD B 0 : ℚ) ≤ ∑ l, (fA L (b l) : ℚ) := by
      rw [sum_tab hF b hb]; exact_mod_cast hlow
    rw [show (p : ℚ) / q * K ^ 2 * wsum L = p * (K * K * wsum L) / q by ring, div_le_iff₀ hq']
    nlinarith
  · rw [lloss_mixedOf, div_le_iff₀ wM]
    have hhigh := goodHigh_of_highOK hU (List.ofFn a) (by simp)
      (by rw [List.sum_ofFn]; exact le_of_eq ha)
    rw [List.sum_ofFn, ha] at hhigh
    have hhigh' : ∑ k, (fB M (a k) : ℚ) ≤ ((lastD U).getD A 0 : ℚ) := by
      rw [sum_tab hG a ha]; exact_mod_cast hhigh
    rw [show (p : ℚ) / q * K ^ 2 * wsum M = p * (K * K * wsum M) / q by ring, le_div_iff₀ hq']
    nlinarith

end Blotto.R32K56
