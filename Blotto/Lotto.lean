import Blotto.Defs

/-!
# Item B3, part 1: the Lotto form and shortfall functions (Section 4, Lemmas 1 and 2)

A partition of `A` into `K` parts is written as a `K`-tuple.  Playing it in random order means
playing each of its `K!` orderings with equal probability (`Mixed.shuffle`).  Lemma 1: against such
a strategy the payoff is `S(a, b)/K²` with `S(a,b) = ∑ₖ ∑ₗ sgn(aₖ - bₗ)`, whatever order the
other player uses, and certificates of the game with payoff `S/K²` (`IsLottoValue`) are exactly
certificates of the Colonel Blotto game.  Lemma 2 writes `S` through the shortfall functions
`e_η` and `δ_ξ`.
-/

namespace Blotto

open Finset

variable {K : ℕ}

/-! ### Lemma 1: the Lotto form -/

/-- `S(a, b) = ∑ₖ ∑ₗ sgn(aₖ - bₗ)`. -/
def SL (a b : Fin K → ℕ) : ℤ := ∑ k, ∑ l, Int.sign ((a k : ℤ) - b l)

lemma SL_comp_left (a b : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) : SL (a ∘ σ) b = SL a b :=
  Equiv.sum_comp σ (fun k => ∑ l, Int.sign ((a k : ℤ) - b l))

lemma SL_comp_right (a b : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) : SL a (b ∘ σ) = SL a b :=
  sum_congr rfl fun k _ => Equiv.sum_comp σ (fun l => Int.sign ((a k : ℤ) - b l))

/-- `∑_σ f(σ i)` over the permutations of `Fin K`, times `K`, is `K! ∑ₖ f(k)`. -/
lemma sum_perm_apply (f : Fin K → ℚ) (i : Fin K) :
    (K : ℚ) * ∑ σ : Equiv.Perm (Fin K), f (σ i) = K.factorial * ∑ k, f k := by
  have hi : ∀ j, ∑ σ : Equiv.Perm (Fin K), f (σ j) = ∑ σ : Equiv.Perm (Fin K), f (σ i) := by
    intro j
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j i)) (fun σ => f (σ i))]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  calc (K : ℚ) * ∑ σ : Equiv.Perm (Fin K), f (σ i)
      = ∑ j : Fin K, ∑ σ : Equiv.Perm (Fin K), f (σ j) := by
        rw [sum_congr rfl fun j _ => hi j]; simp
    _ = ∑ σ : Equiv.Perm (Fin K), ∑ j, f (σ j) := sum_comm
    _ = ∑ σ : Equiv.Perm (Fin K), ∑ k, f k := sum_congr rfl fun σ _ => Equiv.sum_comp σ f
    _ = K.factorial * ∑ k, f k := by simp [Fintype.card_perm]

/-- Averaging over the orders of A's partition. -/
lemma sum_perm_left (hK : 0 < K) (x y : Fin K → ℕ) :
    ∑ σ : Equiv.Perm (Fin K), payoff (x ∘ σ) y = K.factorial / K ^ 2 * (SL x y : ℚ) := by
  have hK' : (K : ℚ) ≠ 0 := by positivity
  have key : (K : ℚ) * ∑ σ : Equiv.Perm (Fin K), (S (x ∘ σ) y : ℚ) = K.factorial * SL x y := by
    simp only [S, SL, Int.cast_sum, Function.comp_apply]
    rw [sum_comm, mul_sum, sum_comm (s := univ) (t := univ) (f := fun k i => _), mul_sum]
    exact sum_congr rfl fun i _ =>
      sum_perm_apply (fun k => ((Int.sign ((x k : ℤ) - y i) : ℤ) : ℚ)) i
  simp only [payoff, ← sum_div]
  field_simp
  linear_combination key

/-- Averaging over the orders of B's partition. -/
lemma sum_perm_right (hK : 0 < K) (x y : Fin K → ℕ) :
    ∑ σ : Equiv.Perm (Fin K), payoff x (y ∘ σ) = K.factorial / K ^ 2 * (SL x y : ℚ) := by
  have hK' : (K : ℚ) ≠ 0 := by positivity
  have key : (K : ℚ) * ∑ σ : Equiv.Perm (Fin K), (S x (y ∘ σ) : ℚ) = K.factorial * SL x y := by
    simp only [S, SL, Int.cast_sum, Function.comp_apply]
    rw [sum_comm, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ =>
      sum_perm_apply (fun k => ((Int.sign ((x i : ℤ) - y k) : ℤ) : ℚ)) i
  simp only [payoff, ← sum_div]
  field_simp
  linear_combination key

lemma sum_flatMap_map {α β : Type*} (L : List α) (F : α → List β) (g : β → ℚ) :
    ((L.flatMap F).map g).sum = (L.map fun p => ((F p).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma sum_list_comm {α ι : Type*} (s : Finset ι) (L : List α) (g : α → ι → ℚ) :
    ∑ i ∈ s, (L.map fun a => g a i).sum = (L.map fun a => ∑ i ∈ s, g a i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [sum_add_distrib, ih]

/-- A mixed strategy over partitions, each played in an order drawn uniformly at random. -/
noncomputable def Mixed.shuffle {A : ℕ} (ξ : Mixed K A) : Mixed K A where
  supp := ξ.supp.flatMap fun p =>
    (univ : Finset (Equiv.Perm (Fin K))).toList.map fun σ : Equiv.Perm (Fin K) =>
      (p.1 ∘ ⇑σ, p.2 / K.factorial)
  alloc := by
    intro q hq
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hq
    obtain ⟨p, hp, σ, -, rfl⟩ := hq
    unfold IsAlloc
    rw [← ξ.alloc p hp]
    exact Equiv.sum_comp σ p.1
  nonneg := by
    intro q hq
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hq
    obtain ⟨p, hp, σ, -, rfl⟩ := hq
    exact div_nonneg (ξ.nonneg p hp) (by positivity)
  total := by
    rw [sum_flatMap_map, ← ξ.total]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [List.map_map, Finset.sum_map_toList]
    simp [Function.comp_def, Fintype.card_perm]
    field_simp

/-- `S(ξ, b)`: the expectation of `S(a, b)` under `ξ`. -/
def Mixed.lgain {A : ℕ} (ξ : Mixed K A) (b : Fin K → ℕ) : ℚ :=
  (ξ.supp.map fun p => p.2 * (SL p.1 b : ℚ)).sum

/-- `S(a, η)`: the expectation of `S(a, b)` under `η`. -/
def Mixed.lloss {B : ℕ} (η : Mixed K B) (a : Fin K → ℕ) : ℚ :=
  (η.supp.map fun q => q.2 * (SL a q.1 : ℚ)).sum

/-- `S(ξ, ·)` does not depend on the order of the opponent's partition. -/
lemma Mixed.lgain_comp {A : ℕ} (ξ : Mixed K A) (b : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    ξ.lgain (b ∘ σ) = ξ.lgain b := by
  simp only [Mixed.lgain, SL_comp_right]

lemma Mixed.lloss_comp {B : ℕ} (η : Mixed K B) (a : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    η.lloss (a ∘ σ) = η.lloss a := by
  simp only [Mixed.lloss, SL_comp_left]

/-- Lemma 1: A's partitions played in random order obtain `S(ξ, y)/K²` against every allocation
`y` of B, whatever its order. -/
theorem Mixed.gain_shuffle (hK : 0 < K) {A : ℕ} (ξ : Mixed K A) (y : Fin K → ℕ) :
    ξ.shuffle.gain y = ξ.lgain y / K ^ 2 := by
  simp only [Mixed.gain, Mixed.shuffle, Mixed.lgain]
  rw [sum_flatMap_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply]
  rw [← mul_sum, sum_perm_left hK]
  have : (K.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Lemma 1 for B. -/
theorem Mixed.loss_shuffle (hK : 0 < K) {B : ℕ} (η : Mixed K B) (x : Fin K → ℕ) :
    η.shuffle.loss x = η.lloss x / K ^ 2 := by
  simp only [Mixed.loss, Mixed.shuffle, Mixed.lloss]
  rw [sum_flatMap_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply]
  rw [← mul_sum, sum_perm_right hK]
  have : (K.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- `v` is the value of the Lotto game with payoff `S/K²`, with a certificate. -/
def IsLottoValue (A B K : ℕ) (v : ℚ) : Prop :=
  ∃ (ξ : Mixed K A) (η : Mixed K B),
    (∀ b : Fin K → ℕ, IsAlloc B b → v * K ^ 2 ≤ ξ.lgain b) ∧
      (∀ a : Fin K → ℕ, IsAlloc A a → η.lloss a ≤ v * K ^ 2)

/-- Lemma 1: optimal strategies of the Lotto game, played in random order, are optimal in the
Colonel Blotto game. -/
theorem lotto_optimal (hK : 0 < K) {A B : ℕ} {v : ℚ} (ξ : Mixed K A) (η : Mixed K B)
    (hξ : ∀ b : Fin K → ℕ, IsAlloc B b → v * K ^ 2 ≤ ξ.lgain b)
    (hη : ∀ a : Fin K → ℕ, IsAlloc A a → η.lloss a ≤ v * K ^ 2) :
    (∀ y : Fin K → ℕ, IsAlloc B y → v ≤ ξ.shuffle.gain y) ∧
      (∀ x : Fin K → ℕ, IsAlloc A x → η.shuffle.loss x ≤ v) := by
  have hK2 : (0 : ℚ) < K ^ 2 := by positivity
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rw [Mixed.gain_shuffle hK, le_div_iff₀ hK2]; exact hξ y hy
  · rw [Mixed.loss_shuffle hK, div_le_iff₀ hK2]; exact hη x hx

lemma isAlloc_comp {A : ℕ} {x : Fin K → ℕ} (h : IsAlloc A x) (σ : Equiv.Perm (Fin K)) :
    IsAlloc A (x ∘ σ) := by
  unfold IsAlloc at *; rw [← h]; exact Equiv.sum_comp σ x

/-- Lemma 1: the Lotto game and the Colonel Blotto game have the same value. -/
theorem lotto_form (hK : 0 < K) {A B : ℕ} {v : ℚ} : IsLottoValue A B K v ↔ IsValue A B K v := by
  constructor
  · rintro ⟨ξ, η, hξ, hη⟩
    exact ⟨ξ.shuffle, η.shuffle, lotto_optimal hK ξ η hξ hη⟩
  · rintro ⟨ξ, η, hξ, hη⟩
    have hf : (0 : ℚ) < K.factorial / K ^ 2 := by positivity
    refine ⟨ξ, η, fun b hb => ?_, fun a ha => ?_⟩
    · have e : ∑ σ : Equiv.Perm (Fin K), ξ.gain (b ∘ σ) = K.factorial / K ^ 2 * ξ.lgain b := by
        simp only [Mixed.gain, Mixed.lgain]
        rw [sum_list_comm, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [← mul_sum, sum_perm_right hK]; ring
      have : ∑ _σ : Equiv.Perm (Fin K), v ≤ ∑ σ : Equiv.Perm (Fin K), ξ.gain (b ∘ σ) :=
        sum_le_sum fun σ _ => hξ _ (isAlloc_comp hb σ)
      rw [e] at this
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at this
      have hK2 : (0 : ℚ) < K ^ 2 := by positivity
      have hF : (0 : ℚ) < K.factorial := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hK2] at this
      nlinarith
    · have e : ∑ σ : Equiv.Perm (Fin K), η.loss (a ∘ σ) = K.factorial / K ^ 2 * η.lloss a := by
        simp only [Mixed.loss, Mixed.lloss]
        rw [sum_list_comm, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        rw [← mul_sum, sum_perm_left hK]; ring
      have : ∑ σ : Equiv.Perm (Fin K), η.loss (a ∘ σ) ≤ ∑ _σ : Equiv.Perm (Fin K), v :=
        sum_le_sum fun σ _ => hη _ (isAlloc_comp ha σ)
      rw [e] at this
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at this
      have hK2 : (0 : ℚ) < K ^ 2 := by positivity
      have hF : (0 : ℚ) < K.factorial := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hK2] at this
      nlinarith

/-! ### Lemma 2: shortfalls -/

lemma sign_eq (a : ℤ) : a.sign = if 0 < a then 1 else if a = 0 then 0 else -1 := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; split_ifs <;> omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; simp [h]

lemma sign_mono {a b : ℤ} (h : a ≤ b) : (a.sign : ℚ) ≤ b.sign := by
  have : a.sign ≤ b.sign := by rw [sign_eq, sign_eq]; split_ifs <;> omega
  exact_mod_cast this

lemma sign_le_one (a : ℤ) : (a.sign : ℚ) ≤ 1 := by
  have : a.sign ≤ 1 := by rw [sign_eq]; split_ifs <;> omega
  exact_mod_cast this

/-- The shortfall of B's strategy: `e_η(t) = K - E_η ∑ₗ sgn(t - bₗ)`. -/
def Mixed.e {B : ℕ} (η : Mixed K B) (t : ℕ) : ℚ :=
  K - (η.supp.map fun q => q.2 * ∑ l, (Int.sign ((t : ℤ) - q.1 l) : ℚ)).sum

/-- The shortfall of A's strategy: `δ_ξ(t) = K - E_ξ ∑ₖ sgn(aₖ - t)`. -/
def Mixed.δ {A : ℕ} (ξ : Mixed K A) (t : ℕ) : ℚ :=
  K - (ξ.supp.map fun p => p.2 * ∑ k, (Int.sign ((p.1 k : ℤ) - t) : ℚ)).sum

lemma Mixed.e_nonneg {B : ℕ} (η : Mixed K B) (t : ℕ) : 0 ≤ η.e t := by
  have := wavg_le η.supp η.nonneg η.total K (fun b => ∑ l, (Int.sign ((t : ℤ) - b l) : ℚ))
    fun q _ => by
      calc ∑ l, (Int.sign ((t : ℤ) - q.1 l) : ℚ) ≤ ∑ _l : Fin K, (1 : ℚ) :=
            sum_le_sum fun l _ => sign_le_one _
        _ = K := by simp
  unfold Mixed.e; linarith

lemma Mixed.δ_nonneg {A : ℕ} (ξ : Mixed K A) (t : ℕ) : 0 ≤ ξ.δ t := by
  have := wavg_le ξ.supp ξ.nonneg ξ.total K (fun a => ∑ k, (Int.sign ((a k : ℤ) - t) : ℚ))
    fun p _ => by
      calc ∑ k, (Int.sign ((p.1 k : ℤ) - t) : ℚ) ≤ ∑ _k : Fin K, (1 : ℚ) :=
            sum_le_sum fun k _ => sign_le_one _
        _ = K := by simp
  unfold Mixed.δ; linarith

/-- `e_η` is nonincreasing. -/
lemma Mixed.e_anti {B : ℕ} (η : Mixed K B) {t t' : ℕ} (h : t ≤ t') : η.e t' ≤ η.e t := by
  unfold Mixed.e
  have : (η.supp.map fun q => q.2 * ∑ l, (Int.sign ((t : ℤ) - q.1 l) : ℚ)).sum ≤
      (η.supp.map fun q => q.2 * ∑ l, (Int.sign ((t' : ℤ) - q.1 l) : ℚ)).sum :=
    List.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (sum_le_sum fun l _ => sign_mono (by omega)) (η.nonneg q hq)
  linarith

/-- `δ_ξ` is nondecreasing. -/
lemma Mixed.δ_mono {A : ℕ} (ξ : Mixed K A) {t t' : ℕ} (h : t ≤ t') : ξ.δ t ≤ ξ.δ t' := by
  unfold Mixed.δ
  have : (ξ.supp.map fun p => p.2 * ∑ k, (Int.sign ((p.1 k : ℤ) - t') : ℚ)).sum ≤
      (ξ.supp.map fun p => p.2 * ∑ k, (Int.sign ((p.1 k : ℤ) - t) : ℚ)).sum :=
    List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => sign_mono (by omega)) (ξ.nonneg p hp)
  linarith

lemma sum_wavg_const {α : Type*} (L : List (α × ℚ)) (h1 : (L.map Prod.snd).sum = 1) (c : ℚ) :
    (L.map fun p => p.2 * c).sum = c := by
  rw [List.sum_map_mul_right, h1, one_mul]

/-- Lemma 2: `S(a, η) = K² - ∑ₖ e_η(aₖ)`. -/
theorem Mixed.lloss_eq {B : ℕ} (η : Mixed K B) (a : Fin K → ℕ) :
    η.lloss a = K ^ 2 - ∑ k, η.e (a k) := by
  simp only [Mixed.e, Mixed.lloss, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_list_comm]
  have : (η.supp.map fun q => q.2 * (SL a q.1 : ℚ)) =
      η.supp.map fun q => ∑ k, q.2 * ∑ l, (Int.sign ((a k : ℤ) - q.1 l) : ℚ) := by
    refine List.map_congr_left fun q _ => ?_
    rw [← mul_sum]; simp [SL]
  rw [this]; ring

/-- Lemma 2: `S(ξ, b) = K² - ∑ₗ δ_ξ(bₗ)`. -/
theorem Mixed.lgain_eq {A : ℕ} (ξ : Mixed K A) (b : Fin K → ℕ) :
    ξ.lgain b = K ^ 2 - ∑ l, ξ.δ (b l) := by
  simp only [Mixed.δ, Mixed.lgain, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_list_comm]
  have : (ξ.supp.map fun p => p.2 * (SL p.1 b : ℚ)) =
      ξ.supp.map fun p => ∑ l, p.2 * ∑ k, (Int.sign ((p.1 k : ℤ) - b l) : ℚ) := by
    refine List.map_congr_left fun p _ => ?_
    rw [← mul_sum]; simp only [SL, Int.cast_sum]; rw [sum_comm]
  rw [this]; ring

/-- Lemma 2: `v(A,B,K) = 1 - D/K²` as soon as some `ξ` has `∑ₗ δ_ξ(bₗ) ≤ D` for every partition
`b` of `B` and some `η` has `∑ₖ e_η(aₖ) ≥ D` for every partition `a` of `A`. -/
theorem value_of_shortfalls (hK : 0 < K) {A B : ℕ} {D : ℚ} (ξ : Mixed K A) (η : Mixed K B)
    (hξ : ∀ b : Fin K → ℕ, IsAlloc B b → ∑ l, ξ.δ (b l) ≤ D)
    (hη : ∀ a : Fin K → ℕ, IsAlloc A a → D ≤ ∑ k, η.e (a k)) :
    IsValue A B K (1 - D / K ^ 2) := by
  have hK2 : (K : ℚ) ^ 2 ≠ 0 := by positivity
  have e : (1 - D / K ^ 2) * K ^ 2 = K ^ 2 - D := by field_simp
  refine ⟨ξ.shuffle, η.shuffle, lotto_optimal hK ξ η (fun b hb => ?_) (fun a ha => ?_)⟩
  · rw [e, Mixed.lgain_eq]; linarith [hξ b hb]
  · rw [e, Mixed.lloss_eq]; linarith [hη a ha]

end Blotto
