import Blotto.Lotto
import Blotto.Range

/-!
# Item B3, part 2: merging, deficits, `Φ` and certificates for A (Section 4, Lemmas 3 to 6)
-/

namespace Blotto

open Finset

variable {K : ℕ}

/-! ### Superadditive and subadditive sums -/

/-- A function with `f 0 = 0` that is superadditive on positive arguments with sum at most `B`
satisfies `∑ f(bₗ) ≤ f(∑ bₗ)` whenever `∑ bₗ ≤ B`. -/
lemma sum_le_of_superadd {ι : Type*} (f : ℕ → ℚ) {B : ℕ} (h0 : f 0 = 0)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → f t₁ + f t₂ ≤ f (t₁ + t₂))
    (b : ι → ℕ) (s : Finset ι) (hs : ∑ l ∈ s, b l ≤ B) : ∑ l ∈ s, f (b l) ≤ f (∑ l ∈ s, b l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha] at *
    have ih := ih (by omega)
    rcases Nat.eq_zero_or_pos (b a) with h | h
    · rw [h, h0, zero_add, zero_add]; exact ih
    rcases Nat.eq_zero_or_pos (∑ l ∈ s, b l) with h' | h'
    · rw [h', h0] at ih; rw [h', add_zero]; linarith
    · linarith [hsup (b a) (∑ l ∈ s, b l) h h' hs]

/-- The subadditive counterpart, used in Lemma 3(b): for `g ≥ 0`, nondecreasing on `[1, B+1]` and
subadditive on positive arguments with sum at most `C ≤ B + 1`, every `1 ≤ T ≤ C` with
`T ≤ ∑ cₖ` and all `cₖ ≤ B + 1` has `g(T) ≤ ∑ g(cₖ)`. -/
lemma le_sum_of_subadd {ι : Type*} (g : ℕ → ℚ) {B C : ℕ} (hnn : ∀ c, 0 ≤ g c)
    (hmono : ∀ c c', 1 ≤ c → c ≤ c' → c' ≤ B + 1 → g c ≤ g c')
    (hsub : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ ≤ C → g (c₁ + c₂) ≤ g c₁ + g c₂)
    (c : ι → ℕ) (hc : ∀ k, c k ≤ B + 1) (s : Finset ι) :
    ∀ T, 1 ≤ T → T ≤ C → T ≤ ∑ k ∈ s, c k → g T ≤ ∑ k ∈ s, g (c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T h1 _ h3; simp at h3; omega
  | insert a s ha ih =>
    intro T h1 h2 h3
    rw [sum_insert ha] at h3 ⊢
    have hs : 0 ≤ ∑ k ∈ s, g (c k) := sum_nonneg fun k _ => hnn _
    by_cases hT : T ≤ ∑ k ∈ s, c k
    · linarith [ih T h1 h2 hT, hnn (c a)]
    set r := ∑ k ∈ s, c k with hr
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · linarith [hmono T (c a) h1 (by omega) (hc a)]
    · have e : T = (T - r) + r := by omega
      have := hsub (T - r) r (by omega) h0 (by omega)
      rw [← e] at this
      linarith [hmono (T - r) (c a) (by omega) (by omega) (hc a), ih r h0 (by omega) le_rfl]

/-! ### Lemma 3: merging -/

lemma le_of_isAlloc {B : ℕ} {b : Fin K → ℕ} (hb : IsAlloc B b) (l : Fin K) : b l ≤ B := by
  rw [← hb]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)

/-- Lemma 3(a): if `δ_ξ(0) = 0` and `δ_ξ` is superadditive on positive arguments with sum at most
`B`, then `∑ₗ δ_ξ(bₗ) ≤ δ_ξ(B)` for every partition `b` of `B`.  (The assumption on `ℓ` in
Lemma 3 is not needed for this part.) -/
theorem merge_a {A B : ℕ} (ξ : Mixed K A) (h0 : ξ.δ 0 = 0)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → ξ.δ t₁ + ξ.δ t₂ ≤ ξ.δ (t₁ + t₂))
    (b : Fin K → ℕ) (hb : IsAlloc B b) : ∑ l, ξ.δ (b l) ≤ ξ.δ B := by
  have := sum_le_of_superadd ξ.δ h0 hsup b univ (le_of_eq hb)
  rwa [show ∑ l, b l = B from hb] at this

/-- `∑ₖ max(0, B + 1 - aₖ) ≥ C = K(B+1) - A` for every partition `a` of `A`. -/
lemma sum_deficit_ge {A B : ℕ} (a : Fin K → ℕ) (ha : IsAlloc A a) :
    CC A B K ≤ ∑ k, ((B + 1 - a k : ℕ) : ℤ) := by
  have e : CC A B K = ∑ k, ((B : ℤ) + 1 - a k) := by
    simp only [CC, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ha]; push_cast; ring
  rw [e]
  exact sum_le_sum fun k _ => by omega

/-- Lemma 3(b): with `y(c) = e_η(B + 1 - c)` subadditive on positive arguments with sum at most
`C = B + 1 - ℓ`, `∑ₖ e_η(aₖ) ≥ e_η(ℓ)` for every partition `a` of `A`. -/
theorem merge_b {A B ℓ : ℕ} (hℓ : (ℓ : ℤ) = ell A B K) (h1 : 1 ≤ ℓ) (h2 : ℓ + 1 ≤ B)
    (η : Mixed K B)
    (hsub : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ ≤ B + 1 - ℓ →
      η.e (B + 1 - (c₁ + c₂)) ≤ η.e (B + 1 - c₁) + η.e (B + 1 - c₂))
    (a : Fin K → ℕ) (ha : IsAlloc A a) : η.e ℓ ≤ ∑ k, η.e (a k) := by
  -- `g` is `y` with `g(0) = 0`.
  set g : ℕ → ℚ := fun c => if c = 0 then 0 else η.e (B + 1 - c) with hg
  have hnn : ∀ c, 0 ≤ g c := fun c => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · exact η.e_nonneg _
  have hmono : ∀ c c', 1 ≤ c → c ≤ c' → c' ≤ B + 1 → g c ≤ g c' := fun c c' h h' _ => by
    simp only [hg, show c ≠ 0 by omega, show c' ≠ 0 by omega, ↓reduceIte]
    exact η.e_anti (by omega)
  have hsub' : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ ≤ B + 1 - ℓ → g (c₁ + c₂) ≤ g c₁ + g c₂ :=
    fun c₁ c₂ h h' h'' => by
      simp only [hg, show c₁ ≠ 0 by omega, show c₂ ≠ 0 by omega, show c₁ + c₂ ≠ 0 by omega,
        ↓reduceIte]
      exact hsub c₁ c₂ h h' h''
  have hC : CC A B K = ((B + 1 - ℓ : ℕ) : ℤ) := by
    have : ell A B K = B + 1 - CC A B K := by unfold ell CC; ring
    push_cast [show ℓ ≤ B + 1 by omega]; omega
  have hsum : B + 1 - ℓ ≤ ∑ k, (B + 1 - a k) := by
    have := sum_deficit_ge (B := B) a ha
    rw [hC] at this; exact_mod_cast this
  have key := le_sum_of_subadd g (C := B + 1 - ℓ) hnn hmono hsub'
    (fun k => B + 1 - a k) (fun k => by omega) univ (B + 1 - ℓ) (by omega) le_rfl hsum
  have hgT : g (B + 1 - ℓ) = η.e ℓ := by
    simp only [hg, show B + 1 - ℓ ≠ 0 by omega, ↓reduceIte, show B + 1 - (B + 1 - ℓ) = ℓ by omega]
  have hle : ∀ k, g (B + 1 - a k) ≤ η.e (a k) := fun k => by
    simp only [hg]; split_ifs with h
    · exact η.e_nonneg _
    · rw [show B + 1 - (B + 1 - a k) = a k by omega]
  rw [hgT] at key
  exact key.trans (sum_le_sum fun k _ => hle k)

/-- Lemma 3: if `ξ` and `η` satisfy the conditions of (a) and (b) and `δ_ξ(B) = e_η(ℓ) = D`, then
`v(A,B,K) = 1 - D/K²`. -/
theorem merge_value (hK : 0 < K) {A B ℓ : ℕ} (hℓ : (ℓ : ℤ) = ell A B K) (h1 : 1 ≤ ℓ)
    (h2 : ℓ + 1 ≤ B) (ξ : Mixed K A) (η : Mixed K B) (h0 : ξ.δ 0 = 0)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → ξ.δ t₁ + ξ.δ t₂ ≤ ξ.δ (t₁ + t₂))
    (hsub : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ ≤ B + 1 - ℓ →
      η.e (B + 1 - (c₁ + c₂)) ≤ η.e (B + 1 - c₁) + η.e (B + 1 - c₂))
    {D : ℚ} (hD1 : ξ.δ B = D) (hD2 : η.e ℓ = D) : IsValue A B K (1 - D / K ^ 2) :=
  value_of_shortfalls hK ξ η (fun b hb => hD1 ▸ merge_a ξ h0 hsup b hb)
    (fun a ha => hD2 ▸ merge_b hℓ h1 h2 η hsub a ha)

/-! ### Lemma 4: deficits -/

/-- `h(s) = [s ≥ B+1] + [s ≥ B+2]`. -/
def hB (B s : ℕ) : ℚ := (if B + 1 ≤ s then 1 else 0) + (if B + 2 ≤ s then 1 else 0)

lemma hB_eq_zero {B s : ℕ} (h : s ≤ B) : hB B s = 0 := by
  simp [hB, show ¬ B + 1 ≤ s by omega, show ¬ B + 2 ≤ s by omega]

/-- `1 - sgn(a - t) = h(max(0, B+1-a) + t)` when `t ≤ B` or `a ≤ B + 1`. -/
lemma one_sub_sign {B a t : ℕ} (h : t ≤ B ∨ a ≤ B + 1) :
    1 - (Int.sign ((a : ℤ) - t) : ℚ) = hB B (B + 1 - a + t) := by
  rw [sign_eq]; unfold hB
  split_ifs <;> norm_num <;> omega

/-- `Φ_μ(x) = ∑_{v=1}^B μ(v) h(x + v)`. -/
def Phi (B : ℕ) (μ : ℕ → ℚ) (x : ℕ) : ℚ := ∑ v ∈ Icc 1 B, μ v * hB B (x + v)

/-- `M_ξ(v)`: the expected number of parts of `ξ` with deficit `v`, that is, equal to
`B + 1 - v`. -/
def Mixed.M {A : ℕ} (B : ℕ) (ξ : Mixed K A) (v : ℕ) : ℚ :=
  (ξ.supp.map fun p => p.2 * ((univ.filter fun k => p.1 k + v = B + 1).card : ℚ)).sum

/-- `ρ_η(v)`: the expected number of parts of `η` equal to `v`. -/
def Mixed.ρ {B : ℕ} (η : Mixed K B) (v : ℕ) : ℚ :=
  (η.supp.map fun q => q.2 * ((univ.filter fun l => q.1 l = v).card : ℚ)).sum

/-- `y_η(c) = E_η ∑ₗ h(c + bₗ)`. -/
def Mixed.y {B : ℕ} (η : Mixed K B) (c : ℕ) : ℚ :=
  (η.supp.map fun q => q.2 * ∑ l, hB B (c + q.1 l)).sum

/-- For a pure partition with parts in `[1, B+1]` and `t ≤ B`:
`∑ₖ h(cₖ + t) = ∑_{v=1}^B #{k : cₖ = v} h(v + t)`. -/
lemma sum_hB_deficit {B : ℕ} (a : Fin K → ℕ) (ha : ∀ k, 1 ≤ a k ∧ a k ≤ B + 1) {t : ℕ}
    (ht : t ≤ B) :
    ∑ k, hB B (B + 1 - a k + t) =
      ∑ v ∈ Icc 1 B, ((univ.filter fun k => a k + v = B + 1).card : ℚ) * hB B (v + t) := by
  have : ∀ k, hB B (B + 1 - a k + t) =
      ∑ v ∈ Icc 1 B, if a k + v = B + 1 then hB B (v + t) else 0 := by
    intro k
    have hak := ha k
    by_cases hk : a k = B + 1
    · rw [hk, Nat.sub_self, zero_add, hB_eq_zero ht]
      exact (sum_eq_zero fun v hv => by simp at hv; simp; omega).symm
    · have e : ∀ v, (a k + v = B + 1) = (B + 1 - a k = v) := fun v => propext (by omega)
      simp only [e, sum_ite_eq, mem_Icc,
        show 1 ≤ B + 1 - a k ∧ B + 1 - a k ≤ B from by omega, and_self, ↓reduceIte]
  rw [sum_congr rfl fun k _ => this k, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma sum_map_sub' {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `∑ₖ F(dₖ) = ∑_{v=1}^B #{k : dₖ = v} F(v)` when all `dₖ ≤ B` and `F(0) = 0`. -/
lemma sum_eq_count {ι : Type*} [Fintype ι] {B : ℕ} (d : ι → ℕ) (hd : ∀ k, d k ≤ B)
    (F : ℕ → ℚ) (h0 : F 0 = 0) :
    ∑ k, F (d k) = ∑ v ∈ Icc 1 B, ((univ.filter fun k => d k = v).card : ℚ) * F v := by
  classical
  have : ∀ k, F (d k) = ∑ v ∈ Icc 1 B, if d k = v then F v else 0 := by
    intro k
    rw [sum_ite_eq]
    by_cases hk : d k = 0
    · simp [hk, h0]
    · simp [show 1 ≤ d k by omega, hd k]
  rw [sum_congr rfl fun k _ => this k, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- A weighted average of `∑ₖ (1 - sgn ⋯)` is `K` minus the weighted average of `∑ₖ sgn ⋯`. -/
lemma wavg_one_sub {α : Type*} (L : List (α × ℚ)) (h1 : (L.map Prod.snd).sum = 1)
    (s : α → Fin K → ℚ) :
    (K : ℚ) - (L.map fun p => p.2 * ∑ k, s p.1 k).sum =
      (L.map fun p => p.2 * ∑ k, (1 - s p.1 k)).sum := by
  have e : (L.map fun p => p.2 * ∑ k, (1 - s p.1 k)) =
      L.map fun p => p.2 * (K : ℚ) - p.2 * ∑ k, s p.1 k := by
    refine List.map_congr_left fun p _ => ?_
    simp [sum_sub_distrib, mul_sub]
  rw [e, sum_map_sub', sum_wavg_const _ h1]

/-- Lemma 4: for `ξ` with all parts in `[1, B+1]`, `δ_ξ = Φ_{M_ξ}` on `[0, B]`. -/
theorem Mixed.δ_eq_Phi {A B : ℕ} (ξ : Mixed K A)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1) {t : ℕ} (ht : t ≤ B) :
    ξ.δ t = Phi B (ξ.M B) t := by
  unfold Mixed.δ
  rw [wavg_one_sub _ ξ.total (fun a k => (Int.sign ((a k : ℤ) - t) : ℚ))]
  have e : ∀ p ∈ ξ.supp, p.2 * ∑ k, (1 - (Int.sign ((p.1 k : ℤ) - t) : ℚ)) =
      ∑ v ∈ Icc 1 B, p.2 * ((univ.filter fun k => p.1 k + v = B + 1).card : ℚ) * hB B (t + v) := by
    intro p hp
    simp only [mul_assoc, ← mul_sum]
    congr 1
    rw [sum_congr rfl fun k _ => one_sub_sign (Or.inr (hparts p hp k).2),
      sum_hB_deficit p.1 (hparts p hp) ht]
    exact sum_congr rfl fun v _ => by rw [add_comm v t]
  rw [List.map_congr_left e, ← sum_list_comm]
  unfold Phi Mixed.M
  refine sum_congr rfl fun v _ => ?_
  rw [← List.sum_map_mul_right, add_comm t v]

/-- Lemma 4: `e_η(a) = y_η(max(0, B + 1 - a))` for every `a`. -/
theorem Mixed.e_eq_y {B : ℕ} (η : Mixed K B) (a : ℕ) : η.e a = η.y (B + 1 - a) := by
  unfold Mixed.e Mixed.y
  rw [wavg_one_sub _ η.total (fun b l => (Int.sign ((a : ℤ) - b l) : ℚ))]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  congr 1
  exact sum_congr rfl fun l _ => one_sub_sign (Or.inl (le_of_isAlloc (η.alloc q hq) l))

/-- `y_η = Φ_{ρ_η}` on `[0, B]`. -/
theorem Mixed.y_eq_Phi {B : ℕ} (η : Mixed K B) {c : ℕ} (hc : c ≤ B) : η.y c = Phi B η.ρ c := by
  unfold Mixed.y Phi Mixed.ρ
  have e : ∀ q ∈ η.supp, q.2 * ∑ l, hB B (c + q.1 l) =
      ∑ v ∈ Icc 1 B, q.2 * ((univ.filter fun l => q.1 l = v).card : ℚ) * hB B (c + v) := by
    intro q hq
    simp only [mul_assoc, ← mul_sum]
    congr 1
    exact sum_eq_count q.1 (le_of_isAlloc (η.alloc q hq)) (fun v => hB B (c + v))
      (by simp [hB_eq_zero hc])
  rw [List.map_congr_left e, ← sum_list_comm]
  exact sum_congr rfl fun v _ => by rw [← List.sum_map_mul_right]

/-- Lemma 4: `S(ξ, b) = K² - ∑ₗ δ_ξ(bₗ)` with `δ_ξ = Φ_{M_ξ}`, for `ξ` with parts in
`[1, B+1]` and every partition `b` of `B`. -/
theorem Mixed.lgain_deficit {A B : ℕ} (ξ : Mixed K A)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1) (b : Fin K → ℕ) (hb : IsAlloc B b) :
    ξ.lgain b = K ^ 2 - ∑ l, Phi B (ξ.M B) (b l) := by
  rw [Mixed.lgain_eq]
  congr 1
  exact sum_congr rfl fun l _ => ξ.δ_eq_Phi hparts (le_of_isAlloc hb l)

/-- Lemma 4: `S(a, η) = K² - ∑ₖ y_η(cₖ)` with `cₖ = max(0, B + 1 - aₖ)`, for every partition
`a` of `A`; and `∑ₖ cₖ ≥ C` is `sum_deficit_ge`. -/
theorem Mixed.lloss_deficit {B : ℕ} (η : Mixed K B) (a : Fin K → ℕ) :
    η.lloss a = K ^ 2 - ∑ k, η.y (B + 1 - a k) := by
  rw [Mixed.lloss_eq]
  congr 1
  exact sum_congr rfl fun k _ => η.e_eq_y (a k)

/-- Lemma 4: `v(A,B,K) = 1 - D/K²` as soon as some `ξ` with parts in `[1, B+1]` has
`∑ₗ δ_ξ(bₗ) ≤ D` for every partition `b` of `B` and some `η` has `∑ₖ y_η(cₖ) ≥ D` whenever
`c₁, …, c_K` are integers in `[0, B+1]` with `∑ₖ cₖ ≥ C`. -/
theorem value_of_deficits (hK : 0 < K) {A B : ℕ} {D : ℚ} (ξ : Mixed K A) (η : Mixed K B)
    (hparts : ∀ p ∈ ξ.supp, ∀ k, 1 ≤ p.1 k ∧ p.1 k ≤ B + 1)
    (hξ : ∀ b : Fin K → ℕ, IsAlloc B b → ∑ l, Phi B (ξ.M B) (b l) ≤ D)
    (hη : ∀ c : Fin K → ℕ, (∀ k, c k ≤ B + 1) → CC A B K ≤ ∑ k, (c k : ℤ) →
      D ≤ ∑ k, η.y (c k)) :
    IsValue A B K (1 - D / K ^ 2) := by
  refine value_of_shortfalls hK ξ η (fun b hb => ?_) (fun a ha => ?_)
  · rw [sum_congr rfl fun l _ => ξ.δ_eq_Phi hparts (le_of_isAlloc hb l)]; exact hξ b hb
  · rw [sum_congr rfl fun k _ => η.e_eq_y (a k)]
    exact hη (fun k => B + 1 - a k) (fun k => by omega) (sum_deficit_ge a ha)

/-! ### Lemma 5: increments of `Φ` -/

/-- Lemma 5: `Φ_μ(0) = 0`. -/
theorem Phi_zero (B : ℕ) (μ : ℕ → ℚ) : Phi B μ 0 = 0 :=
  sum_eq_zero fun v hv => by simp at hv; rw [hB_eq_zero (by omega), mul_zero]

/-- Lemma 5: `Φ_μ(x) - Φ_μ(x-1) = μ(B+1-x) + μ(B+2-x)` for `1 ≤ x ≤ B+1`, with `μ = 0` outside
`{1, …, B}`. -/
theorem Phi_step {B : ℕ} (μ : ℕ → ℚ) (hμ : ∀ v, v ∉ Icc 1 B → μ v = 0) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x ≤ B + 1) : Phi B μ x - Phi B μ (x - 1) = μ (B + 1 - x) + μ (B + 2 - x) := by
  unfold Phi
  rw [← sum_sub_distrib]
  have e : ∀ v ∈ Icc 1 B, μ v * hB B (x + v) - μ v * hB B (x - 1 + v) =
      (if B + 1 - x = v then μ v else 0) + (if B + 2 - x = v then μ v else 0) := by
    intro v hv
    simp only [mem_Icc] at hv
    unfold hB
    split_ifs <;> first | (exfalso; omega) | ring
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  congr 1
  · split_ifs with h
    · rfl
    · exact (hμ _ h).symm
  · split_ifs with h
    · rfl
    · exact (hμ _ h).symm

/-- Lemma 5: if `μ(v) = λ` for `1 ≤ v ≤ B` with `v ≡ B (mod 2)` and `μ(v) = 0` otherwise, then
`Φ_μ(x) = λx` for `0 ≤ x ≤ B`. -/
theorem Phi_parity (B : ℕ) (lam : ℚ) {x : ℕ} (hx : x ≤ B) :
    Phi B (fun v => if 1 ≤ v ∧ v ≤ B ∧ v % 2 = B % 2 then lam else 0) x = lam * x := by
  set μ : ℕ → ℚ := fun v => if 1 ≤ v ∧ v ≤ B ∧ v % 2 = B % 2 then lam else 0 with hμdef
  have hμ : ∀ v, v ∉ Icc 1 B → μ v = 0 := fun v hv => by
    simp only [mem_Icc] at hv
    simp only [hμdef, show ¬(1 ≤ v ∧ v ≤ B ∧ v % 2 = B % 2) by omega, ↓reduceIte]
  induction x with
  | zero => simp [Phi_zero]
  | succ x ih =>
    have := Phi_step μ hμ (x := x + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [show Phi B μ (x + 1) = Phi B μ x + (μ (B + 1 - (x + 1)) + μ (B + 2 - (x + 1))) by
      linarith, ih (by omega)]
    simp only [hμdef]
    push_cast
    split_ifs <;> first | (exfalso; omega) | ring

/-! ### Lemma 6: certificates for A -/

/-- Lemma 6(a): if `f(t) ≤ λt` for `0 ≤ t ≤ B`, then `∑ₗ f(bₗ) ≤ λB` for every partition `b` of
`B`. -/
theorem cert_a {B : ℕ} (f : ℕ → ℚ) (lam : ℚ) (h : ∀ t ≤ B, f t ≤ lam * t) (b : Fin K → ℕ)
    (hb : IsAlloc B b) : ∑ l, f (b l) ≤ lam * B := by
  calc ∑ l, f (b l) ≤ ∑ l, lam * (b l : ℚ) := sum_le_sum fun l _ => h _ (le_of_isAlloc hb l)
    _ = lam * B := by rw [← mul_sum]; congr 1; exact_mod_cast hb

/-- Lemma 6(b), for a function with `f(0) = 0`: superadditivity gives `∑ₗ f(bₗ) ≤ f(B)`. -/
theorem cert_b {B : ℕ} (f : ℕ → ℚ) (h0 : f 0 = 0)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → f t₁ + f t₂ ≤ f (t₁ + t₂))
    (b : Fin K → ℕ) (hb : IsAlloc B b) : ∑ l, f (b l) ≤ f B := by
  have := sum_le_of_superadd f h0 hsup b univ (le_of_eq hb)
  rwa [show ∑ l, b l = B from hb] at this

/-- Lemma 6(b) for `δ = Φ_μ`, as in Section 4, where `Φ_μ(0) = 0` holds by Lemma 5. -/
theorem cert_b_Phi {B : ℕ} (μ : ℕ → ℚ)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B →
      Phi B μ t₁ + Phi B μ t₂ ≤ Phi B μ (t₁ + t₂))
    (b : Fin K → ℕ) (hb : IsAlloc B b) : ∑ l, Phi B μ (b l) ≤ Phi B μ B :=
  cert_b _ (Phi_zero B μ) hsup b hb

/-- After Lemma 6: adding `λ₂t` keeps condition (a), with `λ₁ + λ₂`. -/
lemma cert_a_add {B : ℕ} (f : ℕ → ℚ) (l₁ l₂ : ℚ) (h : ∀ t ≤ B, f t ≤ l₁ * t) :
    ∀ t ≤ B, f t + l₂ * t ≤ (l₁ + l₂) * t := fun t ht => by linarith [h t ht]

/-- After Lemma 6: adding `λ₂t` keeps condition (b). -/
lemma cert_b_add {B : ℕ} (f : ℕ → ℚ) (l₂ : ℚ)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → f t₁ + f t₂ ≤ f (t₁ + t₂)) :
    ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B →
      (f t₁ + l₂ * t₁) + (f t₂ + l₂ * t₂) ≤ f (t₁ + t₂) + l₂ * ((t₁ + t₂ : ℕ) : ℚ) :=
  fun t₁ t₂ h1 h2 h3 => by push_cast; linarith [hsup t₁ t₂ h1 h2 h3]

end Blotto
