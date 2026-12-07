import Blotto.Assembly

/-!
# Item B5c, part 1: the function `Γ` of Section 14.4 (Lemmas 25 and 26)

For pair weights `β` on the even deficits, the increments of the shortfall of the strategies of
Section 14 are `A₀ (1 + G(x))` with `G(x) = β(⌈x/2⌉) + β(N - ⌊x/2⌋)`, and `Γ(s) = ∑_{x ≤ s} G(x)`.
We show that `Γ` is superadditive on `[1, 2N - 1]` when `β` is the indicator of an interval that
is good for `N` (Lemma 25) and when `β` is the ramp `ρ` (Lemma 26), and that superadditivity is
kept by nonnegative combinations.  The counting is done by `omega` on closed forms of `Γ`.
-/

namespace Blotto

open Finset

/-- `[a ≤ k ≤ b]` as a natural number, written with `min` and `max`. -/
def ind (a b k : ℕ) : ℕ := min (k + 1) (b + 1) - max k a

lemma ind_eq (a b k : ℕ) : (ind a b k : ℚ) = if a ≤ k ∧ k ≤ b then 1 else 0 := by
  by_cases h : a ≤ k ∧ k ≤ b
  · rw [ite_T h, show ind a b k = 1 by unfold ind; omega]; simp
  · rw [ite_F h, show ind a b k = 0 by unfold ind; omega]; simp

/-- `Γ(s) = ∑_{x=1}^s (β(⌈x/2⌉) + β(N - ⌊x/2⌋))`. -/
def Gam (N : ℕ) (β : ℕ → ℚ) (s : ℕ) : ℚ := ∑ x ∈ Icc 1 s, (β ((x + 1) / 2) + β (N - x / 2))

/-- Superadditivity on `[1, B]`. -/
def SupA (B : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ y s, 1 ≤ y → 1 ≤ s → y + s ≤ B → f y + f s ≤ f (y + s)

lemma Gam_zero (N : ℕ) (β : ℕ → ℚ) : Gam N β 0 = 0 := by simp [Gam]

lemma Gam_succ (N : ℕ) (β : ℕ → ℚ) (s : ℕ) :
    Gam N β (s + 1) = Gam N β s + (β ((s + 2) / 2) + β (N - (s + 1) / 2)) := by
  unfold Gam; rw [sum_Icc_succ_top (by omega)]

lemma Gam_smul (N : ℕ) (c : ℚ) (β : ℕ → ℚ) (s : ℕ) :
    Gam N (fun j => c * β j) s = c * Gam N β s := by
  unfold Gam; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Gam_add (N : ℕ) (β₁ β₂ : ℕ → ℚ) (s : ℕ) :
    Gam N (fun j => β₁ j + β₂ j) s = Gam N β₁ s + Gam N β₂ s := by
  unfold Gam; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma Gam_congr {N : ℕ} {β₁ β₂ : ℕ → ℚ} (h : ∀ j, β₁ j = β₂ j) (s : ℕ) :
    Gam N β₁ s = Gam N β₂ s := by
  unfold Gam; simp only [h]

lemma Gam_list (N : ℕ) (L : List (ℚ × ℕ × ℕ)) (s : ℕ) :
    Gam N (fun j => (L.map fun e => e.1 * (ind e.2.1 e.2.2 j : ℚ)).sum) s =
      (L.map fun e => e.1 * Gam N (fun j => (ind e.2.1 e.2.2 j : ℚ)) s).sum := by
  induction L with
  | nil => simp [Gam]
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Gam_add, Gam_smul, ih]

lemma SupA.add {B : ℕ} {f g : ℕ → ℚ} (hf : SupA B f) (hg : SupA B g) :
    SupA B fun t => f t + g t := fun y s h1 h2 h3 => by
  have := hf y s h1 h2 h3; have := hg y s h1 h2 h3; linarith

lemma SupA.smul {B : ℕ} {f : ℕ → ℚ} (hf : SupA B f) {c : ℚ} (hc : 0 ≤ c) :
    SupA B fun t => c * f t := fun y s h1 h2 h3 => by
  have := mul_le_mul_of_nonneg_left (hf y s h1 h2 h3) hc; linarith

lemma SupA.congr {B : ℕ} {f g : ℕ → ℚ} (hf : SupA B f) (h : ∀ t, f t = g t) : SupA B g :=
  fun y s h1 h2 h3 => by rw [← h, ← h, ← h]; exact hf y s h1 h2 h3

lemma SupA_zero (B : ℕ) : SupA B fun _ => 0 := fun _ _ _ _ _ => by simp

/-! ### Lemma 25: good intervals -/

/-- `[u, v]` is good for `N`. -/
def Good (N u v : ℕ) : Prop :=
  (u + v ≤ N ∧ 2 * N + 1 ≤ 2 * u + 4 * v) ∨ (N < u + v ∧ 4 * u + 2 * v ≤ 4 * N + 2)

/-- The closed form of `Γ` for `β = 1_{[u,v]}`: the numbers of `x ≤ s` in `[2u-1, 2v]` and in
`[2N-2v, 2N-2u+1]`. -/
def Fint (N u v s : ℕ) : ℕ := (min s (2 * v) + 2 - 2 * u) + (min s (2 * N - 2 * u + 1) + 1 - (2 * N - 2 * v))

lemma Fint1_succ (u v s : ℕ) :
    min (s + 1) (2 * v) + 2 - 2 * u = (min s (2 * v) + 2 - 2 * u) + ind u v ((s + 2) / 2) := by
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 2) / 2 = m + 1 by omega]; simp only [ind]; omega
  · rw [show (2 * m + 1 + 2) / 2 = m + 1 by omega]; simp only [ind]; omega

lemma Fint2_succ {N u v : ℕ} (hu : 1 ≤ u) (hv : v + 1 ≤ N) (s : ℕ) :
    min (s + 1) (2 * N - 2 * u + 1) + 1 - (2 * N - 2 * v) =
      (min s (2 * N - 2 * u + 1) + 1 - (2 * N - 2 * v)) + ind u v (N - (s + 1) / 2) := by
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega]; simp only [ind]; omega
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; simp only [ind]; omega

lemma Gam_ind {N u v : ℕ} (hu : 1 ≤ u) (hv : v + 1 ≤ N) (s : ℕ) :
    Gam N (fun j => (ind u v j : ℚ)) s = Fint N u v s := by
  induction s with
  | zero =>
    rw [Gam_zero, show Fint N u v 0 = 0 by unfold Fint; omega]; simp
  | succ s ih =>
    rw [Gam_succ, ih]
    unfold Fint
    rw [Fint1_succ, Fint2_succ hu hv]; push_cast; ring

lemma Fint_sup {N u v y s : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v + 1 ≤ N) (hg : Good N u v)
    (hy : 1 ≤ y) (hs : 1 ≤ s) (hys : y + s ≤ 2 * N - 1) :
    Fint N u v y + Fint N u v s ≤ Fint N u v (y + s) := by
  unfold Good at hg; unfold Fint; omega

/-- Lemma 25 for one interval. -/
lemma sup_ind {N u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v + 1 ≤ N) (hg : Good N u v) :
    SupA (2 * N - 1) (Gam N fun j => (ind u v j : ℚ)) := fun y s h1 h2 h3 => by
  rw [Gam_ind hu hv, Gam_ind hu hv, Gam_ind hu hv]
  exact_mod_cast Fint_sup hu huv hv hg h1 h2 h3

/-- Nonnegative combinations of good intervals inside `[1, N - 1]`. -/
def GoodList (N : ℕ) (L : List (ℚ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ L, 0 ≤ e.1 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 + 1 ≤ N ∧ Good N e.2.1 e.2.2

/-- The function `j ↦ ∑ c 1_{[u,v]}(j)` of a list. -/
def combL (L : List (ℚ × ℕ × ℕ)) (j : ℕ) : ℚ := (L.map fun e => e.1 * (ind e.2.1 e.2.2 j : ℚ)).sum

/-- Lemma 25. -/
theorem sup_combL {N : ℕ} {L : List (ℚ × ℕ × ℕ)} (hL : GoodList N L) :
    SupA (2 * N - 1) (Gam N (combL L)) := by
  unfold combL
  refine SupA.congr ?_ fun s => (Gam_list N L s).symm
  induction L with
  | nil => simpa using SupA_zero _
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨h0, h1, h2, h3, h4⟩ := hL e (by simp)
    exact (SupA.smul (sup_ind h1 h2 h3 h4) h0).add (ih fun e he => hL e (by simp [he]))

lemma combL_nil (j : ℕ) : combL [] j = 0 := by simp [combL]

lemma combL_append (L L' : List (ℚ × ℕ × ℕ)) (j : ℕ) :
    combL (L ++ L') j = combL L j + combL L' j := by simp [combL]

lemma combL_nonneg {L : List (ℚ × ℕ × ℕ)} (hL : ∀ e ∈ L, 0 ≤ e.1) (j : ℕ) : 0 ≤ combL L j := by
  unfold combL
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (hL e (by simp)) (by positivity))
      (ih fun e he => hL e (by simp [he]))

lemma combL_zero {L : List (ℚ × ℕ × ℕ)} {j : ℕ} (h : ∀ e ∈ L, j < e.2.1 ∨ e.2.2 < j) :
    combL L j = 0 := by
  unfold combL
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun e he => h e (by simp [he]), ind_eq,
      ite_F (by have := h e (by simp); omega)]
    ring

/-! ### Lemma 26: the ramp -/

/-- `ρⱼ = N - w - j` for `w + 1 ≤ j ≤ N - w`, else `0`. -/
def rhoN (w N j : ℕ) : ℕ := if w + 1 ≤ j ∧ j ≤ N - w then N - w - j else 0

/-- The ramp `ρ` of Lemma 26. -/
def rho (w N j : ℕ) : ℚ := (rhoN w N j : ℚ)

lemma rho_nonneg (w N j : ℕ) : 0 ≤ rho w N j := by unfold rho; positivity

lemma rhoN_G {w N x : ℕ} (hN : 2 * w + 2 ≤ N) :
    rhoN w N ((x + 1) / 2) + rhoN w N (N - x / 2) +
      (if 2 * w + 1 ≤ x ∧ x ≤ 2 * N - 2 * w - 1 ∧ x % 2 = 1 then 1 else 0) =
      if 2 * w + 1 ≤ x ∧ x ≤ 2 * N - 2 * w - 1 then N - 2 * w else 0 := by
  unfold rhoN; split_ifs <;> omega

/-- `G = h` at the even and `h - 1` at the odd positions of `[2w+1, 2N-2w-1]`, `h = N - 2w`. -/
lemma rho_G {w N x : ℕ} (hN : 2 * w + 2 ≤ N) :
    rho w N ((x + 1) / 2) + rho w N (N - x / 2) =
      if 2 * w + 1 ≤ x ∧ x ≤ 2 * N - 2 * w - 1 then
        ((N - 2 * w : ℕ) : ℚ) - (if x % 2 = 1 then 1 else 0) else 0 := by
  have h := rhoN_G (x := x) hN
  unfold rho
  by_cases hP : 2 * w + 1 ≤ x ∧ x ≤ 2 * N - 2 * w - 1
  · rw [ite_T hP] at h ⊢
    by_cases ho : x % 2 = 1
    · rw [ite_T ⟨hP.1, hP.2, ho⟩] at h; rw [ite_T ho, ← h]; push_cast; ring
    · rw [ite_F (by tauto)] at h; rw [ite_F ho, ← h]; push_cast; ring
  · rw [ite_F hP] at h ⊢
    rw [ite_F (by tauto)] at h
    have : rhoN w N ((x + 1) / 2) = 0 ∧ rhoN w N (N - x / 2) = 0 := by omega
    rw [this.1, this.2]; simp

/-- The closed form `Γ_ρ(s) = h ℓ(s) - o(s)`. -/
lemma Gam_rho {w N : ℕ} (hN : 2 * w + 2 ≤ N) (s : ℕ) :
    Gam N (rho w N) s = ((N - 2 * w : ℕ) : ℚ) * ((min s (2 * N - 2 * w - 1) - 2 * w : ℕ) : ℚ) -
      (((min s (2 * N - 2 * w - 1) + 1) / 2 - w : ℕ) : ℚ) := by
  induction s with
  | zero => rw [Gam_zero]; simp
  | succ s ih =>
    rw [Gam_succ, ih, show (s + 2) / 2 = (s + 1 + 1) / 2 by omega, rho_G hN]
    by_cases hP : 2 * w + 1 ≤ s + 1 ∧ s + 1 ≤ 2 * N - 2 * w - 1
    · rw [ite_T hP]
      have e1 : min (s + 1) (2 * N - 2 * w - 1) - 2 * w = (min s (2 * N - 2 * w - 1) - 2 * w) + 1 := by
        omega
      rw [e1]
      by_cases ho : (s + 1) % 2 = 1
      · have e2 : (min (s + 1) (2 * N - 2 * w - 1) + 1) / 2 - w =
            ((min s (2 * N - 2 * w - 1) + 1) / 2 - w) + 1 := by omega
        rw [e2, ite_T ho]; push_cast; ring
      · have e2 : (min (s + 1) (2 * N - 2 * w - 1) + 1) / 2 - w =
            ((min s (2 * N - 2 * w - 1) + 1) / 2 - w) := by omega
        rw [e2, ite_F ho]; push_cast; ring
    · rw [ite_F hP]
      have e1 : min (s + 1) (2 * N - 2 * w - 1) - 2 * w = (min s (2 * N - 2 * w - 1) - 2 * w) := by
        omega
      have e2 : (min (s + 1) (2 * N - 2 * w - 1) + 1) / 2 - w =
          ((min s (2 * N - 2 * w - 1) + 1) / 2 - w) := by omega
      rw [e1, e2]; ring

/-- Lemma 26. -/
theorem sup_rho {w N : ℕ} (hN : 2 * w + 2 ≤ N) : SupA (2 * N - 1) (Gam N (rho w N)) := by
  intro y s hy hs hys
  rw [Gam_rho hN, Gam_rho hN, Gam_rho hN]
  set l : ℕ → ℤ := fun t => ((min t (2 * N - 2 * w - 1) - 2 * w : ℕ) : ℤ) with hl
  set o : ℕ → ℤ := fun t => (((min t (2 * N - 2 * w - 1) + 1) / 2 - w : ℕ) : ℤ) with ho
  have h1 : 0 ≤ l (y + s) - l y - l s ∧ o (y + s) - o y - o s ≤ 2 * (l (y + s) - l y - l s) := by
    simp only [hl, ho]; omega
  have h2 : (2 : ℤ) ≤ ((N - 2 * w : ℕ) : ℤ) := by omega
  have h3 : 2 * (l (y + s) - l y - l s) ≤ ((N - 2 * w : ℕ) : ℤ) * (l (y + s) - l y - l s) :=
    mul_le_mul_of_nonneg_right h2 h1.1
  have h4 : ((N - 2 * w : ℕ) : ℤ) * l y - o y + (((N - 2 * w : ℕ) : ℤ) * l s - o s) ≤
      ((N - 2 * w : ℕ) : ℤ) * l (y + s) - o (y + s) := by nlinarith
  simp only [hl, ho] at h4
  exact_mod_cast h4

end Blotto
