import Blotto.EdgeStep

/-!
# Item B5c, part 4: the configurations that start the induction (Lemma 28, Proposition 29(b))

For `2w + 2 ≤ N ≤ 5w`, `d = N - 2w - 1`, the pair weights `β = p 1_{[w+1,N-1]} + q ρ` and the
mixture of Lemma 28 with the piecewise linear weights `u` form a configuration.  The parameter
`q` is kept as a variable as long as possible: the marginal identity holds on `[1, P]`, `P = w + 1`,
for every `q` (with `p = qR`), and on `[P + 1, N]` up to a constant, which vanishes for the value
of `q` in the paper by the moment identity `∑ k τₖ = S N/3`.
-/

namespace Blotto

open Finset

namespace Seed

/-- `d = N - 2w - 1`. -/
def d (w N : ℕ) : ℚ := (N : ℚ) - 2 * w - 1
/-- `S = N + w + 2`. -/
def S (w N : ℕ) : ℚ := (N : ℚ) + w + 2
/-- `3w - d`. -/
def e1 (w N : ℕ) : ℚ := 3 * (w : ℚ) - d w N
/-- `2d + 3`. -/
def e2 (w N : ℕ) : ℚ := 2 * d w N + 3
/-- `p/q = (6w² - wd + d² + 3w + d)/(3w - d)`. -/
def R (w N : ℕ) : ℚ := (6 * (w : ℚ) ^ 2 - w * d w N + d w N ^ 2 + 3 * w + d w N) / e1 w N
/-- `p = qR`. -/
def p (w N : ℕ) (q : ℚ) : ℚ := q * R w N
/-- `α`. -/
def al (w N : ℕ) (q : ℚ) : ℚ := if N < 3 * w + 1 then q / e1 w N else q / e2 w N
/-- `A`. -/
def A (w N : ℕ) (q : ℚ) : ℚ :=
  (1 + (3 * w + 2) * q - 4 * p w N q / (N * ((N : ℚ) - w))) / ((N : ℚ) - w - 1)
/-- `A' = A - αS`. -/
def A' (w N : ℕ) (q : ℚ) : ℚ := A w N q - al w N q * S w N

/-- The weights `u` of Proposition 29(b). -/
def u (w N : ℕ) (q : ℚ) (k : ℕ) : ℚ :=
  if k ≤ w + 1 then
    A' w N q * (1 - 3 * k / S w N) - (if k = 1 then p w N q / ((N : ℚ) - w) else 0) +
      (if k = w + 1 then 2 * p w N q / (N * ((N : ℚ) - w)) else 0)
  else if N < 3 * w + 1 then
    (if k ≤ N - w then q * (3 * k - 2 * d w N - 3) / e1 w N
     else if k ≤ 2 * w then 0 else 3 * q * (k - 2 * w - 1) / e1 w N)
  else
    (if k ≤ 2 * w then q * (3 * k - 3 * w + d w N) / e2 w N
     else if k ≤ N - w then q * S w N * (3 * k - S w N) / (e1 w N * e2 w N)
     else 3 * q * (k - N + w - 1) / e2 w N)

/-- The prescribed marginal, written out. -/
def tauS (w N : ℕ) (q : ℚ) (k : ℕ) : ℚ :=
  1 + (if 2 ≤ k ∧ k ≤ N - w then p w N q else 0) +
    (if w + 1 ≤ k ∧ k ≤ N - w then q * ((k : ℚ) - w - 1) else 0) -
    (if w + 2 ≤ k then p w N q else 0) - (if 2 * w + 1 ≤ k then q * ((k : ℚ) - 2 * w - 1) else 0)

/-- The pair weights `β = p 1_{[w+1, N-1]} + q ρ`. -/
def beta (w N : ℕ) (q : ℚ) (j : ℕ) : ℚ := p w N q * ind (w + 1) (N - 1) j + q * rho w N j

lemma rho_refl1 {w N k : ℕ} (hN : 2 * w + 2 ≤ N) (_hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    rho w N (N + 1 - k) = if w + 1 ≤ k ∧ k ≤ N - w then (k : ℚ) - w - 1 else 0 := by
  unfold rho rhoN
  split_ifs with h1 h2 h2
  · rw [show N - w - (N + 1 - k) = k - w - 1 by omega, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]; push_cast; ring
  · omega
  · omega
  · rfl

lemma rho_refl2 {w N k : ℕ} (hN : 2 * w + 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    rho w N (N + w + 1 - k) = if 2 * w + 1 ≤ k then (k : ℚ) - 2 * w - 1 else 0 := by
  unfold rho rhoN
  split_ifs with h1 h2 h2
  · rw [show N - w - (N + w + 1 - k) = k - (2 * w + 1) by omega, Nat.cast_sub h2]; push_cast; ring
  · omega
  · omega
  · rfl

lemma tau_eq {w N : ℕ} (q : ℚ) (hN : 2 * w + 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    tau w N (beta w N q) k = tauS w N q k := by
  unfold tau tauS beta
  rw [rho_refl1 hN hk1 hk2, rho_refl2 hN hk1 hk2, ind_eq, ind_eq]
  have i1 : (w + 1 ≤ N + 1 - k ∧ N + 1 - k ≤ N - 1) ↔ (2 ≤ k ∧ k ≤ N - w) := by omega
  have i2 : (w + 1 ≤ N + w + 1 - k ∧ N + w + 1 - k ≤ N - 1) ↔ (w + 2 ≤ k) := by omega
  simp only [i1, i2]
  split_ifs <;> ring

/-! ### Lemma 28 -/

/-- `I_x = [lo x, hi x]`. -/
def lo (w x : ℕ) : ℕ := max 1 (w + 2 - x)
def hi (w N x : ℕ) : ℕ := min N (N + w + 1 - x)

/-- The mixture of Lemma 28: the triples `(x, y, S - x - y)`, `y ∈ I_x`, with weight `u_x`. -/
noncomputable def T (w N : ℕ) (q : ℚ) : List (ℚ × ℕ × ℕ × ℕ) :=
  (Icc 1 N).toList.flatMap fun x =>
    (Icc (lo w x) (hi w N x)).toList.map fun y => (u w N q x, x, y, N + w + 2 - x - y)

/-- `(Mu)_k = n_k u_k + 2 ∑_{j ∈ I_k} u_j`. -/
def Mu (w N : ℕ) (q : ℚ) (k : ℕ) : ℚ :=
  ((hi w N k + 1 - lo w k : ℕ) : ℚ) * u w N q k + 2 * ∑ x ∈ Icc (lo w k) (hi w N k), u w N q x

lemma tm_flatMap {α : Type} (L : List α) (g : α → List (ℚ × ℕ × ℕ × ℕ)) (k : ℕ) :
    tm (L.flatMap g) k = (L.map fun x => tm (g x) k).sum := by
  induction L with
  | nil => simp [tm]
  | cons a L ih => rw [List.flatMap_cons, tm_append, ih]; simp

/-- Lemma 28: the marginal of the mixture is `Mu`. -/
lemma tm_T {w N : ℕ} (q : ℚ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N) : tm (T w N q) k = Mu w N q k := by
  unfold T Mu
  rw [tm_flatMap, sum_map_toList]
  have inner : ∀ x ∈ Icc 1 N, tm ((Icc (lo w x) (hi w N x)).toList.map fun y =>
      (u w N q x, x, y, N + w + 2 - x - y)) k =
      (if x = k then ((hi w N k + 1 - lo w k : ℕ) : ℚ) * u w N q k else 0) +
      2 * (if x ∈ Icc (lo w k) (hi w N k) then u w N q x else 0) := by
    intro x hx
    simp only [mem_Icc] at hx
    unfold tm cnt3
    rw [List.map_map, sum_map_toList]
    simp only [Function.comp_def, mul_add, sum_add_distrib]
    have e1 : ∑ y ∈ Icc (lo w x) (hi w N x), u w N q x * (if x = k then (1 : ℚ) else 0) =
        if x = k then ((hi w N k + 1 - lo w k : ℕ) : ℚ) * u w N q k else 0 := by
      split_ifs with h
      · subst h; rw [sum_const, Nat.card_Icc]; simp [mul_comm]
      · simp
    have e2 : ∑ y ∈ Icc (lo w x) (hi w N x), u w N q x * (if y = k then (1 : ℚ) else 0) =
        if x ∈ Icc (lo w k) (hi w N k) then u w N q x else 0 := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq']
      have : (k ∈ Icc (lo w x) (hi w N x)) ↔ (x ∈ Icc (lo w k) (hi w N k)) := by
        simp only [mem_Icc, lo, hi]; omega
      simp only [this]
    have e3 : ∑ y ∈ Icc (lo w x) (hi w N x),
        u w N q x * (if N + w + 2 - x - y = k then (1 : ℚ) else 0) =
        if x ∈ Icc (lo w k) (hi w N k) then u w N q x else 0 := by
      have e3' : ∀ y ∈ Icc (lo w x) (hi w N x),
          u w N q x * (if N + w + 2 - x - y = k then (1 : ℚ) else 0) =
          if N + w + 2 - x - k = y then u w N q x else 0 := by
        intro y hy
        simp only [mem_Icc, lo, hi] at hy
        by_cases h : N + w + 2 - x - k = y
        · rw [ite_T h, ite_T (by omega), mul_one]
        · rw [ite_F h, ite_F (by omega), mul_zero]
      rw [sum_congr rfl e3', sum_ite_eq]
      have : (N + w + 2 - x - k ∈ Icc (lo w x) (hi w N x)) ↔ (x ∈ Icc (lo w k) (hi w N k)) := by
        simp only [mem_Icc, lo, hi]; omega
      simp only [this]
    rw [e1, e2, e3]; ring
  rw [sum_congr rfl inner, sum_add_distrib, sum_ite_eq', ← mul_sum, sum_ite_mem]
  rw [ite_T (by simp only [mem_Icc]; omega)]
  congr 2
  rw [inter_eq_right.mpr]
  intro x hx; simp only [mem_Icc, lo, hi] at hx ⊢; omega

/-! ### Differences of `Mu` -/

lemma Mu_succ_hi {w N : ℕ} (q : ℚ) {k : ℕ} (hk1 : w + 1 ≤ k) (hk2 : k + 1 ≤ N) :
    Mu w N q (k + 1) - Mu w N q k = ((N : ℚ) + w - k) * u w N q (k + 1) -
      ((N : ℚ) + w + 1 - k) * u w N q k - 2 * u w N q (N + w + 1 - k) := by
  unfold Mu
  obtain ⟨m, hm⟩ : ∃ m, m = N + w - k := ⟨_, rfl⟩
  have hmq : (m : ℚ) = N + w - k := by rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have l1 : lo w k = 1 := by unfold lo; omega
  have l2 : lo w (k + 1) = 1 := by unfold lo; omega
  have h1 : hi w N k = m + 1 := by unfold hi; omega
  have h2 : hi w N (k + 1) = m := by unfold hi; omega
  rw [l1, l2, h1, h2, sum_Icc_succ_top (by omega), show N + w + 1 - k = m + 1 by omega]
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  push_cast
  rw [hmq]; ring

lemma Mu_succ_lo {w N : ℕ} (q : ℚ) (hN : 2 * w + 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w) :
    Mu w N q (k + 1) - Mu w N q k = ((N : ℚ) - w + k) * u w N q (k + 1) -
      ((N : ℚ) - w - 1 + k) * u w N q k + 2 * u w N q (w + 1 - k) := by
  unfold Mu
  obtain ⟨a, ha⟩ : ∃ a, a = w + 1 - k := ⟨_, rfl⟩
  have haq : (a : ℚ) = w + 1 - k := by rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
  have l1 : lo w k = a + 1 := by unfold lo; omega
  have l2 : lo w (k + 1) = a := by unfold lo; omega
  have h1 : hi w N k = N := by unfold hi; omega
  have h2 : hi w N (k + 1) = N := by unfold hi; omega
  rw [l1, l2, h1, h2, ← insert_left_Ioc (by omega : a ≤ N), sum_insert (by simp),
    Icc_add_one_left_eq_Ioc, ← ha]
  rw [show N + 1 - a = (N - a) + 1 by omega, show N + 1 - (a + 1) = N - a by omega]
  push_cast [Nat.cast_sub (by omega : a ≤ N)]
  rw [haq]; ring

/-! ### The local identities -/

lemma e1_pos {w N : ℕ} (hN2 : N ≤ 5 * w) : 0 < e1 w N := by
  unfold e1 d; have : (N : ℚ) ≤ 5 * w := by exact_mod_cast hN2
  linarith

lemma e2_pos {w N : ℕ} (hN1 : 2 * w + 2 ≤ N) : 0 < e2 w N := by
  unfold e2 d; have : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  linarith

lemma S_pos (w N : ℕ) : 0 < S w N := by unfold S; positivity

/-- `(Mu)_{k+1} - (Mu)_k = τ_{k+1} - τ_k` for `w + 2 ≤ k < N`, for every `q`. -/
lemma loc_hi {w N k : ℕ} (q : ℚ) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w)
    (hk1 : w + 2 ≤ k) (hk2 : k + 1 ≤ N) :
    ((N : ℚ) + w - k) * u w N q (k + 1) - ((N : ℚ) + w + 1 - k) * u w N q k -
      2 * u w N q (N + w + 1 - k) = tauS w N q (k + 1) - tauS w N q k := by
  obtain ⟨r, hr⟩ : ∃ r, r = N + w + 1 - k := ⟨_, rfl⟩
  have hrq : (r : ℚ) = N + w + 1 - k := by rw [hr, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hr]
  have he1 := (e1_pos hN2).ne'
  have he2 := (e2_pos hN1).ne'
  unfold u tauS p R
  by_cases h4 : k < N - w <;>
  by_cases h5 : k < 2 * w <;>
  by_cases h3 : N < 3 * w + 1 <;>
  rcases eq_or_ne N (k + w) with rfl | h1 <;>
  rcases eq_or_ne k (2 * w) with rfl | h2 <;>
  first
  | (exfalso; omega)
  | (simp (disch := omega) only [ite_T, ite_F]
     push_cast
     try rw [hrq]
     field_simp
     (try unfold e1); (try unfold e2); (try unfold d); (try unfold S)
     push_cast
     ring)

/-- `(Mu)_{k+1} - (Mu)_k = τ_{k+1} - τ_k` for `1 ≤ k ≤ w`, for every `q`. -/
lemma loc_lo {w N k : ℕ} (q : ℚ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ w) :
    ((N : ℚ) - w + k) * u w N q (k + 1) - ((N : ℚ) - w - 1 + k) * u w N q k +
      2 * u w N q (w + 1 - k) = tauS w N q (k + 1) - tauS w N q k := by
  obtain ⟨a, ha⟩ : ∃ a, a = w + 1 - k := ⟨_, rfl⟩
  have haq : (a : ℚ) = w + 1 - k := by rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← ha]
  have hS := (S_pos w N).ne'
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have hNw : (N : ℚ) - w ≠ 0 := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  have hN0 : (N : ℚ) ≠ 0 := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  unfold u tauS
  rcases (by omega : k = 1 ∨ k = w ∨ (1 < k ∧ k < w)) with rfl | rfl | ⟨h1, h2⟩ <;>
  first
  | (exfalso; omega)
  | (simp (disch := omega) only [ite_T, ite_F]
     push_cast
     try rw [haq]
     field_simp
     (try unfold S)
     push_cast
     ring)

/-! ### The value at `P = w + 1` -/

lemma sum_Ioc_lin {a b : ℕ} (hab : a ≤ b) (α γ : ℚ) :
    ∑ j ∈ Ioc a b, (α * (j : ℚ) + γ) = ((b : ℚ) - a) * (α * ((a : ℚ) + b + 1) / 2 + γ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ioc_succ_top hab, ih]; push_cast; ring

lemma sum_piece {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) (α γ : ℚ)
    (h : ∀ j, a < j → j ≤ b → f j = α * j + γ) :
    ∑ j ∈ Ioc a b, f j = ((b : ℚ) - a) * (α * ((a : ℚ) + b + 1) / 2 + γ) := by
  rw [← sum_Ioc_lin hab]
  exact sum_congr rfl fun j hj => by simp only [mem_Ioc] at hj; exact h j hj.1 hj.2

lemma sum_first {w N : ℕ} (q : ℚ) (hw : 1 ≤ w) :
    ∑ j ∈ Ioc 0 (w + 1), u w N q j = A' w N q * ((w : ℚ) + 1 - 3 * ((w : ℚ) + 1) * (w + 2) /
      (2 * S w N)) - p w N q / ((N : ℚ) - w) + 2 * p w N q / (N * ((N : ℚ) - w)) := by
  have e : ∀ j ∈ Ioc 0 (w + 1), u w N q j = (-(3 * A' w N q / S w N) * j + A' w N q) +
      (if 1 = j then -(p w N q / ((N : ℚ) - w)) else 0) +
      (if w + 1 = j then 2 * p w N q / (N * ((N : ℚ) - w)) else 0) := by
    intro j hj
    simp only [mem_Ioc] at hj
    unfold u
    rw [ite_T (by omega)]
    split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring)
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq,
    ite_T (by simp only [mem_Ioc]; omega), ite_T (by simp only [mem_Ioc]; omega),
    sum_Ioc_lin (by omega)]
  have hS := (S_pos w N).ne'
  push_cast; field_simp; ring

/-- `(Mu)_P = τ_P` for every `q`. -/
lemma Mu_P {w N : ℕ} (q : ℚ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    Mu w N q (w + 1) = tauS w N q (w + 1) := by
  have he1 := (e1_pos hN2).ne'
  have he2 := (e2_pos hN1).ne'
  have hS := (S_pos w N).ne'
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have hNw : (N : ℚ) - w ≠ 0 := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  have hNw1 : (N : ℚ) - w - 1 ≠ 0 := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  have hN0 : (N : ℚ) ≠ 0 := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  unfold Mu
  rw [show lo w (w + 1) = 1 by unfold lo; omega, show hi w N (w + 1) = N by unfold hi; omega,
    show Icc 1 N = Ioc 0 N from Icc_add_one_left_eq_Ioc 0 N,
    ← sum_Ioc_consecutive _ (by omega : 0 ≤ w + 1) (by omega : w + 1 ≤ N),
    sum_first q (by omega)]
  have hu : u w N q (w + 1) = A' w N q * (1 - 3 * ((w : ℚ) + 1) / S w N) +
      2 * p w N q / (N * ((N : ℚ) - w)) := by
    unfold u; rw [ite_T le_rfl, ite_F (by omega), ite_T rfl]; push_cast; ring
  have ht : tauS w N q (w + 1) = 1 + p w N q := by
    unfold tauS
    rw [ite_T (by omega), ite_T (by omega), ite_F (by omega), ite_F (by omega)]; push_cast; ring
  rw [hu, ht, show N + 1 - 1 = N by omega]
  by_cases h3 : N < 3 * w + 1
  · rw [← sum_Ioc_consecutive _ (by omega : w + 1 ≤ N - w) (by omega : N - w ≤ N),
      ← sum_Ioc_consecutive _ (by omega : N - w ≤ 2 * w) (by omega : 2 * w ≤ N)]
    rw [sum_piece (by omega) _ (3 * q / e1 w N) (-(q * (2 * d w N + 3) / e1 w N)) (fun j h1 h2 => by
        unfold u; rw [ite_F (by omega), ite_T h3, ite_T (by omega)]; field_simp; ring),
      sum_piece (by omega) _ 0 0 (fun j h1 h2 => by
        unfold u; rw [ite_F (by omega), ite_T h3, ite_F (by omega), ite_T (by omega)]; ring),
      sum_piece (by omega) _ (3 * q / e1 w N) (-(3 * q * (2 * w + 1) / e1 w N)) (fun j h1 h2 => by
        unfold u; rw [ite_F (by omega), ite_T h3, ite_F (by omega), ite_F (by omega)]
        field_simp; ring)]
    unfold A' A al
    rw [ite_T h3]
    unfold p R
    push_cast [Nat.cast_sub (by omega : w ≤ N)]
    field_simp
    unfold e1 d S
    ring
  · rw [← sum_Ioc_consecutive _ (by omega : w + 1 ≤ 2 * w) (by omega : 2 * w ≤ N),
      ← sum_Ioc_consecutive _ (by omega : 2 * w ≤ N - w) (by omega : N - w ≤ N)]
    rw [sum_piece (by omega) _ (3 * q / e2 w N) (q * (d w N - 3 * w) / e2 w N) (fun j h1 h2 => by
        unfold u; rw [ite_F (by omega), ite_F h3, ite_T (by omega)]; field_simp; ring),
      sum_piece (by omega) _ (3 * q * S w N / (e1 w N * e2 w N)) (-(q * S w N ^ 2 / (e1 w N * e2 w N)))
        (fun j h1 h2 => by
          unfold u; rw [ite_F (by omega), ite_F h3, ite_F (by omega), ite_T (by omega)]
          field_simp; ring),
      sum_piece (by omega) _ (3 * q / e2 w N) (3 * q * ((w : ℚ) - 1 - N) / e2 w N) (fun j h1 h2 => by
        unfold u; rw [ite_F (by omega), ite_F h3, ite_F (by omega), ite_F (by omega)]
        field_simp; ring)]
    unfold A' A al
    rw [ite_F h3]
    unfold p R
    push_cast [Nat.cast_sub (by omega : w ≤ N), Nat.cast_sub (by omega : 2 * w ≤ N)]
    field_simp
    unfold e1 e2 d S
    ring

/-! ### The marginal -/

lemma beta_lo {w N : ℕ} (q : ℚ) {j : ℕ} (hj : j ≤ w) : beta w N q j = 0 := by
  unfold beta rho rhoN; rw [ind_lt (by omega), ite_F (by omega)]; simp

lemma beta_hi {w N : ℕ} (q : ℚ) (hw : 1 ≤ w) {j : ℕ} (hj : N ≤ j) : beta w N q j = 0 := by
  unfold beta rho rhoN; rw [ind_lt (by omega), ite_F (by omega)]; simp

lemma T_mem {w N : ℕ} {q : ℚ} {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ T w N q) :
    ∃ x y, 1 ≤ x ∧ x ≤ N ∧ lo w x ≤ y ∧ y ≤ hi w N x ∧ t = (u w N q x, x, y, N + w + 2 - x - y) := by
  simp only [T, List.mem_flatMap, List.mem_map, mem_toList, mem_Icc] at ht
  obtain ⟨x, hx, y, hy, rfl⟩ := ht
  exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, rfl⟩

lemma T_range {w N : ℕ} (q : ℚ) : ∀ t ∈ T w N q, TrRange N t := by
  intro t ht
  obtain ⟨x, y, h1, h2, h3, h4, rfl⟩ := T_mem ht
  simp only [lo, hi] at h3 h4; unfold TrRange; dsimp only; omega

lemma T_sum {w N : ℕ} (q : ℚ) : ∀ t ∈ T w N q, t.2.1 + t.2.2.1 + t.2.2.2 = N + w + 2 := by
  intro t ht
  obtain ⟨x, y, h1, h2, h3, h4, rfl⟩ := T_mem ht
  simp only [lo, hi] at h3 h4; dsimp only; omega

lemma marg_lo {w N : ℕ} (q : ℚ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ w + 1) : Mu w N q k = tauS w N q k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = w + 1 - m := ⟨w + 1 - k, by omega⟩
  induction m with
  | zero => simpa using Mu_P q hw hN1 hN2
  | succ m ih =>
    have h1 := Mu_succ_lo q hN1 (k := w + 1 - (m + 1)) (by omega) (by omega)
    have h2 := loc_lo q hw hN1 (k := w + 1 - (m + 1)) (by omega) (by omega)
    rw [show w + 1 - (m + 1) + 1 = w + 1 - m by omega] at h1 h2
    have h3 := ih (by omega) (by omega)
    linarith

lemma marg_hi {w N : ℕ} (q : ℚ) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) {k : ℕ}
    (hk1 : w + 2 ≤ k) (hk2 : k ≤ N) :
    Mu w N q k - tauS w N q k = Mu w N q (w + 2) - tauS w N q (w + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = w + 2 + m := ⟨k - (w + 2), by omega⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := Mu_succ_hi (w := w) (N := N) q (k := w + 2 + m) (by omega) (by omega)
    have h2 := loc_hi q hN1 hN2 (k := w + 2 + m) (by omega) (by omega)
    rw [show w + 2 + (m + 1) = w + 2 + m + 1 by ring]
    have h3 := ih (by omega) (by omega)
    linarith

lemma sum_ite_ge (a N : ℕ) (f : ℕ → ℚ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc 1 N, (if a ≤ k then f k else 0) = ∑ k ∈ Ioc (a - 1) N, f k := by
  rw [← sum_filter]
  congr 1
  ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega

/-- The marginal identity, given the moment identity `w ∑ β = N(N - 1 - 2w)/6`. -/
lemma marg {w N : ℕ} (q : ℚ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w)
    (hβ : (w : ℚ) * ∑ j ∈ Icc 1 N, beta w N q j = N * (N - 1 - 2 * w) / 6) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N) : tm (T w N q) k = tau w N (beta w N q) k := by
  rw [tm_T q hk1 hk2, tau_eq q hN1 hk1 hk2]
  set c := Mu w N q (w + 2) - tauS w N q (w + 2) with hc
  have hF : ∀ k ∈ Icc 1 N, tm (T w N q) k - tau w N (beta w N q) k = if w + 2 ≤ k then c else 0 := by
    intro k hk
    simp only [mem_Icc] at hk
    rw [tm_T q hk.1 hk.2, tau_eq q hN1 hk.1 hk.2]
    split_ifs with h
    · exact marg_hi q hN1 hN2 h hk.2
    · rw [marg_lo q hw hN1 hN2 hk.1 (by omega)]; ring
  have E1 : ∑ k ∈ Icc 1 N, (tm (T w N q) k - tau w N (beta w N q) k) = c * ((N : ℚ) - w - 1) := by
    rw [sum_congr rfl hF, sum_ite_ge _ _ _ (by omega), sum_const, Nat.card_Ioc, nsmul_eq_mul]
    rw [show w + 2 - 1 = w + 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have E2 : ∑ k ∈ Icc 1 N, (k : ℚ) * (tm (T w N q) k - tau w N (beta w N q) k) =
      c * (((N : ℚ) - w - 1) * (N + w + 2) / 2) := by
    rw [sum_congr rfl fun k hk => by rw [hF k hk, mul_ite, mul_zero], sum_ite_ge _ _ _ (by omega),
      show w + 2 - 1 = w + 1 by omega, sum_piece (by omega) _ c 0 (fun j _ _ => by ring)]
    push_cast; ring
  rw [sum_sub_distrib, sum_tm (T_range q), sum_tau (fun j hj => beta_lo q hj)
    (fun j hj => beta_hi q (by omega) hj)] at E1
  simp only [mul_sub] at E2
  rw [sum_sub_distrib, wsum_tm (T_range q) (T_sum q), wsum_tau (fun j hj => beta_lo q hj)
    (fun j hj => beta_hi q (by omega) hj), hβ] at E2
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have hc0 : c * (((N : ℚ) - w - 1) * (N + w + 2)) = 0 := by push_cast at E2; nlinarith
  have hpos : 0 < ((N : ℚ) - w - 1) * (N + w + 2) := by
    have : (0 : ℚ) ≤ w := by positivity
    apply mul_pos <;> linarith
  have : c = 0 := by
    rcases mul_eq_zero.1 hc0 with h | h
    · exact h
    · linarith
  by_cases h : w + 2 ≤ k
  · have := marg_hi q hN1 hN2 h hk2; linarith
  · exact marg_lo q hw hN1 hN2 hk1 (by omega)

/-! ### The value of `q` -/

/-- `D₀`. -/
def D0 (w N : ℕ) : ℚ := d w N ^ 3 + 3 * w * d w N ^ 2 + 10 * (w : ℚ) ^ 2 * d w N + 12 * (w : ℚ) ^ 3 +
  d w N ^ 2 + 11 * w * d w N + 6 * (w : ℚ) ^ 2

/-- `q = N d (3w - d)/(3w D₀)`. -/
def qv (w N : ℕ) : ℚ := N * d w N * e1 w N / (3 * w * D0 w N)

lemma d_cast {w N : ℕ} (hN1 : 2 * w + 2 ≤ N) : d w N = ((N - 2 * w - 1 : ℕ) : ℚ) := by
  unfold d; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma D0_pos {w N : ℕ} (hN1 : 2 * w + 2 ≤ N) (hw : 1 ≤ w) : 0 < D0 w N := by
  unfold D0; rw [d_cast hN1]
  have : (1 : ℚ) ≤ w := by exact_mod_cast hw
  positivity

lemma qv_nonneg {w N : ℕ} (hw : 1 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) : 0 ≤ qv w N := by
  unfold qv
  have := (e1_pos hN2).le
  have := (D0_pos hN1 hw).le
  rw [d_cast hN1]
  positivity

lemma R_nonneg {w N : ℕ} (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) : 0 ≤ R w N := by
  unfold R
  have h1 := e1_pos hN2
  have h2 : d w N ≤ 3 * w := by unfold e1 at h1; linarith
  have h3 : 0 ≤ d w N := by rw [d_cast hN1]; positivity
  apply div_nonneg _ h1.le
  have : (0 : ℚ) ≤ w := by positivity
  nlinarith

lemma sum_ite_between (a b N : ℕ) (f : ℕ → ℚ) (hb : b ≤ N) :
    ∑ k ∈ Icc 1 N, (if a + 1 ≤ k ∧ k ≤ b then f k else 0) = ∑ k ∈ Ioc a b, f k := by
  rw [← sum_filter]
  congr 1
  ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega

lemma sum_beta {w N : ℕ} (q : ℚ) (hN1 : 2 * w + 2 ≤ N) :
    ∑ j ∈ Icc 1 N, beta w N q j =
      p w N q * ((N : ℚ) - w - 1) + q * (((N : ℚ) - 2 * w) * ((N : ℚ) - 2 * w - 1) / 2) := by
  unfold beta
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  congr 2
  · simp only [ind_eq]
    rw [sum_ite_between w (N - 1) N _ (by omega), sum_piece (by omega) _ 0 1 (fun _ _ _ => by ring)]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · unfold rho rhoN
    have e : ∀ j, (((if w + 1 ≤ j ∧ j ≤ N - w then N - w - j else 0 : ℕ)) : ℚ) =
        if w + 1 ≤ j ∧ j ≤ N - w then ((N - w - j : ℕ) : ℚ) else 0 := fun j => by
      split_ifs <;> rfl
    simp only [e]
    rw [sum_ite_between w (N - w) N _ (by omega), sum_piece (by omega) _ (-1) ((N : ℚ) - w)
      (fun j _ h2 => by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring)]
    rw [Nat.cast_sub (by omega)]; ring

/-- The moment identity `w ∑ β = N(N - 1 - 2w)/6` for the value of `q`. -/
lemma moment {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    (w : ℚ) * ∑ j ∈ Icc 1 N, beta w N (qv w N) j = N * (N - 1 - 2 * w) / 6 := by
  rw [sum_beta _ hN1]
  have he1 := (e1_pos hN2).ne'
  have hD0 := (D0_pos hN1 (by omega)).ne'
  have hw0 : (w : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ w := by exact_mod_cast hw
    linarith
  unfold p R qv
  field_simp
  unfold D0 e1 d
  ring

/-! ### `u ≥ 0` -/

/-- The key inequality `A' ≥ pS/((N-w)(S-3))`, which gives `u₁ ≥ 0`. -/
def KeyIneq (w N : ℕ) : Prop :=
  p w N (qv w N) * S w N / (((N : ℚ) - w) * (S w N - 3)) ≤ A' w N (qv w N)

lemma u_nonneg {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w)
    (hK : KeyIneq w N) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N) : 0 ≤ u w N (qv w N) k := by
  have hq := qv_nonneg (by omega) hN1 hN2
  have hp : 0 ≤ p w N (qv w N) := mul_nonneg hq (R_nonneg hN1 hN2)
  have he1 := e1_pos hN2
  have he2 := e2_pos hN1
  have hS := S_pos w N
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have hN5 : (N : ℚ) ≤ 5 * w := by exact_mod_cast hN2
  have hNw : 0 < (N : ℚ) - w := by
    have : (0 : ℚ) ≤ w := by positivity
    linarith
  have hS3 : 0 < S w N - 3 := by unfold S; linarith
  have hA : 0 ≤ A' w N (qv w N) := le_trans (by positivity) hK
  have hkq1 : (1 : ℚ) ≤ k := by exact_mod_cast hk1
  have hkq2 : (k : ℚ) ≤ N := by exact_mod_cast hk2
  have hd : d w N = (N : ℚ) - 2 * w - 1 := rfl
  unfold u
  by_cases h1 : k ≤ w + 1
  · rw [ite_T h1]
    by_cases h2 : k = 1
    · -- `k = 1`
      subst h2
      rw [ite_T rfl, ite_F (by omega)]
      unfold KeyIneq at hK
      rw [div_le_iff₀ (mul_pos hNw hS3)] at hK
      have e : A' w N (qv w N) * (1 - 3 * ((1 : ℕ) : ℚ) / S w N) =
          A' w N (qv w N) * (S w N - 3) / S w N := by field_simp; push_cast; ring
      rw [e]
      have : p w N (qv w N) / ((N : ℚ) - w) ≤ A' w N (qv w N) * (S w N - 3) / S w N := by
        rw [div_le_div_iff₀ hNw hS]; nlinarith
      have : 0 ≤ 2 * p w N (qv w N) / (N * ((N : ℚ) - w)) := by
        have : (0 : ℚ) ≤ N := by positivity
        positivity
      linarith
    rw [ite_F h2]
    have hk : (k : ℚ) ≤ w + 1 := by exact_mod_cast h1
    have : 0 ≤ 1 - 3 * (k : ℚ) / S w N := by
      rw [sub_nonneg, div_le_one hS]; unfold S; linarith
    have h0 : 0 ≤ A' w N (qv w N) * (1 - 3 * (k : ℚ) / S w N) := mul_nonneg hA this
    by_cases h3 : k = w + 1
    · rw [ite_T h3]
      have : 0 ≤ 2 * p w N (qv w N) / (N * ((N : ℚ) - w)) := by
        have : (0 : ℚ) ≤ N := by positivity
        positivity
      linarith
    · rw [ite_F h3]; linarith
  rw [ite_F h1]
  have hk : (w : ℚ) + 2 ≤ k := by
    have : w + 2 ≤ k := by omega
    exact_mod_cast this
  by_cases h4 : N < 3 * w + 1
  · rw [ite_T h4]
    have h4' : (N : ℚ) < 3 * w + 1 := by exact_mod_cast h4
    split_ifs with h5 h6
    · apply div_nonneg _ he1.le
      apply mul_nonneg hq
      rw [hd]; linarith
    · exact le_refl 0
    · apply div_nonneg _ he1.le
      have : (2 * w + 1 : ℚ) ≤ k := by
        have : 2 * w + 1 ≤ k := by omega
        exact_mod_cast this
      nlinarith
  · rw [ite_F h4]
    have h4' : 3 * (w : ℚ) + 1 ≤ N := by
      have : 3 * w + 1 ≤ N := by omega
      exact_mod_cast this
    split_ifs with h5 h6
    · apply div_nonneg _ he2.le
      apply mul_nonneg hq
      rw [hd]; linarith
    · apply div_nonneg _ (mul_pos he1 he2).le
      have : (2 * w + 1 : ℚ) ≤ k := by
        have : 2 * w + 1 ≤ k := by omega
        exact_mod_cast this
      apply mul_nonneg (mul_nonneg hq hS.le)
      unfold S; linarith
    · apply div_nonneg _ he2.le
      have hk' : (N : ℚ) - w + 1 ≤ k := by
        have : N - w + 1 ≤ k := by omega
        have h' : ((N - w + 1 : ℕ) : ℚ) ≤ k := by exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_sub (by omega)] at h'
        push_cast at h'; linarith
      nlinarith

/-! ### The key inequality, by clearing denominators -/

/-- The numerator of `A' - pS/((N-w)(S-3))` after clearing denominators, with `e` the denominator
of `α/q` (`e = 3w - d` or `e = 2d + 3`). -/
def Pol (w d e : ℚ) : ℚ :=
  let N := d + 2 * w + 1
  let S := N + w + 2
  let e1 := 3 * w - d
  let D0 := d ^ 3 + 3 * w * d ^ 2 + 10 * w ^ 2 * d + 12 * w ^ 3 + d ^ 2 + 11 * w * d + 6 * w ^ 2
  let E := 6 * w ^ 2 - w * d + d ^ 2 + 3 * w + d
  e * (S - 3) * ((3 * w * D0 + (3 * w + 2) * N * d * e1) * (N - w) - 4 * d * E) -
    (d + w) * (N - w) * (S - 3) * N * d * e1 * S - e * (d + w) * N * d * E * S

lemma key_diff {w N : ℕ} {e : ℚ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w)
    (he : al w N (qv w N) = qv w N / e) (hepos : 0 < e) :
    A' w N (qv w N) - p w N (qv w N) * S w N / (((N : ℚ) - w) * (S w N - 3)) =
      Pol w (d w N) e / (3 * w * D0 w N * (d w N + w) * ((N : ℚ) - w) * (S w N - 3) * e) := by
  have he1 := (e1_pos hN2).ne'
  have hD0 := (D0_pos hN1 (by omega)).ne'
  have hwq : (2 : ℚ) ≤ w := by exact_mod_cast hw
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have h1 : (w : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h2 : (N : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h3 : (N : ℚ) - w ≠ 0 := by intro h; linarith
  have h4 : (N : ℚ) - w - 1 ≠ 0 := by intro h; linarith
  have h5 : d w N + w ≠ 0 := by unfold d; intro h; linarith
  have h6 : S w N - 3 ≠ 0 := by unfold S; intro h; linarith
  have h7 := hepos.ne'
  unfold A' A
  rw [he, eq_div_iff (by
    have : (0 : ℚ) < d w N + w := by unfold d; linarith
    have : (0 : ℚ) < (N : ℚ) - w := by linarith
    have : (0 : ℚ) < S w N - 3 := by unfold S; linarith
    have := D0_pos hN1 (by omega)
    positivity)]
  unfold p R qv
  field_simp
  unfold Pol D0 e1 S d
  ring

lemma pol_nonneg1 (a b : ℕ) :
    0 ≤ Pol ((a : ℚ) + b + 2) ((b : ℚ) + 1) (3 * ((a : ℚ) + b + 2) - (b + 1)) := by
  simp only [Pol]; ring_nf; positivity

lemma pol_nonneg2 (c t : ℕ) :
    0 ≤ Pol (((c : ℚ) + t + 1) / 2) (((c : ℚ) + t + 1) / 2 + c)
      (2 * (((c : ℚ) + t + 1) / 2 + c) + 3) := by
  simp only [Pol]; ring_nf; positivity

/-- The key inequality holds for every `w ≥ 2` and `2w + 2 ≤ N ≤ 5w`. -/
theorem keyIneq {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) : KeyIneq w N := by
  unfold KeyIneq
  rw [← sub_nonneg]
  have hwq : (2 : ℚ) ≤ w := by exact_mod_cast hw
  have hNq : 2 * (w : ℚ) + 2 ≤ N := by exact_mod_cast hN1
  have hden : ∀ e : ℚ, 0 < e →
      0 < 3 * w * D0 w N * (d w N + w) * ((N : ℚ) - w) * (S w N - 3) * e := by
    intro e he
    have : (0 : ℚ) < d w N + w := by unfold d; linarith
    have : (0 : ℚ) < (N : ℚ) - w := by linarith
    have : (0 : ℚ) < S w N - 3 := by unfold S; linarith
    have := D0_pos hN1 (by omega)
    positivity
  by_cases h : N < 3 * w + 1
  · have he : al w N (qv w N) = qv w N / e1 w N := by unfold al; rw [ite_T h]
    rw [key_diff hw hN1 hN2 he (e1_pos hN2)]
    apply div_nonneg _ (hden _ (e1_pos hN2)).le
    obtain ⟨a, ha⟩ : ∃ a, N + a = 3 * w := ⟨3 * w - N, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = 2 * w + 2 + b := ⟨N - 2 * w - 2, by omega⟩
    have hw' : (w : ℚ) = a + b + 2 := by
      have : w = a + b + 2 := by omega
      rw [this]; push_cast; ring
    have hd : d w N = b + 1 := by unfold d; rw [hb]; push_cast; ring
    have he1 : e1 w N = 3 * ((a : ℚ) + b + 2) - (b + 1) := by unfold e1; rw [hd, hw']
    rw [he1, hd, hw']
    exact pol_nonneg1 a b
  · have he : al w N (qv w N) = qv w N / e2 w N := by unfold al; rw [ite_F h]
    rw [key_diff hw hN1 hN2 he (e2_pos hN1)]
    apply div_nonneg _ (hden _ (e2_pos hN1)).le
    obtain ⟨c, hc⟩ : ∃ c, N = 3 * w + 1 + c := ⟨N - 3 * w - 1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, N + t = 5 * w := ⟨5 * w - N, by omega⟩
    have hw' : (w : ℚ) = ((c : ℚ) + t + 1) / 2 := by
      have : 2 * w = c + t + 1 := by omega
      have h' : (2 : ℚ) * w = c + t + 1 := by exact_mod_cast this
      linarith
    have hd : d w N = ((c : ℚ) + t + 1) / 2 + c := by
      unfold d; rw [hc]; push_cast; rw [hw']; ring
    have he2 : e2 w N = 2 * (((c : ℚ) + t + 1) / 2 + c) + 3 := by unfold e2; rw [hd]
    rw [he2, hd, hw']
    exact pol_nonneg2 c t

/-! ### The configuration and its intervals -/

/-- The starting configuration for `2w + 2 ≤ N ≤ 5w`. -/
noncomputable def seedConfig (w N : ℕ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    Config w N where
  β := beta w N (qv w N)
  T := T w N (qv w N)
  β_nonneg := fun j => by
    unfold beta
    have hq := qv_nonneg (by omega) hN1 hN2
    have := mul_nonneg hq (R_nonneg hN1 hN2)
    have := rho_nonneg w N j
    unfold p; positivity
  β_lo := fun _ hj => beta_lo _ hj
  β_hi := fun _ hj => beta_hi _ (by omega) hj
  T_nonneg := fun t ht => by
    obtain ⟨x, y, h1, h2, _, _, rfl⟩ := T_mem ht
    exact u_nonneg hw hN1 hN2 (keyIneq hw hN1 hN2) h1 h2
  T_range := T_range _
  T_sum := T_sum _
  marg := fun _ hk1 hk2 => marg _ hw hN1 hN2 (moment hw hN1 hN2) hk1 hk2

lemma seed_β (w N : ℕ) (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    (seedConfig w N hw hN1 hN2).β = beta w N (qv w N) := rfl

/-- Lemmas 25 and 26 give the superadditivity of `Γ` for the starting configuration. -/
theorem seed_sup {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    SupA (2 * N - 1) (Gam N (seedConfig w N hw hN1 hN2).β) := by
  rw [seed_β]
  have hq := qv_nonneg (by omega) hN1 hN2
  have hp : 0 ≤ p w N (qv w N) := mul_nonneg hq (R_nonneg hN1 hN2)
  have h1 := (sup_ind (N := N) (u := w + 1) (v := N - 1) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, by omega⟩)).smul hp
  have h2 := (sup_rho (w := w) hN1).smul hq
  refine (h1.add h2).congr fun s => ?_
  unfold beta
  rw [Gam_add, Gam_smul, Gam_smul]

/-- `∑_{i < L} 1_{[a, a+i]}(j)`. -/
lemma sum_ind_ramp (a L j : ℕ) :
    ∑ i ∈ range L, ind a (a + i) j = if a ≤ j ∧ j < a + L then a + L - j else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]; unfold ind; split_ifs <;> omega

/-- The ramp as a list of intervals. -/
def rampL (q : ℚ) (a n : ℕ) : List (ℚ × ℕ × ℕ) := (List.range n).map fun i => (q, a, a + i)

lemma combL_rampL (q : ℚ) (a n j : ℕ) :
    combL (rampL q a n) j = q * ((∑ i ∈ range n, ind a (a + i) j : ℕ) : ℚ) := by
  induction n with
  | zero => simp [rampL, combL]
  | succ n ih =>
    rw [rampL, List.range_succ, List.map_append, ← rampL, combL_append, ih, sum_range_succ]
    simp [combL]; ring

/-- The intervals of the shifted pair weights of the starting configuration. -/
noncomputable def seedL (w N : ℕ) : List (ℚ × ℕ × ℕ) :=
  (p w N (qv w N), 3 * w + 1, N + 2 * w - 1) :: rampL (qv w N) (3 * w + 1) (N - 2 * w - 1)

lemma seedL_good {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    GoodList (N + 3 * w) (seedL w N) := by
  have hq := qv_nonneg (by omega) hN1 hN2
  have hp : 0 ≤ p w N (qv w N) := mul_nonneg hq (R_nonneg hN1 hN2)
  intro e he
  simp only [seedL, rampL, List.mem_cons, List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨i, hi, rfl⟩
  · refine ⟨hp, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> (try unfold Good) <;> omega
  · refine ⟨hq, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> (try unfold Good) <;> omega

lemma seed_shift {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) (j : ℕ) :
    shiftB w (seedConfig w N hw hN1 hN2).β j = combL (seedL w N) j := by
  rw [seed_β, seedL, show ∀ x L, combL (x :: L) j = combL [x] j + combL L j from
    fun x L => combL_append [x] L j, combL_rampL, sum_ind_ramp]
  simp only [combL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold shiftB beta rho rhoN
  simp only [ind_eq]
  by_cases h : 2 * w ≤ j
  · rw [ite_T h]
    by_cases h2 : w + 1 ≤ j - 2 * w ∧ j - 2 * w ≤ N - w
    · rw [ite_T h2]
      by_cases h3 : 3 * w + 1 ≤ j ∧ j < 3 * w + 1 + (N - 2 * w - 1)
      · rw [ite_T h3]
        push_cast [show N - w - (j - 2 * w) = 3 * w + 1 + (N - 2 * w - 1) - j by omega]
        split_ifs <;> first | (exfalso; omega) | ring
      · rw [ite_F h3, show N - w - (j - 2 * w) = 0 by omega]
        split_ifs <;> first | (exfalso; omega) | simp
    · rw [ite_F h2]
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [ite_F h, ite_F (by omega), ite_F (by omega)]; simp

/-! ### The exact check of the paper for `w ≤ 6`

The proof of Proposition 29(b) in the paper bounds `u` for `w ≥ 7` and checks `u ≥ 0` in exact
arithmetic for `w ≤ 6`.  `keyIneq` above covers every `w ≥ 2`; the finite check is reproduced
here independently, as a computation in the kernel. -/

/-- `u_k ≥ 0` for `2 ≤ w ≤ 6`, `2w + 2 ≤ N ≤ 5w`, `1 ≤ k ≤ N`, as a Boolean. -/
def seedCheck : Bool :=
  (List.range 5).all fun i =>
    (List.range (3 * (i + 2) - 1)).all fun j =>
      (List.range (2 * (i + 2) + 2 + j)).all fun k =>
        decide (0 ≤ u (i + 2) (2 * (i + 2) + 2 + j) (qv (i + 2) (2 * (i + 2) + 2 + j)) (k + 1))

theorem seedCheck_ok : seedCheck = true := by decide +kernel

/-- The exact check of Proposition 29(b) for `w ≤ 6`. -/
theorem u_nonneg_small {w N k : ℕ} (hw : 2 ≤ w) (hw6 : w ≤ 6) (hN1 : 2 * w + 2 ≤ N)
    (hN2 : N ≤ 5 * w) (hk1 : 1 ≤ k) (hk2 : k ≤ N) : 0 ≤ u w N (qv w N) k := by
  have h := seedCheck_ok
  simp only [seedCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h (w - 2) (by omega) (N - 2 * w - 2) (by omega) (k - 1) (by omega)
  rwa [show w - 2 + 2 = w by omega, show 2 * w + 2 + (N - 2 * w - 2) = N by omega,
    show k - 1 + 1 = k by omega] at this

end Seed

end Blotto
