import Blotto.LowerTriangle

/-!
# Item B4, part 5: Theorem 7 when `s = ℓ = 1` and `K ≥ 3` (Section 7.5)

Here `d = 2`, `B = 2j + 1` with `j ≥ 2` (written `j = k + 2`), and B plays `η'`: `(B, 0^{K-1})`
with probability `(j+2)/W`, `(2m+1, 2j-2m, 0^{K-2})` with probability `θ_m/W` for `1 ≤ m ≤ j-1`,
and `(2⌈j/2⌉, 2⌊j/2⌋, 1, 0^{K-3})` with probability `1/W`, `W = (j+1)(j+2)/2`.  The proof goes
through the increments `e(t) - e(t+1) = ρ(t) + ρ(t+1)` and the marginals (17), and gives
`W y(c) = (j+2)c - φ(c)`.
-/

namespace Blotto

open Finset

variable {K : ℕ}

/-! ### Increments of `e` and finitely listed strategies -/

lemma sign_succ_sub (t b : ℕ) :
    (Int.sign (((t + 1 : ℕ) : ℤ) - b) : ℚ) - Int.sign ((t : ℤ) - b) =
      (if b = t then 1 else 0) + (if b = t + 1 then 1 else 0) := by
  rw [sign_eq, sign_eq]
  split_ifs <;> push_cast <;> norm_num <;> omega

/-- By (6), `e_η(t) - e_η(t+1) = ρ_η(t) + ρ_η(t+1)`. -/
theorem Mixed.e_sub_succ {B : ℕ} (η : Mixed K B) (t : ℕ) :
    η.e t - η.e (t + 1) = η.ρ t + η.ρ (t + 1) := by
  unfold Mixed.e Mixed.ρ
  rw [sub_sub_sub_cancel_left, ← List.sum_map_add, ← sum_map_sub']
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [← mul_sub, ← mul_add, ← sum_sub_distrib]
  congr 1
  simp only [card_filter]
  push_cast
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => sign_succ_sub t (q.1 l)

/-- `e_η(B + 1) = 0`. -/
theorem Mixed.e_top {B : ℕ} (η : Mixed K B) : η.e (B + 1) = 0 := by
  unfold Mixed.e
  rw [wavg_one_sub _ η.total (fun b l => (Int.sign (((B + 1 : ℕ) : ℤ) - b l) : ℚ))]
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [sum_eq_zero fun l _ => ?_, mul_zero]
  have := le_of_isAlloc (η.alloc q hq) l
  rw [Int.sign_eq_one_of_pos (by omega)]; norm_num

/-- The mixed strategy playing the partitions of a list with weights `w/W`. -/
def Mixed.ofList (K B : ℕ) (L : List ((Fin K → ℕ) × ℕ)) (W : ℕ) (halloc : ∀ p ∈ L, IsAlloc B p.1)
    (hW : (L.map Prod.snd).sum = W) (hW0 : 0 < W) : Mixed K B where
  supp := L.map fun p => (p.1, (p.2 : ℚ) / W)
  alloc := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    exact halloc p' hp'
  nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨p', _, rfl⟩ := hp
    positivity
  total := by
    rw [List.map_map]
    have hW' : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
    have h : ((L.map Prod.snd).sum : ℚ) = W := by exact_mod_cast hW
    push_cast [Nat.cast_list_sum, List.map_map] at h
    have e : L.map (Prod.snd ∘ fun p => (p.1, (p.2 : ℚ) / W)) =
        L.map fun p => ((Nat.cast ∘ Prod.snd) p : ℚ) * (W : ℚ)⁻¹ :=
      List.map_congr_left fun p _ => by simp [div_eq_mul_inv]
    rw [e, List.sum_map_mul_right, h, mul_inv_cancel₀ hW']

lemma Mixed.ρ_ofList {B : ℕ} {L : List ((Fin K → ℕ) × ℕ)} {W : ℕ}
    {halloc : ∀ p ∈ L, IsAlloc B p.1} {hW : (L.map Prod.snd).sum = W} {hW0 : 0 < W} (v : ℕ) :
    (Mixed.ofList K B L W halloc hW hW0).ρ v * W =
      (((L.map fun p => p.2 * (univ.filter fun l => p.1 l = v).card).sum : ℕ) : ℚ) := by
  have : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
  unfold Mixed.ρ Mixed.ofList
  rw [List.map_map, ← List.sum_map_mul_right]
  push_cast [Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  field_simp
  push_cast; ring

/-! ### The strategy `η'` -/

/-- The partition `(x, y, z, 0ⁿ)`. -/
def part3 (n x y z : ℕ) : Fin (n + 3) → ℕ := Fin.cons x (Fin.cons y (Fin.cons z fun _ => 0))

lemma sum_part3 {M : Type*} [AddCommMonoid M] (n x y z : ℕ) (F : ℕ → M) :
    ∑ k, F (part3 n x y z k) = F x + F y + F z + n • F 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [part3, Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin]
  abel

lemma sum_part3_id (n x y z : ℕ) : ∑ k, part3 n x y z k = x + y + z := by
  have := sum_part3 n x y z id
  simpa using this

lemma card_part3 (n x y z : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (univ.filter fun l => part3 n x y z l = v).card =
      (if x = v then 1 else 0) + (if y = v then 1 else 0) + (if z = v then 1 else 0) := by
  rw [card_filter, sum_part3 n x y z (fun u => if u = v then 1 else 0)]
  simp [show (0 : ℕ) ≠ v by omega]

/-- `θ_m = max(m, 1) + [2m > j] + [2m > j+1]`, extended to `0 ≤ m ≤ j` as in Section 7.5. -/
def theta (j m : ℕ) : ℕ := max m 1 + (if j < 2 * m then 1 else 0) + (if j + 1 < 2 * m then 1 else 0)

/-- `φ(c) = min(⌊(c-1)/2⌋, j-1) + [c > 2⌈j/2⌉] + [c > 2⌊j/2⌋]`. -/
def phiP (j c : ℕ) : ℕ :=
  min ((c - 1) / 2) (j - 1) + (if 2 * ((j + 1) / 2) < c then 1 else 0) +
    (if 2 * (j / 2) < c then 1 else 0)

/-- The list of `η'` with weights doubled (total `(j+1)(j+2)`), `j = k + 2`. -/
def listQ (n k : ℕ) : List ((Fin (n + 3) → ℕ) × ℕ) :=
  (part3 n (2 * (k + 2) + 1) 0 0, 2 * (k + 4)) ::
    ((List.range (k + 1)).map fun i =>
      (part3 n (2 * i + 3) (2 * (k + 2) - 2 * (i + 1)) 0, 2 * theta (k + 2) (i + 1))) ++
    [(part3 n (2 * ((k + 3) / 2)) (2 * ((k + 2) / 2)) 1, 2)]

lemma sum_theta {k x : ℕ} (hx : x ≤ k + 1) :
    2 * ∑ i ∈ range x, theta (k + 2) (i + 1) =
      x * (x + 1) + 2 * (x - min x ((k + 2) / 2)) + 2 * (x - min x ((k + 3) / 2)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, mul_add, ih (by omega)]
    have : (x + 1) * (x + 1 + 1) = x * (x + 1) + 2 * (x + 1) := by ring
    rw [this]; unfold theta; split_ifs <;> omega

lemma listQ_total (n k : ℕ) : ((listQ n k).map Prod.snd).sum = Wt (k + 2) := by
  simp only [listQ, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
    List.map_nil, List.sum_nil, Function.comp_def, list_range_sum]
  rw [← mul_sum]
  have h := sum_theta (k := k) (x := k + 1) le_rfl
  rw [show k + 1 + 1 = k + 2 by ring] at h
  have : Wt (k + 2) = (k + 1) * (k + 2) + 4 * k + 10 := by unfold Wt; ring
  rw [this]
  omega

lemma listQ_alloc (n k : ℕ) : ∀ p ∈ listQ n k, IsAlloc (Bv 1 (k + 2) 1) p.1 := by
  intro p hp
  simp only [listQ, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hp
  unfold IsAlloc Bv
  rcases hp with (rfl | ⟨i, hi, rfl⟩) | rfl | hp
  rotate_left 3
  · simp at hp
  all_goals
    dsimp only
    rw [sum_part3_id, show (k + 2) * (1 + 1) + 1 = 2 * (k + 2) + 1 by ring]
  all_goals omega

/-- The strategy `η'` of B. -/
def etaQ (n k : ℕ) : Mixed (n + 3) (Bv 1 (k + 2) 1) :=
  Mixed.ofList (n + 3) (Bv 1 (k + 2) 1) (listQ n k) (Wt (k + 2)) (listQ_alloc n k)
    (listQ_total n k) (by positivity)

lemma pick_odd (f : ℕ → ℕ) (N v : ℕ) :
    ∑ i ∈ range N, f i * (if 2 * i + 3 = v then 1 else 0) =
      if v % 2 = 1 ∧ 3 ≤ v ∧ v < 2 * N + 3 then f ((v - 3) / 2) else 0 := by
  split_ifs with h
  · rw [sum_eq_single ((v - 3) / 2)]
    · simp only [show 2 * ((v - 3) / 2) + 3 = v by omega, ↓reduceIte, mul_one]
    · intro i _ hi; simp only [show 2 * i + 3 ≠ v by omega, ↓reduceIte, mul_zero]
    · intro hi; simp only [mem_range] at hi; omega
  · exact sum_eq_zero fun i hi => by
      simp only [mem_range] at hi; simp only [show 2 * i + 3 ≠ v by omega, ↓reduceIte, mul_zero]

lemma pick_even (f : ℕ → ℕ) {M N : ℕ} (hM : M = N + 1) (v : ℕ) :
    ∑ i ∈ range N, f i * (if 2 * M - 2 * (i + 1) = v then 1 else 0) =
      if v % 2 = 0 ∧ 2 ≤ v ∧ v ≤ 2 * N then f (N - v / 2) else 0 := by
  subst hM
  split_ifs with h
  · rw [sum_eq_single (N - v / 2)]
    · simp only [show 2 * (N + 1) - 2 * (N - v / 2 + 1) = v by omega, ↓reduceIte, mul_one]
    · intro i hi hi'; simp only [mem_range] at hi
      simp only [show 2 * (N + 1) - 2 * (i + 1) ≠ v by omega, ↓reduceIte, mul_zero]
    · intro hi; simp only [mem_range] at hi; omega
  · exact sum_eq_zero fun i hi => by
      simp only [mem_range] at hi
      simp only [show 2 * (N + 1) - 2 * (i + 1) ≠ v by omega, ↓reduceIte, mul_zero]

/-- The marginals (17), doubled: `2Wρ(2m+1) = 2θ_m` and `2Wρ(2n) = 2(j+2-θ_n)`, and
`ρ(B+1) = 0`. -/
def rhoC (j v : ℕ) : ℕ :=
  if v = 2 * j + 2 then 0 else if v % 2 = 1 then 2 * theta j ((v - 1) / 2)
  else 2 * (j + 2 - theta j (v / 2))

set_option maxHeartbeats 2000000 in
-- the case analysis below is closed by `omega` in each branch
lemma listQ_count {n k v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * (k + 2) + 2) :
    ((listQ n k).map fun p => p.2 * (univ.filter fun l => p.1 l = v).card).sum =
      rhoC (k + 2) v := by
  simp only [listQ, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
    List.map_nil, List.sum_nil, Function.comp_def, list_range_sum, card_part3 _ _ _ _ hv]
  have e : ∀ i, 2 * theta (k + 2) (i + 1) *
      ((if 2 * i + 3 = v then 1 else 0) + (if 2 * (k + 2) - 2 * (i + 1) = v then 1 else 0) +
        (if (0 : ℕ) = v then 1 else 0)) =
      2 * theta (k + 2) (i + 1) * (if 2 * i + 3 = v then 1 else 0) +
        2 * theta (k + 2) (i + 1) * (if 2 * (k + 2) - 2 * (i + 1) = v then 1 else 0) := by
    intro i; simp only [show (0 : ℕ) ≠ v by omega, ↓reduceIte, add_zero]; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, pick_odd, pick_even _ (N := k + 1) rfl]
  rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩ <;>
    simp (disch := omega) only [ite_T, ite_F, rhoC, theta, mul_zero, zero_add, add_zero] <;>
    split_ifs <;> omega

lemma etaQ_ρ {n k v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * (k + 2) + 2) :
    (etaQ n k).ρ v * (Wt (k + 2) : ℚ) = (rhoC (k + 2) v : ℚ) := by
  rw [etaQ, Mixed.ρ_ofList, listQ_count hv hv']

lemma rhoC_odd (j m : ℕ) : rhoC j (2 * m + 1) = 2 * theta j m := by
  unfold rhoC
  rw [ite_F (by omega), ite_T (by omega), show (2 * m + 1 - 1) / 2 = m by omega]

lemma rhoC_even (j m : ℕ) :
    rhoC j (2 * m) = if m = j + 1 then 0 else 2 * (j + 2 - theta j m) := by
  unfold rhoC
  by_cases h : m = j + 1
  · rw [ite_T (by omega), ite_T h]
  · rw [ite_F (by omega), ite_F (by omega), ite_F h, show 2 * m / 2 = m by omega]

lemma theta_pos {j m : ℕ} (hm : 1 ≤ m) :
    theta j m = m + (if j < 2 * m then 1 else 0) + (if j + 1 < 2 * m then 1 else 0) := by
  unfold theta; rw [max_eq_left hm]

lemma phiP_even (h c : ℕ) :
    phiP (2 * h) c = min ((c - 1) / 2) (2 * h - 1) + 2 * (if 2 * h < c then 1 else 0) := by
  unfold phiP
  rw [show (2 * h + 1) / 2 = h by omega, show 2 * h / 2 = h by omega]; ring

lemma phiP_odd (h c : ℕ) :
    phiP (2 * h + 1) c = min ((c - 1) / 2) (2 * h) +
      (if 2 * h + 2 < c then 1 else 0) + (if 2 * h < c then 1 else 0) := by
  unfold phiP
  rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega, show (2 * h + 1) / 2 = h by omega,
    show 2 * h + 1 - 1 = 2 * h by omega, show 2 * (h + 1) = 2 * h + 2 by ring]

/-- Decide every bracket by comparing `p` with `h`, `h + 1`, `h + 2` and `0`, then `omega`. -/
macro "bracket_omega" p:term "," h:term : tactic => `(tactic|
  (rcases Nat.lt_or_ge $p $h with _ | _ <;> rcases Nat.lt_or_ge $p ($h + 1) with _ | _ <;>
    rcases Nat.lt_or_ge $p ($h + 2) with _ | _ <;> rcases Nat.eq_zero_or_pos $p with _ | _ <;>
    first | omega | (simp (disch := omega) only [ite_T, ite_F]; omega)))

lemma rhoC_stepJ {j c : ℕ} (hj : 2 ≤ j) (hc : c ≤ 2 * j) :
    rhoC j (2 * j + 2 - (c + 1)) + rhoC j (2 * j + 2 - c) +
      2 * phiP j (c + 1) = 2 * (j + 2) + 2 * phiP j c := by
  rcases Nat.even_or_odd' c with ⟨p, rfl | rfl⟩
  · rw [show 2 * j + 2 - (2 * p + 1) = 2 * (j - p) + 1 by omega,
      show 2 * j + 2 - 2 * p = 2 * (j + 1 - p) by omega, rhoC_odd, rhoC_even]
    rw [theta_pos (m := j + 1 - p) (by omega)]
    by_cases hp : p = j
    · subst hp; rw [Nat.sub_self]
      simp only [theta, max_eq_right (Nat.zero_le 1), Nat.mul_zero]
      obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' p
      · rw [phiP_even, phiP_even]; bracket_omega (2 * h), h
      · rw [phiP_odd, phiP_odd]; bracket_omega (2 * h + 1), h
    · rw [theta_pos (m := j - p) (by omega)]
      obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [phiP_even, phiP_even]; bracket_omega p, h
      · rw [phiP_odd, phiP_odd]; bracket_omega p, h
  · rw [show 2 * j + 2 - (2 * p + 1 + 1) = 2 * (j - p) by omega,
      show 2 * j + 2 - (2 * p + 1) = 2 * (j - p) + 1 by omega, rhoC_odd, rhoC_even]
    rw [theta_pos (m := j - p) (by omega)]
    obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [phiP_even, phiP_even]; bracket_omega p, h
    · rw [phiP_odd, phiP_odd]; bracket_omega p, h

lemma rhoC_step {k c : ℕ} (hc : c ≤ 2 * (k + 2)) :
    rhoC (k + 2) (2 * (k + 2) + 2 - (c + 1)) + rhoC (k + 2) (2 * (k + 2) + 2 - c) +
      2 * phiP (k + 2) (c + 1) = 2 * (k + 4) + 2 * phiP (k + 2) c := by
  have := rhoC_stepJ (j := k + 2) (by omega) hc
  rw [show k + 2 + 2 = k + 4 by ring] at this; exact this

/-- `W y(c) = (j+2)c - φ(c)` for `0 ≤ c ≤ B`, doubled, with `y(c) = e_{η'}(B + 1 - c)`. -/
lemma etaQ_y {n k c : ℕ} (hc : c ≤ 2 * (k + 2) + 1) :
    (etaQ n k).e (2 * (k + 2) + 2 - c) * (Wt (k + 2) : ℚ) + 2 * phiP (k + 2) c =
      2 * (k + 4) * c := by
  induction c with
  | zero =>
    rw [Nat.sub_zero, show 2 * (k + 2) + 2 = Bv 1 (k + 2) 1 + 1 by unfold Bv; ring,
      (etaQ n k).e_top]
    simp [phiP]
  | succ c ih =>
    have ih := ih (by omega)
    have hinc := (etaQ n k).e_sub_succ (2 * (k + 2) + 2 - (c + 1))
    rw [show 2 * (k + 2) + 2 - (c + 1) + 1 = 2 * (k + 2) + 2 - c by omega] at hinc
    have r₁ := etaQ_ρ (n := n) (k := k) (v := 2 * (k + 2) + 2 - (c + 1)) (by omega) (by omega)
    have r₂ := etaQ_ρ (n := n) (k := k) (v := 2 * (k + 2) + 2 - c) (by omega) (by omega)
    have key := congrArg (fun x : ℕ => (x : ℚ)) (rhoC_step (k := k) (c := c) (by omega))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at key
    simp only [Nat.cast_add, Nat.cast_one]
    have : (etaQ n k).e (2 * (k + 2) + 2 - (c + 1)) * (Wt (k + 2) : ℚ) =
        (etaQ n k).e (2 * (k + 2) + 2 - c) * (Wt (k + 2) : ℚ) +
          ((rhoC (k + 2) (2 * (k + 2) + 2 - (c + 1)) : ℚ) +
            rhoC (k + 2) (2 * (k + 2) + 2 - c)) := by
      rw [← r₁, ← r₂]
      linear_combination (Wt (k + 2) : ℚ) * hinc
    linarith

/-- `φ` is superadditive on `1 ≤ c₁, c₂` with `c₁ + c₂ ≤ 2j + 1`. -/
lemma phiP_sup {j c₁ c₂ : ℕ} (hj : 2 ≤ j) (h₁ : 1 ≤ c₁) (h₂ : 1 ≤ c₂) (hc : c₁ + c₂ ≤ 2 * j + 1) :
    phiP j c₁ + phiP j c₂ ≤ phiP j (c₁ + c₂) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [phiP_even, phiP_even, phiP_even]; split_ifs <;> omega
  · rw [phiP_odd, phiP_odd, phiP_odd]; split_ifs <;> omega

lemma etaQ_one (n k : ℕ) : (etaQ n k).e 1 = DT (k + 2) := by
  have := etaQ_y (n := n) (k := k) (c := 2 * (k + 2) + 1) le_rfl
  rw [show 2 * (k + 2) + 2 - (2 * (k + 2) + 1) = 1 by omega] at this
  have hφ : phiP (k + 2) (2 * (k + 2) + 1) = k + 3 := by
    obtain ⟨h, hk | hk⟩ := Nat.even_or_odd' (k + 2)
    · rw [hk, phiP_even]; split_ifs <;> omega
    · rw [hk, phiP_odd]; split_ifs <;> omega
  rw [hφ] at this
  apply eq_DT
  push_cast at this ⊢
  linarith

/-- Theorem 7 for `K ≥ 3` and `s = ℓ = 1`, `B ≥ 5` (`j ≥ 2`): `v(A, B, K) = 1 - D/K²` with
`D = 2j/(j+1) + 2(j+1)/(j+2)`; `ξ` is the strategy of Section 7.3 and `η'` that of Section 7.4. -/
theorem triangle_prime (n k : ℕ) :
    IsValue (Av (n + 1) 1 (k + 2) 1) (Bv 1 (k + 2) 1) (n + 3)
      (1 - DT (k + 2) / ((n + 3 : ℕ) : ℚ) ^ 2) := by
  have hW : (0 : ℚ) < (Wt (k + 2) : ℚ) := by unfold Wt; positivity
  have hBv : Bv 1 (k + 2) 1 = 2 * (k + 2) + 1 := by unfold Bv; ring
  refine merge_value (by omega) (ell_Av (n + 1) 1 (k + 2) 1) le_rfl (Bv_ge (by omega))
    (xiT (n + 1) 1 (k + 2)) (etaQ n k) (xiT_zero le_rfl)
    (fun t₁ t₂ _ _ ht => xiT_sup le_rfl t₁ t₂ ht) ?_ (xiT_B le_rfl) (etaQ_one n k)
  intro c₁ c₂ h₁ h₂ hc
  rw [hBv] at hc
  simp only [hBv, show 2 * (k + 2) + 1 + 1 = 2 * (k + 2) + 2 by ring]
  have e₁ := etaQ_y (n := n) (k := k) (c := c₁) (by omega)
  have e₂ := etaQ_y (n := n) (k := k) (c := c₂) (by omega)
  have e₃ := etaQ_y (n := n) (k := k) (c := c₁ + c₂) (by omega)
  have hs := phiP_sup (j := k + 2) (by omega) h₁ h₂ (by omega)
  refine (mul_le_mul_iff_of_pos_right hW).1 ?_
  have hs' : (phiP (k + 2) c₁ : ℚ) + phiP (k + 2) c₂ ≤ phiP (k + 2) (c₁ + c₂) := by
    exact_mod_cast hs
  rw [Nat.cast_add] at e₃
  rw [add_mul]
  linarith

end Blotto
