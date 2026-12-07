import Blotto.LowerBasic
import Blotto.Range

/-!
# Item B5a: Proposition 12, the strategies of the weaker player when `ℓ ≤ 0`

B plays mixtures of the partitions `(B - s, s, 0^{K-2})`.  For such a mixture with weights `w s / W`
the function `y_η(c) = e_η(B + 1 - c)` is computed through
`W y(c) = Y(c) = ∑ₛ wₛ (g(B+1-c, B-s) + g(B+1-c, s))`, whose increments are
`Y(c+1) - Y(c) = R(B+1-c) + R(B-c)` with `R(v) = W ρ(v)` (Lemma 5).
-/

namespace Blotto

open Finset

variable {K : ℕ}

/-! ### Upper bounds from deficits -/

/-- `v` is an upper bound for the value: some strategy of B concedes at most `v` against every
allocation of A. -/
def IsUpper (A B K : ℕ) (v : ℚ) : Prop :=
  ∃ η : Mixed K B, ∀ x : Fin K → ℕ, IsAlloc A x → η.loss x ≤ v

/-- The second half of Lemma 4: if `∑ₖ y_η(cₖ) ≥ D` whenever `cₖ ∈ [0, B+1]` and `∑ₖ cₖ ≥ C`,
then `v(A, B, K) ≤ 1 - D/K²` (with `η` played in random order). -/
theorem upper_of_deficits (hK : 0 < K) {A B : ℕ} {D : ℚ} (η : Mixed K B)
    (hη : ∀ c : Fin K → ℕ, (∀ k, c k ≤ B + 1) → CC A B K ≤ ∑ k, (c k : ℤ) →
      D ≤ ∑ k, η.y (c k)) :
    IsUpper A B K (1 - D / K ^ 2) := by
  refine ⟨η.shuffle, fun x hx => ?_⟩
  have hK2 : (0 : ℚ) < K ^ 2 := by positivity
  rw [Mixed.loss_shuffle hK, div_le_iff₀ hK2, Mixed.lloss_deficit]
  have := hη (fun k => B + 1 - x k) (fun k => by omega) (sum_deficit_ge x hx)
  have e : (1 - D / K ^ 2) * K ^ 2 = K ^ 2 - D := by field_simp
  rw [e]; linarith

/-! ### Mixtures of two-part partitions -/

/-- `Y(c) = ∑ᵢ wᵢ (g(B+1-c, xᵢ) + g(B+1-c, yᵢ))`. -/
def Ysum (B N : ℕ) (x y w : ℕ → ℕ) (c : ℕ) : ℕ :=
  ∑ i ∈ range N, w i * (gN (B + 1 - c) (x i) + gN (B + 1 - c) (y i))

/-- `R(v) = ∑ᵢ wᵢ ([xᵢ = v] + [yᵢ = v])`. -/
def Rsum (N : ℕ) (x y w : ℕ → ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ range N, w i * ((if x i = v then 1 else 0) + (if y i = v then 1 else 0))

lemma Ysum_zero {B N : ℕ} {x y w : ℕ → ℕ} (hx : ∀ i < N, x i ≤ B) (hy : ∀ i < N, y i ≤ B) :
    Ysum B N x y w 0 = 0 :=
  sum_eq_zero fun i hi => by
    simp only [mem_range] at hi
    rw [Nat.sub_zero, gN_eq_zero (by have := hx i hi; omega),
      gN_eq_zero (by have := hy i hi; omega)]
    simp

lemma gN_pred {B c v : ℕ} (hc : c + 1 ≤ B + 1) :
    gN (B + 1 - (c + 1)) v =
      gN (B + 1 - c) v + ((if v = B + 1 - c then 1 else 0) + (if v = B - c then 1 else 0)) := by
  unfold gN; split_ifs <;> omega

lemma Ysum_succ {B N : ℕ} {x y w : ℕ → ℕ} {c : ℕ} (hc : c + 1 ≤ B + 1) :
    Ysum B N x y w (c + 1) =
      Ysum B N x y w c + Rsum N x y w (B + 1 - c) + Rsum N x y w (B - c) := by
  unfold Ysum Rsum
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [gN_pred hc, gN_pred hc]; ring

/-- Picking one term of a sum. -/
lemma pick (w : ℕ → ℕ) (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (a : ℕ)
    (hP : ∀ i < N, P i ↔ Q ∧ i = a) :
    ∑ i ∈ range N, w i * (if P i then 1 else 0) = if Q ∧ a < N then w a else 0 := by
  split_ifs with h
  · rw [sum_eq_single a]
    · rw [ite_T ((hP a h.2).2 ⟨h.1, rfl⟩), mul_one]
    · intro i hi hia
      simp only [mem_range] at hi
      rw [ite_F (fun hp => hia ((hP i hi).1 hp).2), mul_zero]
    · intro ha; simp only [mem_range] at ha; exact absurd h.2 ha
  · refine sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    rw [ite_F, mul_zero]
    intro hp
    obtain ⟨hq, rfl⟩ := (hP i hi).1 hp
    exact h ⟨hq, hi⟩

/-- `W y(c) = Y(c)` for `c ≤ B`. -/
lemma Mixed.y_of2 {m N B : ℕ} {x y w : ℕ → ℕ} {W : ℕ} {halloc : ∀ i < N, x i + y i + m * 0 = B}
    {hW : ∑ i ∈ range N, w i = W} {hW0 : 0 < W} {c : ℕ} (hc : c ≤ B) :
    (Mixed.of2 m N 0 B x y w W halloc hW hW0).y c * W = (Ysum B N x y w c : ℚ) := by
  have e := (Mixed.of2 m N 0 B x y w W halloc hW hW0).e_eq_y (B + 1 - c)
  rw [show B + 1 - (B + 1 - c) = c by omega] at e
  rw [← e, Mixed.e_of2, Ysum]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [gN_eq_zero (show 0 < B + 1 - c by omega)]
  simp

/-- `y(B + 1) ≥ K + 1` when every partition has a positive part. -/
lemma Mixed.y_top_of2 {m N B : ℕ} {x y w : ℕ → ℕ} {W : ℕ} {halloc : ∀ i < N, x i + y i + m * 0 = B}
    {hW : ∑ i ∈ range N, w i = W} {hW0 : 0 < W} (hpos : ∀ i < N, 1 ≤ x i ∨ 1 ≤ y i) :
    ((m + 3 : ℕ) : ℚ) ≤ (Mixed.of2 m N 0 B x y w W halloc hW hW0).y (B + 1) := by
  have hW' : (0 : ℚ) < W := by exact_mod_cast hW0
  have e := (Mixed.of2 m N 0 B x y w W halloc hW hW0).e_eq_y 0
  rw [Nat.sub_zero] at e
  rw [← e, ← mul_le_mul_iff_of_pos_right hW', Mixed.e_of2]
  have h : ∀ i ∈ range N, ((w i * (m + 3) : ℕ) : ℚ) ≤
      (w i : ℚ) * (gN 0 (x i) + gN 0 (y i) + m * gN 0 0) := by
    intro i hi
    simp only [mem_range] at hi
    have : m + 3 ≤ gN 0 (x i) + gN 0 (y i) + m * gN 0 0 := by
      have := hpos i hi
      unfold gN; split_ifs <;> omega
    have := Nat.mul_le_mul_left (w i) this
    exact_mod_cast this
  calc ((m + 3 : ℕ) : ℚ) * W = ((∑ i ∈ range N, w i * (m + 3) : ℕ) : ℚ) := by
        rw [← sum_mul, hW]; push_cast; ring
    _ ≤ _ := by push_cast at h ⊢; exact sum_le_sum h

/-- Sums in pairs. -/
lemma sum_pairs (w : ℕ → ℕ) (P q : ℕ) (h : ∀ i < q, w (2 * i) + w (2 * i + 1) = P) :
    ∑ s ∈ range (2 * q), w s = P * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih fun i hi => h i (by omega), add_assoc, h q (by omega)]
    ring

/-! ### The strategy `η_E` for even `B = 2n` -/

/-- `η_E`: `(B - 2i, 2i, 0^{K-2})` with probability `1/(n+1)`, `0 ≤ i ≤ n`, `B = 2n`. -/
def etaE (m n : ℕ) : Mixed (m + 2) (2 * n) :=
  Mixed.of2 m (n + 1) 0 (2 * n) (fun i => 2 * n - 2 * i) (fun i => 2 * i) (fun _ => 1) (n + 1)
    (fun i hi => by omega) (by simp) (by omega)

lemma etaE_R (n v : ℕ) :
    Rsum (n + 1) (fun i => 2 * n - 2 * i) (fun i => 2 * i) (fun _ => 1) v =
      if v % 2 = 0 ∧ v ≤ 2 * n then 2 else 0 := by
  unfold Rsum
  simp only [mul_add, sum_add_distrib]
  rw [pick _ _ (fun i => 2 * n - 2 * i = v) (v % 2 = 0 ∧ v ≤ 2 * n) ((2 * n - v) / 2)
      (fun i hi => by omega),
    pick _ _ (fun i => 2 * i = v) (v % 2 = 0 ∧ v ≤ 2 * n) (v / 2) (fun i hi => by omega)]
  split_ifs <;> omega

lemma etaE_Y (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n) :
    Ysum (2 * n) (n + 1) (fun i => 2 * n - 2 * i) (fun i => 2 * i) (fun _ => 1) c = 2 * c := by
  induction c with
  | zero => exact Ysum_zero (fun i _ => by omega) (fun i hi => by omega)
  | succ c ih =>
    rw [Ysum_succ (by omega), ih (by omega), etaE_R, etaE_R]
    split_ifs <;> omega

/-- `y_E(c) ≥ 4c/(B+2)` on `[0, B+1]`, with equality on `[0, B]`. -/
lemma etaE_y (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) {c : ℕ} (hc : c ≤ 2 * n + 1) :
    4 * (c : ℚ) / (2 * n + 2) ≤ (etaE m n).y c := by
  have h2 : (0 : ℚ) < 2 * n + 2 := by positivity
  rcases Nat.lt_or_ge c (2 * n + 1) with h | h
  · have e := Mixed.y_of2 (m := m) (N := n + 1) (B := 2 * n) (x := fun i => 2 * n - 2 * i)
      (y := fun i => 2 * i) (w := fun _ => 1) (W := n + 1) (halloc := fun i hi => by omega)
      (hW := by simp) (hW0 := by omega) (show c ≤ 2 * n by omega)
    rw [etaE_Y n (by omega)] at e
    have hn1 : (0 : ℚ) < n + 1 := by positivity
    rw [div_le_iff₀ h2]
    unfold etaE
    push_cast at e
    nlinarith
  · obtain rfl : c = 2 * n + 1 := by omega
    have t := Mixed.y_top_of2 (m := m) (N := n + 1) (B := 2 * n) (x := fun i => 2 * n - 2 * i)
      (y := fun i => 2 * i) (w := fun _ => 1) (W := n + 1) (halloc := fun i hi => by omega)
      (hW := by simp) (hW0 := by omega) (fun i hi => by omega)
    unfold etaE
    have : (4 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ m + 3)
    rw [div_le_iff₀ h2]
    have := mul_le_mul_of_nonneg_right (le_trans this t) h2.le
    push_cast at this ⊢
    linarith

/-! ### The strategies for odd `B = 2n + 1` -/

/-- The weights of `η_low`, times `n(n+1)`. -/
def wLow (n s : ℕ) : ℕ := if s % 2 = 0 then 2 * n - s else s - 1

/-- The weights of `η_up`, times `(n+1)(n+2)`. -/
def wUp (n s : ℕ) : ℕ := if s % 2 = 0 then 2 * n + 2 - s else s + 1

/-- The weights of `η_GL`, times `2(n+1)²`. -/
def wGL (n s : ℕ) : ℕ := wLow n s + wUp n s

/-- The parts `(B - s, s)`, `0 ≤ s ≤ n`. -/
abbrev xO (n : ℕ) : ℕ → ℕ := fun s => 2 * n + 1 - s

lemma odd_R (n : ℕ) (w : ℕ → ℕ) (v : ℕ) :
    Rsum (n + 1) (xO n) (fun s => s) w v =
      (if n + 1 ≤ v ∧ v ≤ 2 * n + 1 then w (2 * n + 1 - v) else 0) +
        (if v ≤ n then w v else 0) := by
  unfold Rsum
  simp only [mul_add, sum_add_distrib]
  rw [pick _ _ (fun i => xO n i = v) (n + 1 ≤ v ∧ v ≤ 2 * n + 1) (2 * n + 1 - v)
      (fun i hi => by dsimp only [xO]; omega),
    pick _ _ (fun i => i = v) True v (fun i hi => by simp)]
  simp only [true_and]
  congr 1
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

lemma sum_odd (n : ℕ) (w : ℕ → ℕ) (P : ℕ) (h : ∀ i, 2 * i + 1 ≤ n → w (2 * i) + w (2 * i + 1) = P) :
    ∑ s ∈ range (n + 1), w s =
      if n % 2 = 1 then P * ((n + 1) / 2) else P * (n / 2) + w n := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [sum_range_succ, sum_pairs w P q (fun i hi => h i (by omega)), ite_F (by omega),
      show 2 * q / 2 = q by omega]
  · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring,
      sum_pairs w P (q + 1) (fun i hi => h i (by omega)),
      ite_T (by omega), show 2 * (q + 1) / 2 = q + 1 by omega]

lemma sum_wLow (n : ℕ) : ∑ s ∈ range (n + 1), wLow n s = n * (n + 1) := by
  rw [sum_odd n (wLow n) (2 * n) (fun i hi => by unfold wLow; split_ifs <;> omega)]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [ite_F (by omega), show 2 * q / 2 = q by omega]
    unfold wLow; rw [ite_T (by omega), show 2 * (2 * q) - 2 * q = 2 * q by omega]; ring
  · rw [ite_T (by omega), show (2 * q + 1 + 1) / 2 = q + 1 by omega]; ring

lemma sum_wUp (n : ℕ) : ∑ s ∈ range (n + 1), wUp n s = (n + 1) * (n + 2) := by
  rw [sum_odd n (wUp n) (2 * n + 4) (fun i hi => by unfold wUp; split_ifs <;> omega)]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [ite_F (by omega), show 2 * q / 2 = q by omega]
    unfold wUp; rw [ite_T (by omega), show 2 * (2 * q) + 2 - 2 * q = 2 * q + 2 by omega]; ring
  · rw [ite_T (by omega), show (2 * q + 1 + 1) / 2 = q + 1 by omega]; ring

lemma sum_wGL (n : ℕ) : ∑ s ∈ range (n + 1), wGL n s = 2 * (n + 1) ^ 2 := by
  unfold wGL; rw [sum_add_distrib, sum_wLow, sum_wUp]; ring

/-- The mixture of the partitions `(B - s, s, 0^{K-2})`, `0 ≤ s ≤ n`, with weights `w s / W`. -/
def etaOdd (m n : ℕ) (w : ℕ → ℕ) (W : ℕ) (hW : ∑ s ∈ range (n + 1), w s = W) (hW0 : 0 < W) :
    Mixed (m + 2) (2 * n + 1) :=
  Mixed.of2 m (n + 1) 0 (2 * n + 1) (xO n) (fun s => s) w W (fun i hi => by dsimp only [xO]; omega)
    hW hW0

/-- `η_low` (for `n ≥ 1`). -/
def etaLow (m n : ℕ) (hn : 1 ≤ n) : Mixed (m + 2) (2 * n + 1) :=
  etaOdd m n (wLow n) (n * (n + 1)) (sum_wLow n) (by positivity)

/-- `η_up`. -/
def etaUp (m n : ℕ) : Mixed (m + 2) (2 * n + 1) :=
  etaOdd m n (wUp n) ((n + 1) * (n + 2)) (sum_wUp n) (by positivity)

/-- `η_GL = n/(2(n+1)) η_low + (n+2)/(2(n+1)) η_up`, with weights `(wLow + wUp)/(2(n+1)²)`; for
`n = 0` it is `η_up`. -/
def etaGL (m n : ℕ) : Mixed (m + 2) (2 * n + 1) :=
  etaOdd m n (wGL n) (2 * (n + 1) ^ 2) (sum_wGL n) (by positivity)

lemma etaOdd_y {m n : ℕ} {w : ℕ → ℕ} {W : ℕ} {hW : ∑ s ∈ range (n + 1), w s = W} {hW0 : 0 < W}
    {c : ℕ} (hc : c ≤ 2 * n + 1) :
    (etaOdd m n w W hW hW0).y c * W = (Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) w c : ℚ) :=
  Mixed.y_of2 hc

lemma etaOdd_top {m n : ℕ} {w : ℕ → ℕ} {W : ℕ} {hW : ∑ s ∈ range (n + 1), w s = W} {hW0 : 0 < W} :
    ((m + 3 : ℕ) : ℚ) ≤ (etaOdd m n w W hW hW0).y (2 * n + 1 + 1) :=
  Mixed.y_top_of2 fun i hi => Or.inl (by dsimp only [xO]; omega)

/-- Decide the brackets of a step by the parity of `c` and its position relative to `n + 1`. -/
macro "step_omega" c:term "," n:term : tactic => `(tactic|
  (rcases Nat.even_or_odd' $c with ⟨_, rfl | rfl⟩ <;>
    rcases Nat.lt_trichotomy $c ($n + 1) with _ | _ | _ <;>
    first | omega | (simp (disch := omega) only [ite_T, ite_F]; omega)))

/-- Induction for the closed forms on `[1, B]`. -/
lemma odd_Y_ind (n : ℕ) (w : ℕ → ℕ) (F : ℕ → ℕ)
    (h1 : w 0 = F 1)
    (hstep : ∀ c, 1 ≤ c → c + 1 ≤ 2 * n + 1 →
      F c + Rsum (n + 1) (xO n) (fun s => s) w (2 * n + 1 + 1 - c) +
        Rsum (n + 1) (xO n) (fun s => s) w (2 * n + 1 - c) = F (c + 1))
    {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ 2 * n + 1) :
    Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) w c = F c := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [Ysum_succ (by omega)]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [Ysum_zero (fun i _ => by dsimp only [xO]; omega) (fun i hi => by omega), odd_R, odd_R]
      simp only [Nat.sub_zero]
      rw [ite_F (by omega), ite_F (by omega), ite_T (by omega), ite_F (by omega),
        Nat.sub_self, h1]
      simp
    · rw [ih hc0 (by omega)]; exact hstep c hc0 hc

lemma low_Y {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ 2 * n + 1) :
    Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wLow n) c + c =
      2 * (n * c) + 1 + (if c % 2 = 0 then 1 else 0) := by
  have := odd_Y_ind n (wLow n) (fun c => 2 * (n * c) + 1 + (if c % 2 = 0 then 1 else 0) - c)
    (by unfold wLow; simp)
    (fun c h1 h2 => by
      have := Nat.le_mul_of_pos_left c hn
      rw [odd_R, odd_R, Nat.mul_succ]
      unfold wLow
      step_omega c, n) hc1 hc
  rw [this]
  have : c ≤ n * c := Nat.le_mul_of_pos_left c hn
  omega

lemma up_Y (n : ℕ) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ 2 * n + 1) :
    Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wUp n) c + (if c % 2 = 1 then 1 else 0) =
      2 * (n * c) + 3 * c := by
  have := odd_Y_ind n (wUp n) (fun c => 2 * (n * c) + 3 * c - (if c % 2 = 1 then 1 else 0))
    (by unfold wUp; simp)
    (fun c h1 h2 => by
      rw [odd_R, odd_R, Nat.mul_succ]
      unfold wUp
      step_omega c, n) hc1 hc
  rw [this]
  split_ifs <;> omega

lemma GL_Y (n : ℕ) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ 2 * n + 1) :
    Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wGL n) c =
      4 * (n * c) + 2 * c + 2 * (if c % 2 = 0 then 1 else 0) :=
  odd_Y_ind n (wGL n) (fun c => 4 * (n * c) + 2 * c + 2 * (if c % 2 = 0 then 1 else 0))
    (by unfold wGL wLow wUp; simp; ring)
    (fun c h1 h2 => by
      rw [odd_R, odd_R, Nat.mul_succ]
      unfold wGL wLow wUp
      step_omega c, n) hc1 hc

/-! ### Lower bounds for `y` on `[0, B+1]` -/

lemma etaOdd_zero {m n : ℕ} {w : ℕ → ℕ} {W : ℕ} {hW : ∑ s ∈ range (n + 1), w s = W}
    {hW0 : 0 < W} : (etaOdd m n w W hW hW0).y 0 = 0 := by
  have e := etaOdd_y (m := m) (hW := hW) (hW0 := hW0) (Nat.zero_le (2 * n + 1))
  rw [Ysum_zero (fun i _ => by dsimp only [xO]; omega) (fun i hi => by omega)] at e
  have : (W : ℚ) ≠ 0 := by exact_mod_cast hW0.ne'
  simpa [this] using e

/-- The bound for `η_low`: `n(n+1) y(c) ≥ (2n-1)c + [c ≥ 1] + [c ≥ 1, c even]`. -/
def LLow (n c : ℕ) : ℕ :=
  (2 * n - 1) * c + (if 1 ≤ c then 1 else 0) + (if 1 ≤ c ∧ c % 2 = 0 then 1 else 0)

lemma etaLow_y (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) {c : ℕ} (hc : c ≤ 2 * n + 1 + 1) :
    (LLow n c : ℚ) ≤ (etaLow m n hn).y c * (n * (n + 1) : ℕ) := by
  unfold etaLow
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [etaOdd_zero]; simp [LLow]
  rcases Nat.lt_or_ge c (2 * n + 2) with h | h
  · rw [etaOdd_y (by omega)]
    have := low_Y hn hc0 (show c ≤ 2 * n + 1 by omega)
    have h2 : (2 * n - 1) * c + c = 2 * (n * c) := by
      rw [← Nat.succ_mul, show (2 * n - 1).succ = 2 * n by omega, mul_assoc]
    have key : LLow n c ≤ Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wLow n) c := by
      unfold LLow; split_ifs at this ⊢ <;> omega
    exact_mod_cast key
  · obtain rfl : c = 2 * n + 1 + 1 := by omega
    have t := etaOdd_top (m := m) (n := n) (w := wLow n) (hW := sum_wLow n)
      (hW0 := by positivity)
    have h4 : (4 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ m + 3)
    have hL : LLow n (2 * n + 1 + 1) ≤ 4 * (n * (n + 1)) := by
      unfold LLow
      rw [ite_T (by omega), ite_T (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring_nf; omega
    have hW : (0 : ℚ) ≤ ((n * (n + 1) : ℕ) : ℚ) := by positivity
    calc (LLow n (2 * n + 1 + 1) : ℚ) ≤ 4 * ((n * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans h4 t) hW

/-- The bound for `η_up`: `(n+1)(n+2) y(c) ≥ (2n+3)c - [c odd]`. -/
lemma etaUp_y (m n : ℕ) (hm : 1 ≤ m) {c : ℕ} (hc : c ≤ 2 * n + 1 + 1) :
    ((2 * n + 3) * c - (c % 2 : ℕ) : ℤ) ≤ (etaUp m n).y c * ((n + 1) * (n + 2) : ℕ) := by
  unfold etaUp
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [etaOdd_zero]; simp
  rcases Nat.lt_or_ge c (2 * n + 2) with h | h
  · rw [etaOdd_y (by omega)]
    have := up_Y n hc0 (show c ≤ 2 * n + 1 by omega)
    have key : Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wUp n) c + c % 2 =
        2 * (n * c) + 3 * c := by
      split_ifs at this <;> omega
    have e : (Ysum (2 * n + 1) (n + 1) (xO n) (fun s => s) (wUp n) c : ℤ) =
        (2 * n + 3) * c - (c % 2 : ℕ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) key
      push_cast at this ⊢; linarith
    exact_mod_cast e.symm.le
  · obtain rfl : c = 2 * n + 1 + 1 := by omega
    have t := etaOdd_top (m := m) (n := n) (w := wUp n) (hW := sum_wUp n) (hW0 := by positivity)
    have h4 : (4 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ m + 3)
    have hW : (0 : ℚ) ≤ (((n + 1) * (n + 2) : ℕ) : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_right (le_trans h4 t) hW
    have hm2 : (2 * n + 1 + 1) % 2 = 0 := by omega
    rw [hm2]
    push_cast at this ⊢
    nlinarith

/-- The bound for `η_GL`: `2(n+1)² y(c) ≥ 2(2n+1)c`. -/
lemma etaGL_y (m n : ℕ) (hm : 1 ≤ m) {c : ℕ} (hc : c ≤ 2 * n + 1 + 1) :
    (2 * (2 * n + 1) * c : ℚ) ≤ (etaGL m n).y c * (2 * (n + 1) ^ 2 : ℕ) := by
  unfold etaGL
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [etaOdd_zero]; simp
  rcases Nat.lt_or_ge c (2 * n + 2) with h | h
  · rw [etaOdd_y (by omega), GL_Y n hc0 (by omega)]
    push_cast
    have : (0 : ℚ) ≤ 2 * (if c % 2 = 0 then 1 else 0 : ℕ) := by positivity
    push_cast at this
    nlinarith
  · obtain rfl : c = 2 * n + 1 + 1 := by omega
    have t := etaOdd_top (m := m) (n := n) (w := wGL n) (hW := sum_wGL n) (hW0 := by positivity)
    have h4 : (4 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ m + 3)
    have hW : (0 : ℚ) ≤ ((2 * (n + 1) ^ 2 : ℕ) : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_right (le_trans h4 t) hW
    push_cast at this ⊢
    nlinarith

/-! ### Proposition 12, case by case -/

lemma cast_sum_ge {K C : ℕ} {c : Fin K → ℕ} (hS : C ≤ ∑ k, c k) : (C : ℚ) ≤ ∑ k, (c k : ℚ) := by
  exact_mod_cast hS

/-- Case (I), `B = 2n`: `∑ₖ y_E(cₖ) ≥ 4C/(B+2)`. -/
theorem prop12_I (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : Fin (m + 2) → ℕ)
    (hc : ∀ k, c k ≤ 2 * n + 1) {C : ℕ} (hS : C ≤ ∑ k, c k) :
    4 * (C : ℚ) / (2 * n + 2) ≤ ∑ k, (etaE m n).y (c k) := by
  calc 4 * (C : ℚ) / (2 * n + 2) ≤ ∑ k, 4 * (c k : ℚ) / (2 * n + 2) := by
        rw [← sum_div, ← mul_sum]; gcongr; exact cast_sum_ge hS
    _ ≤ _ := sum_le_sum fun k _ => etaE_y m n hm hn (hc k)

/-- Case (II), `B = 2n + 1`: `∑ₖ y_GL(cₖ) ≥ 4BC/(B+1)² = (2n+1)C/(n+1)²`. -/
theorem prop12_II (m n : ℕ) (hm : 1 ≤ m) (c : Fin (m + 2) → ℕ)
    (hc : ∀ k, c k ≤ 2 * n + 1 + 1) {C : ℕ} (hS : C ≤ ∑ k, c k) :
    (2 * n + 1) * (C : ℚ) / (n + 1) ^ 2 ≤ ∑ k, (etaGL m n).y (c k) := by
  have hW : (0 : ℚ) < 2 * (n + 1) ^ 2 := by positivity
  have h : ∀ k, (2 * n + 1) * (c k : ℚ) / (n + 1) ^ 2 ≤ (etaGL m n).y (c k) := fun k => by
    have := etaGL_y m n hm (hc k)
    push_cast at this
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc (2 * n + 1) * (C : ℚ) / (n + 1) ^ 2 ≤ ∑ k, (2 * n + 1) * (c k : ℚ) / (n + 1) ^ 2 := by
        rw [← sum_div, ← mul_sum]; gcongr; exact cast_sum_ge hS
    _ ≤ _ := sum_le_sum fun k _ => h k

/-- The counting step of case (III). -/
lemma low_comb {K n C : ℕ} (hn : 1 ≤ n) (c : Fin K → ℕ) (hc : ∀ k, c k ≤ 2 * n + 2)
    (hS : C ≤ ∑ k, c k) (hC : C % 2 = 1) (hCB : 2 * n + 3 ≤ C) :
    (2 * n - 1) * C + 3 ≤ ∑ k, LLow n (c k) := by
  set S := ∑ k, c k with hSdef
  set p := ∑ k, (if 1 ≤ c k then 1 else 0) with hpdef
  set q := ∑ k, (if 1 ≤ c k ∧ c k % 2 = 0 then 1 else 0) with hqdef
  have hsum : ∑ k, LLow n (c k) = (2 * n - 1) * S + p + q := by
    simp only [LLow, sum_add_distrib, ← mul_sum, hSdef, hpdef, hqdef]
  have hp : S ≤ (2 * n + 2) * p := by
    rw [hpdef, mul_sum]
    exact sum_le_sum fun k _ => by have := hc k; split_ifs <;> omega
  have hp2 : 2 ≤ p := by
    by_contra h
    have := Nat.mul_le_mul_left (2 * n + 2) (show p ≤ 1 by omega)
    omega
  have hpar : ∑ k, c k % 2 + q = p := by
    rw [hqdef, hpdef, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> omega
  have hmod : S % 2 = (∑ k, c k % 2) % 2 := Finset.sum_nat_mod _ _ _
  rw [hsum]
  rcases Nat.lt_or_ge C S with h | h
  · have := Nat.mul_le_mul_left (2 * n - 1) (show C + 1 ≤ S by omega)
    rw [Nat.mul_succ] at this
    omega
  · obtain rfl : C = S := by omega
    omega

/-- Case (III), `B = 2n + 1`, `C` odd, `C ≥ B + 2`:
`∑ₖ y_low(cₖ) ≥ 4((B-2)C+3)/((B-1)(B+1)) = ((2n-1)C+3)/(n(n+1))`. -/
theorem prop12_III (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : Fin (m + 2) → ℕ)
    (hc : ∀ k, c k ≤ 2 * n + 1 + 1) {C : ℕ} (hS : C ≤ ∑ k, c k) (hC : C % 2 = 1)
    (hCB : 2 * n + 3 ≤ C) :
    (((2 * n - 1) * C + 3 : ℕ) : ℚ) / (n * (n + 1) : ℕ) ≤ ∑ k, (etaLow m n hn).y (c k) := by
  have hW : (0 : ℚ) < (n * (n + 1) : ℕ) := by positivity
  rw [div_le_iff₀ hW, sum_mul]
  calc (((2 * n - 1) * C + 3 : ℕ) : ℚ) ≤ ((∑ k, LLow n (c k) : ℕ) : ℚ) := by
        exact_mod_cast low_comb hn c hc hS hC hCB
    _ = ∑ k, (LLow n (c k) : ℚ) := by push_cast; rfl
    _ ≤ _ := sum_le_sum fun k _ => etaLow_y m n hm hn (hc k)

/-- The counting step of case (IV). -/
lemma up_comb {n C : ℕ} {K : ℕ} (c : Fin K → ℕ) (hS : C ≤ ∑ k, c k) (hCK : (C + K) % 2 = 1) :
    (2 * n + 3) * C + 1 ≤ ∑ k, ((2 * n + 3) * c k - c k % 2) + K := by
  set S := ∑ k, c k with hSdef
  have hsum : ∑ k, ((2 * n + 3) * c k - c k % 2) + ∑ k, c k % 2 = (2 * n + 3) * S := by
    rw [← sum_add_distrib, hSdef, mul_sum]
    exact sum_congr rfl fun k _ => by
      have : c k % 2 ≤ c k := Nat.mod_le _ _
      have : c k ≤ (2 * n + 3) * c k := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have ho : ∑ k, c k % 2 ≤ K := by
    calc ∑ k, c k % 2 ≤ ∑ _k : Fin K, 1 := sum_le_sum fun k _ => by omega
      _ = K := by simp
  have hmod : S % 2 = (∑ k, c k % 2) % 2 := Finset.sum_nat_mod _ _ _
  rcases Nat.lt_or_ge C S with h | h
  · have := Nat.mul_le_mul_left (2 * n + 3) (show C + 1 ≤ S by omega)
    rw [Nat.mul_succ] at this
    omega
  · obtain rfl : C = S := by omega
    omega

/-- Case (IV), `B = 2n + 1`, `C - K` odd:
`∑ₖ y_up(cₖ) ≥ 4((B+2)C-(K-1))/((B+1)(B+3)) = ((2n+3)C-(K-1))/((n+1)(n+2))`. -/
theorem prop12_IV (m n : ℕ) (hm : 1 ≤ m) (c : Fin (m + 2) → ℕ)
    (hc : ∀ k, c k ≤ 2 * n + 1 + 1) {C : ℕ} (hS : C ≤ ∑ k, c k) (hCK : (C + (m + 2)) % 2 = 1) :
    ((2 * n + 3) * (C : ℚ) - (m + 1)) / ((n + 1) * (n + 2) : ℕ) ≤ ∑ k, (etaUp m n).y (c k) := by
  have hW : (0 : ℚ) < ((n + 1) * (n + 2) : ℕ) := by positivity
  rw [div_le_iff₀ hW, sum_mul]
  have hcomb := up_comb (n := n) c hS hCK
  have hle : ∀ k, (c k % 2 : ℕ) ≤ (2 * n + 3) * c k := fun k => by
    have : c k % 2 ≤ c k := Nat.mod_le _ _
    have : c k ≤ (2 * n + 3) * c k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcast : ((∑ k, ((2 * n + 3) * c k - c k % 2) : ℕ) : ℚ) =
      ∑ k, (((2 * n + 3) * c k - (c k % 2 : ℕ) : ℤ) : ℚ) := by
    push_cast [Nat.cast_sub (hle _)]; rfl
  calc (2 * n + 3) * (C : ℚ) - (m + 1) ≤ ((∑ k, ((2 * n + 3) * c k - c k % 2) : ℕ) : ℚ) := by
        have : (((2 * n + 3) * C + 1 : ℕ) : ℚ) ≤
            ((∑ k, ((2 * n + 3) * c k - c k % 2) + (m + 2) : ℕ) : ℚ) := by exact_mod_cast hcomb
        push_cast at this ⊢; linarith
    _ = _ := hcast
    _ ≤ _ := sum_le_sum fun k _ => etaUp_y m n hm (hc k)

/-! ### Proposition 12 for the games of `𝓡` -/

/-- The number `D` of Theorem 11, with `C = K(B+1) - A`: case (I) for even `B`, then (III), (IV)
and (II) for odd `B`. -/
def D11 (A B K : ℕ) : ℚ :=
  if B % 2 = 0 then 4 * (CC A B K : ℚ) / (B + 2)
  else if CC A B K % 2 = 1 ∧ 2 * CC A B K < 3 * ((B : ℤ) + 1) then
    4 * (((B : ℚ) - 2) * CC A B K + 3) / (((B : ℚ) - 1) * (B + 1))
  else if (CC A B K - K) % 2 = 1 ∧ ((K : ℤ) - 1) * (B + 1) < 2 * CC A B K then
    4 * (((B : ℚ) + 2) * CC A B K - ((K : ℚ) - 1)) / (((B : ℚ) + 1) * (B + 3))
  else 4 * (B : ℚ) * CC A B K / ((B : ℚ) + 1) ^ 2

/-- Proposition 12: for `(A, B, K) ∈ 𝓡` some strategy `η` of B (`η_E`, `η_low`, `η_up` or
`η_GL`) has `∑ₖ y_η(cₖ) ≥ D` for all integers `cₖ ∈ [0, B+1]` with `∑ₖ cₖ ≥ C`. -/
theorem prop12_y {A B K : ℕ} (h : InR A B K) :
    ∃ η : Mixed K B, ∀ c : Fin K → ℕ, (∀ k, c k ≤ B + 1) → CC A B K ≤ ∑ k, (c k : ℤ) →
      D11 A B K ≤ ∑ k, η.y (c k) := by
  obtain ⟨hK, hCB, hcond⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨C, hCe⟩ : ∃ C : ℕ, CC A B (m + 2) = C := ⟨(CC A B (m + 2)).toNat, by omega⟩
  unfold Cond2 at hcond
  have hSnat : ∀ c : Fin (m + 2) → ℕ, (C : ℤ) ≤ ∑ k, (c k : ℤ) → C ≤ ∑ k, c k :=
    fun c hS => by exact_mod_cast hS
  unfold D11
  rw [hCe] at hcond hCB ⊢
  push_cast
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' B
  · rw [ite_T (by omega)] at hcond ⊢
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · push_cast at hcond; omega
      · exact h
    refine ⟨etaE m n, fun c hc hS => ?_⟩
    have := prop12_I m n hm hn c hc (hSnat c hS)
    push_cast; exact this
  · rw [ite_F (by omega)] at hcond ⊢
    by_cases h3 : (C : ℤ) % 2 = 1 ∧ 2 * (C : ℤ) < 3 * (((2 * n + 1 : ℕ) : ℤ) + 1)
    · rw [ite_T h3]
      have hn : 1 ≤ n := by push_cast at h3; omega
      refine ⟨etaLow m n hn, fun c hc hS => ?_⟩
      have := prop12_III m n hm hn c hc (hSnat c hS) (by omega) (by push_cast at h3 hCB; omega)
      have e : (((2 * n - 1) * C + 3 : ℕ) : ℚ) / (n * (n + 1) : ℕ) =
          4 * ((((2 * n + 1 : ℕ) : ℚ) - 2) * C + 3) / ((((2 * n + 1 : ℕ) : ℚ) - 1) *
            ((2 * n + 1 : ℕ) + 1)) := by
        have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        field_simp
        ring
      rw [← e]; exact this
    rw [ite_F h3]
    split_ifs with h4
    · refine ⟨etaUp m n, fun c hc hS => ?_⟩
      have := prop12_IV m n hm c hc (hSnat c hS) (by push_cast at h4; omega)
      have e : ((2 * n + 3) * (C : ℚ) - (m + 1)) / ((n + 1) * (n + 2) : ℕ) =
          4 * ((((2 * n + 1 : ℕ) : ℚ) + 2) * C - ((m : ℚ) + 2 - 1)) /
            ((((2 * n + 1 : ℕ) : ℚ) + 1) * ((2 * n + 1 : ℕ) + 3)) := by
        push_cast
        field_simp
        ring
      rw [← e]; exact this
    · refine ⟨etaGL m n, fun c hc hS => ?_⟩
      have := prop12_II m n hm c hc (hSnat c hS)
      have e : (2 * n + 1) * (C : ℚ) / (n + 1) ^ 2 =
          4 * ((2 * n + 1 : ℕ) : ℚ) * C / (((2 * n + 1 : ℕ) : ℚ) + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      rw [← e]; exact this

/-- Proposition 12: `v(A, B, K) ≤ 1 - D/K²` for `(A, B, K) ∈ 𝓡`. -/
theorem prop12 {A B K : ℕ} (h : InR A B K) : IsUpper A B K (1 - D11 A B K / K ^ 2) := by
  obtain ⟨η, hη⟩ := prop12_y h
  exact upper_of_deficits (by have := h.1; omega) η hη

end Blotto
