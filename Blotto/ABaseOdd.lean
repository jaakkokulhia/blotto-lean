import Blotto.ABaseEven

/-!
# Item B5b, part 3: the strategies of A for odd `B`, case (II) (Section 12.2, Lemmas 16 and 17)

`B = 2N - 1` and `μ = C/N²`.
-/

namespace Blotto

open Finset DStrat

/-! ### Lemma 16: even sums -/

def L16 (N g : ℕ) (hg : 1 ≤ g) (hgN : g < N) : List (DStrat × ℚ) :=
  [(oplus (blkO N (by omega)) (pairAP (2 * g) 1 2 g hg), (g : ℚ) / N),
   (pairAP (2 * N + 2 * g) (2 * g + 1) 2 (N - g) (by omega), 1 - (g : ℚ) / N)]

section L16

variable {N g : ℕ} (hg : 1 ≤ g) (hgN : g < N)
include hg hgN

lemma L16_nonneg : ∀ e ∈ L16 N g hg hgN, 0 ≤ e.2 := by
  have hN : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have : (g : ℚ) ≤ N := by exact_mod_cast hgN.le
  intro e he
  simp only [L16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · positivity
  · change 0 ≤ 1 - (g : ℚ) / N
    rw [sub_nonneg, div_le_one hN]; exact this

lemma L16_total : ((L16 N g hg hgN).map Prod.snd).sum = 1 := by
  simp [L16]

lemma M16 {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    (mix (L16 N g hg hgN) (L16_nonneg hg hgN) (L16_total hg hgN)).M v =
      if v % 2 = 1 then (2 * N + 2 * g : ℚ) / N ^ 2 else 0 := by
  have hN : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hg' : (0 : ℚ) < g := by exact_mod_cast hg
  have hc : ((N - g : ℕ) : ℚ) = (N : ℚ) - g := Nat.cast_sub hgN.le
  have hNg : (0 : ℚ) < (N : ℚ) - g := by
    have : (g : ℚ) < N := by exact_mod_cast hgN
    linarith
  rw [M_mix]
  simp only [L16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [M_oplus, blkO_M _ v hv hv', M_pair2 _ _ _ _ (by omega), M_pair2 _ _ _ _ (by omega), hc]
  split_ifs <;> first | omega | (field_simp; ring)

end L16

/-- Lemma 16: for `C = 2N + 2g`, `0 ≤ g ≤ N`, a strategy with at most four odd deficits with
marginal `C/N²` on the odd values and `δ(t) = μt`.  For `g = 0` it is `𝖮`, for `g = N` it is
`𝖮 ⊕ 𝖮`. -/
theorem II_even {N g : ℕ} (hN : 1 ≤ N) (hgN : g ≤ N) :
    ∃ X : DStrat, X.Sums (2 * N + 2 * g) ∧ X.Len 4 ∧ X.Le (2 * N - 1) ∧
      ∀ t ≤ 2 * N - 1, Phi (2 * N - 1) X.M t = (2 * N + 2 * g : ℚ) / N ^ 2 * t := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨blkO N hN, (blkO_Sums hN).congr (by ring), (blkO_Len hN).mono (by omega),
      blkO_Le hN, fun t ht => Phi_lin (fun v h1 h2 => ?_) ht⟩
    rw [blkO_M hN v h1 h2, show (2 * N - 1) % 2 = 1 by omega]
    split_ifs <;> first | (push_cast; field_simp; ring) | rfl
  rcases Nat.eq_or_lt_of_le hgN with rfl | hgN'
  · refine ⟨oplus (blkO g hN) (blkO g hN), (oplus_Sums (blkO_Sums hN) (blkO_Sums hN)),
      oplus_Len (blkO_Len hN) (blkO_Len hN), oplus_Le (blkO_Le hN) (blkO_Le hN),
      fun t ht => Phi_lin (fun v h1 h2 => ?_) ht⟩
    rw [M_oplus, blkO_M hN v h1 h2, show (2 * g - 1) % 2 = 1 by omega]
    split_ifs <;> first | (field_simp; ring) | field_simp
  refine ⟨mix (L16 N g hg hgN') (L16_nonneg hg hgN') (L16_total hg hgN'), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [L16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact oplus_Sums (blkO_Sums hN) (pairAP_Sums (by omega))
    · exact pairAP_Sums (hm := by omega) (by omega)
  · refine mix_Len fun e he => ?_
    simp only [L16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact oplus_Len (blkO_Len hN) pairAP_Len
    · exact (pairAP_Len (hm := by omega)).mono (by omega)
  · refine mix_Le fun e he => ?_
    simp only [L16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact oplus_Le (blkO_Le hN) (pairAP_Le (by omega) (by omega))
    · exact pairAP_Le (hm := by omega) (by omega) (by omega)
  · intro t ht
    refine Phi_lin (fun v h1 h2 => ?_) ht
    rw [M16 hg hgN' h1 h2, show (2 * N - 1) % 2 = 1 by omega]

/-! ### Lemma 17: cores and shifts

Indices are 0-based: the index `i ∈ [0, N)` stands for the odd value `2i + 1`.  A component is a
triple of indices `(a, b, c)`, with the block `𝖮` added when the shift wraps around. -/

lemma count_trip (a b c v : ℕ) :
    ([a, b, c].count v : ℚ) =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> norm_num

/-- The component for the index `x`. -/
def triX (N : ℕ) (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) (d x : ℕ) : DStrat :=
  if N ≤ x + d then oplus (pure [2 * fa x + 1, 2 * fb x + 1, 2 * fc x + 1]) (blkO N hN)
  else pure [2 * fa x + 1, 2 * fb x + 1, 2 * fc x + 1]

lemma triX_M {N : ℕ} (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) (d x : ℕ) {v : ℕ} (hv : 1 ≤ v)
    (hv' : v ≤ 2 * N - 1) :
    (triX N hN fa fb fc d x).M v =
      (if 2 * fa x + 1 = v then 1 else 0) + (if 2 * fb x + 1 = v then 1 else 0) +
        (if 2 * fc x + 1 = v then 1 else 0) +
        (if N ≤ x + d ∧ v % 2 = 1 then (2 : ℚ) / N else 0) := by
  unfold triX
  by_cases h1 : N ≤ x + d
  · rw [ite_T h1, M_oplus, M_pure, count_trip, blkO_M hN v hv hv']
    by_cases h2 : v % 2 = 1 <;> simp only [h1, h2, true_and, ite_true, ite_false]
  · rw [ite_F h1, M_pure, count_trip]; simp only [h1, false_and, ite_false, add_zero]

lemma triX_Sums {N : ℕ} (hN : 1 ≤ N) {fa fb fc : ℕ → ℕ} {d x C : ℕ}
    (h : 2 * (fa x + fb x + fc x) + 3 + (if N ≤ x + d then 2 * N else 0) = C) :
    (triX N hN fa fb fc d x).Sums C := by
  unfold triX
  by_cases h1 : N ≤ x + d
  · rw [ite_T h1]; rw [ite_T h1] at h
    exact (oplus_Sums (pure_Sums rfl) (blkO_Sums hN)).congr (by simp; omega)
  · rw [ite_F h1]; rw [ite_F h1] at h
    exact pure_Sums (by simp; omega)

lemma triX_Len {N : ℕ} (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) (d x : ℕ) :
    (triX N hN fa fb fc d x).Len 5 := by
  unfold triX
  split_ifs
  · exact oplus_Len (pure_Len (by simp)) (blkO_Len hN)
  · exact pure_Len (by simp)

lemma triX_Len3 {N : ℕ} (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) {d x : ℕ} (h : x + d < N) :
    (triX N hN fa fb fc d x).Len 3 := by
  unfold triX; rw [ite_F (by omega)]; exact pure_Len (by simp)

lemma triX_Le {N : ℕ} (hN : 1 ≤ N) {fa fb fc : ℕ → ℕ} {d x : ℕ}
    (h : fa x < N ∧ fb x < N ∧ fc x < N) : (triX N hN fa fb fc d x).Le (2 * N - 1) := by
  unfold triX
  split_ifs
  · exact oplus_Le (pure_Le (by simp; omega)) (blkO_Le hN)
  · exact pure_Le (by simp; omega)

/-- `∑ₓ [f x = i] = 1` when `x = a` is the only solution. -/
lemma cnt1 (N a : ℕ) (P : ℕ → Prop) [DecidablePred P] (ha : a < N)
    (hP : ∀ x < N, P x ↔ x = a) : ∑ x ∈ range N, (if P x then (1 : ℚ) else 0) = 1 := by
  rw [pickQ N P True a (fun x hx => by simp [hP x hx])]; simp [ha]

lemma cnt0 (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ x < N, ¬ P x) :
    ∑ x ∈ range N, (if P x then (1 : ℚ) else 0) = 0 :=
  sum_eq_zero fun x hx => by rw [ite_F (hP x (mem_range.1 hx))]

lemma cnt_wrap (N d : ℕ) (hd : d ≤ N) (Q : Prop) [Decidable Q] (c : ℚ) :
    ∑ x ∈ range N, (if N ≤ x + d ∧ Q then c else 0) = if Q then d * c else 0 := by
  have : ∀ x ∈ range N, (if N ≤ x + d ∧ Q then c else 0) =
      if N - d ≤ x then (if Q then c else 0) else 0 := fun x hx => by
    simp only [mem_range] at hx
    by_cases hq : Q <;> simp only [hq, and_true, and_false, ite_false, ite_true]
    · congr 1; apply propext; omega
    · split_ifs <;> rfl
  rw [sum_congr rfl this, sum_range_ite_ge, sum_const, card_range, nsmul_eq_mul,
    show N - (N - d) = d by omega]
  split_ifs <;> simp

/-- The components `x < N` with weight `q` each. -/
def triL (N : ℕ) (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) (d : ℕ) (q : ℚ) : List (DStrat × ℚ) :=
  (List.range N).map fun x => (triX N hN fa fb fc d x, q)

lemma triL_M {N : ℕ} (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) {d : ℕ} (hd : d ≤ N) (q : ℚ) {v : ℕ}
    (hv : 1 ≤ v) (hv' : v ≤ 2 * N - 1) :
    ((triL N hN fa fb fc d q).map fun e => e.2 * e.1.M v).sum =
      q * (∑ x ∈ range N, (if 2 * fa x + 1 = v then (1 : ℚ) else 0) +
        ∑ x ∈ range N, (if 2 * fb x + 1 = v then (1 : ℚ) else 0) +
        ∑ x ∈ range N, (if 2 * fc x + 1 = v then (1 : ℚ) else 0) +
        if v % 2 = 1 then d * ((2 : ℚ) / N) else 0) := by
  simp only [triL, List.map_map, Function.comp_def, list_range_sum]
  rw [← mul_sum]
  simp only [triX_M hN fa fb fc d _ hv hv']
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, cnt_wrap N d hd]

lemma triL_snd (N : ℕ) (hN : 1 ≤ N) (fa fb fc : ℕ → ℕ) (d : ℕ) (q : ℚ) :
    ((triL N hN fa fb fc d q).map Prod.snd).sum = N * q := by
  simp [triL, List.map_map, Function.comp_def]

/-- The cyclic shift `x ↦ x + d (mod N)`. -/
def fA (N d x : ℕ) : ℕ := if x + d < N then x + d else x + d - N
/-- Odd `N = 2m + 1`: `y = x + m (mod N)` and `z`. -/
def fBo (m x : ℕ) : ℕ := if x ≤ m then x + m else x - m - 1
def fCo (m x : ℕ) : ℕ := if x ≤ m then 2 * m - 2 * x else 4 * m + 1 - 2 * x
/-- Even `N = 2M`: `y = x + M (mod N)` and `z` in class `c ∈ {1, 2}`. -/
def fBe (M x : ℕ) : ℕ := if x < M then x + M else x - M
def fCe (M c x : ℕ) : ℕ := if x < M then 2 * M + c - 3 - 2 * x else 4 * M + c - 3 - 2 * x

lemma cnt_fA {N d i : ℕ} (hd : d ≤ N) (hi : i < N) :
    ∑ x ∈ range N, (if 2 * fA N d x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 1 := by
  rcases le_or_gt d i with h | h
  · exact cnt1 N (i - d) _ (by omega) fun x hx => by unfold fA; split_ifs <;> omega
  · exact cnt1 N (i + N - d) _ (by omega) fun x hx => by unfold fA; split_ifs <;> omega

lemma cnt_odd0 (N : ℕ) (f : ℕ → ℕ) {v : ℕ} (hv : v % 2 = 0) :
    ∑ x ∈ range N, (if 2 * f x + 1 = v then (1 : ℚ) else 0) = 0 :=
  cnt0 N _ fun x _ => by omega

/-! #### Odd `N` -/

def Lo (m d : ℕ) : List (DStrat × ℚ) :=
  triL (2 * m + 1) (by omega) (fA (2 * m + 1) d) (fBo m) (fCo m) d (1 / (2 * m + 1 : ℕ))

lemma Lo_nonneg (m d : ℕ) : ∀ e ∈ Lo m d, 0 ≤ e.2 := by
  intro e he
  simp only [Lo, triL, List.mem_map, List.mem_range] at he
  obtain ⟨x, -, rfl⟩ := he
  positivity

lemma Lo_total (m d : ℕ) : ((Lo m d).map Prod.snd).sum = 1 := by
  rw [Lo, triL_snd]
  have : (0 : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := by positivity
  field_simp

/-- Lemma 17, odd `N = 2m + 1`: for `C = 3N + 2d`, `0 ≤ d ≤ N`, a strategy with at most five odd
deficits (three if `d = 0`) with marginal `C/N²` on the odd values. -/
theorem II_odd_o {m d : ℕ} (hd : d ≤ 2 * m + 1) :
    ∃ X : DStrat, X.Sums (3 * (2 * m + 1) + 2 * d) ∧ X.Len 5 ∧ (d = 0 → X.Len 3) ∧
      X.Le (2 * (2 * m + 1) - 1) ∧ ∀ t ≤ 2 * (2 * m + 1) - 1,
        Phi (2 * (2 * m + 1) - 1) X.M t =
          (3 * (2 * m + 1) + 2 * d : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 * t := by
  set N := 2 * m + 1 with hNm
  have hN : 1 ≤ N := by omega
  have hN' : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  refine ⟨mix (Lo m d) (Lo_nonneg m d) (Lo_total m d), ?_, ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [Lo, triL, List.mem_map, List.mem_range] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact triX_Sums _ (by unfold fA fBo fCo; split_ifs <;> omega)
  · refine mix_Len fun e he => ?_
    simp only [Lo, triL, List.mem_map, List.mem_range] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact triX_Len _ _ _ _ _ _
  · rintro rfl
    refine mix_Len fun e he => ?_
    simp only [Lo, triL, List.mem_map, List.mem_range] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact triX_Len3 _ _ _ _ (by omega)
  · refine mix_Le fun e he => ?_
    simp only [Lo, triL, List.mem_map, List.mem_range] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact triX_Le _ (by unfold fA fBo fCo; split_ifs <;> omega)
  · intro t ht
    refine Phi_lin (fun v h1 h2 => ?_) ht
    rw [M_mix, Lo, triL_M _ _ _ _ hd _ h1 h2, show (2 * N - 1) % 2 = 1 by omega]
    rcases Nat.even_or_odd' v with ⟨i, rfl | rfl⟩
    · rw [cnt_odd0 _ _ (by omega), cnt_odd0 _ _ (by omega), cnt_odd0 _ _ (by omega),
        ite_F (by omega), ite_F (by omega)]
      simp
    · have hi : i < N := by omega
      rw [cnt_fA hd hi, ite_T (by omega), ite_T (by omega)]
      have hb : ∑ x ∈ range N, (if 2 * fBo m x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 1 := by
        rcases le_or_gt m i with h | h
        · exact cnt1 N (i - m) _ (by omega) fun x hx => by unfold fBo; split_ifs <;> omega
        · exact cnt1 N (i + m + 1) _ (by omega) fun x hx => by unfold fBo; split_ifs <;> omega
      have hc : ∑ x ∈ range N, (if 2 * fCo m x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 1 := by
        rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · exact cnt1 N (m - j) _ (by omega) fun x hx => by unfold fCo; split_ifs <;> omega
        · exact cnt1 N (2 * m - j) _ (by omega) fun x hx => by unfold fCo; split_ifs <;> omega
      rw [hb, hc]
      field_simp
      rw [hNm]; push_cast; ring

/-! #### Even `N` -/

lemma split_lt (N M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ x ∈ range N, (if P x then (1 : ℚ) else 0) =
      ∑ x ∈ range N, (if x < M ∧ P x then (1 : ℚ) else 0) +
        ∑ x ∈ range N, (if ¬ x < M ∧ P x then (1 : ℚ) else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x < M <;> by_cases hp : P x <;> simp [h, hp]

lemma cnt_fCe_match {M c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i < 2 * M) (hp : i % 2 = (c + 1) % 2) :
    ∑ x ∈ range (2 * M), (if 2 * fCe M c x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 2 := by
  rw [split_lt _ M,
    cnt1 _ (M - 1 - i / 2) _ (by omega) (fun x hx => by unfold fCe; split_ifs <;> omega),
    cnt1 _ (2 * M - 1 - i / 2) _ (by omega) (fun x hx => by unfold fCe; split_ifs <;> omega)]
  norm_num

lemma cnt_fCe_mis {M c i : ℕ} (hc : c = 1 ∨ c = 2) (hp : ¬ i % 2 = (c + 1) % 2) :
    ∑ x ∈ range (2 * M), (if 2 * fCe M c x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 0 :=
  cnt0 _ _ fun x hx => by unfold fCe; split_ifs <;> omega

def Le2 (M d : ℕ) (hM : 1 ≤ M) : List (DStrat × ℚ) :=
  triL (2 * M) (by omega) (fA (2 * M) (d + 1)) (fBe M) (fCe M 1) (d + 1) (1 / (2 * (2 * M : ℕ))) ++
  triL (2 * M) (by omega) (fA (2 * M) d) (fBe M) (fCe M 2) d (1 / (2 * (2 * M : ℕ)))

lemma Le2_nonneg (M d : ℕ) (hM : 1 ≤ M) : ∀ e ∈ Le2 M d hM, 0 ≤ e.2 := by
  intro e he
  simp only [Le2, triL, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> positivity

lemma Le2_total (M d : ℕ) (hM : 1 ≤ M) : ((Le2 M d hM).map Prod.snd).sum = 1 := by
  rw [Le2, List.map_append, List.sum_append, triL_snd, triL_snd]
  have : (0 : ℚ) < ((2 * M : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * M)
  field_simp; ring

/-- Lemma 17, even `N = 2M`: for `C = 3N + 2d + 1`, `d + 1 ≤ N`, a strategy with at most five
odd deficits with marginal `C/N²` on the odd values. -/
theorem II_odd_e {M d : ℕ} (hM : 1 ≤ M) (hd : d + 1 ≤ 2 * M) :
    ∃ X : DStrat, X.Sums (3 * (2 * M) + 2 * d + 1) ∧ X.Len 5 ∧
      X.Le (2 * (2 * M) - 1) ∧ ∀ t ≤ 2 * (2 * M) - 1,
        Phi (2 * (2 * M) - 1) X.M t =
          (3 * (2 * M) + 2 * d + 1 : ℚ) / ((2 * M : ℕ) : ℚ) ^ 2 * t := by
  set N := 2 * M with hNM
  have hN : 1 ≤ N := by omega
  have hN' : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  refine ⟨mix (Le2 M d hM) (Le2_nonneg M d hM) (Le2_total M d hM), ?_, ?_, ?_, ?_⟩
  · refine mix_Sums fun e he => ?_
    simp only [Le2, triL, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact triX_Sums _ (by unfold fA fBe fCe; split_ifs <;> omega)
    · exact triX_Sums _ (by unfold fA fBe fCe; split_ifs <;> omega)
  · refine mix_Len fun e he => ?_
    simp only [Le2, triL, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact triX_Len _ _ _ _ _ _
  · refine mix_Le fun e he => ?_
    simp only [Le2, triL, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact triX_Le _ (by unfold fA fBe fCe; split_ifs <;> omega)
    · exact triX_Le _ (by unfold fA fBe fCe; split_ifs <;> omega)
  · intro t ht
    refine Phi_lin (fun v h1 h2 => ?_) ht
    rw [M_mix, Le2, List.map_append, List.sum_append, triL_M _ _ _ _ hd _ h1 h2,
      triL_M _ _ _ _ (by omega) _ h1 h2, show (2 * N - 1) % 2 = 1 by omega]
    rcases Nat.even_or_odd' v with ⟨i, rfl | rfl⟩
    · simp only [cnt_odd0 _ _ (show (2 * i) % 2 = 0 by omega)]
      rw [ite_F (by omega), ite_F (by omega), ite_F (by omega)]
      simp
    · have hi : i < N := by omega
      have hb : ∑ x ∈ range N, (if 2 * fBe M x + 1 = 2 * i + 1 then (1 : ℚ) else 0) = 1 := by
        rcases le_or_gt M i with h | h
        · exact cnt1 N (i - M) _ (by omega) fun x hx => by unfold fBe; split_ifs <;> omega
        · exact cnt1 N (i + M) _ (by omega) fun x hx => by unfold fBe; split_ifs <;> omega
      rw [cnt_fA hd hi, cnt_fA (by omega) hi, hb]
      simp only [show (2 * i + 1) % 2 = 1 by omega, ite_true]
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · rw [cnt_fCe_match (Or.inl rfl) (by omega) (by omega),
          cnt_fCe_mis (Or.inr rfl) (by omega)]
        field_simp; rw [hNM]; push_cast; ring
      · rw [cnt_fCe_mis (Or.inl rfl) (by omega),
          cnt_fCe_match (Or.inr rfl) (by omega) (by omega)]
        field_simp; rw [hNM]; push_cast; ring

end Blotto
