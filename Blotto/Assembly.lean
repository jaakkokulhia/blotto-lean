import Blotto.AEdge

/-!
# Item B5b, part 5: Proposition 21 (Section 13)

A base strategy from Lemmas 13 to 20 combined with `m` blocks.  The numbers of blocks are given
by explicit divisions instead of the least `m` of the paper, and in case (I) only the block `𝖯` is
used; the resulting part counts are checked directly.
-/

namespace Blotto

open Finset DStrat

/-! ### Blocks -/

/-- `m` independent copies of `Y`. -/
def blocks (Y : DStrat) : ℕ → DStrat
  | 0 => pure []
  | m + 1 => oplus Y (blocks Y m)

lemma blocks_Sums {Y : DStrat} {s : ℕ} (h : Y.Sums s) : ∀ m, (blocks Y m).Sums (m * s)
  | 0 => by change (pure []).Sums (0 * s); exact pure_Sums (by simp)
  | m + 1 => (oplus_Sums h (blocks_Sums h m)).congr (by ring)

lemma blocks_Len {Y : DStrat} (h : Y.Len 2) : ∀ m, (blocks Y m).Len (2 * m)
  | 0 => pure_Len (by simp)
  | m + 1 => (oplus_Len h (blocks_Len h m)).mono (by omega)

lemma blocks_Le {Y : DStrat} {B : ℕ} (h : Y.Le B) : ∀ m, (blocks Y m).Le B
  | 0 => pure_Le (by simp)
  | m + 1 => oplus_Le h (blocks_Le h m)

lemma Phi_blocks (B : ℕ) (Y : DStrat) (x : ℕ) :
    ∀ m, Phi B (blocks Y m).M x = m * Phi B Y.M x
  | 0 => by
    change Phi B (pure []).M x = _
    unfold Phi; simp [M_pure]
  | m + 1 => by
    change Phi B (oplus Y (blocks Y m)).M x = _
    rw [Phi_oplus, Phi_blocks B Y x m]; push_cast; ring

/-- `m = ⌊(C - c₀)/s⌋` and the remainder. -/
lemma divmod_split {C c₀ s : ℕ} (hs : 0 < s) (hC : c₀ ≤ C) :
    ∃ m r, r < s ∧ C = m * s + (c₀ + r) :=
  ⟨(C - c₀) / s, (C - c₀) % s, Nat.mod_lt _ hs, by
    have := Nat.div_add_mod (C - c₀) s; rw [mul_comm] at this; omega⟩

/-! ### Case (I), `B = 2n` -/

lemma baseI {n C₀ : ℕ} (hn : 1 ≤ n) (h1 : 2 * n + 1 ≤ C₀) (h2 : C₀ ≤ 4 * n + 2) :
    ∃ X : DStrat, ∃ K₀, X.Sums C₀ ∧ X.Len K₀ ∧ X.Le (2 * n) ∧
      (∀ t ≤ 2 * n, Phi (2 * n) X.M t ≤ (C₀ : ℚ) / (n * (n + 1)) * t) ∧ K₀ ≤ 4 ∧
      (C₀ < 3 * n ∨ C₀ = 2 * n + 1 → K₀ ≤ 3) := by
  rcases Nat.even_or_odd' C₀ with ⟨c, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, c = n + r := ⟨c - n, by omega⟩
    by_cases h3 : 2 * (n + r) < 3 * n
    · obtain ⟨X, hS, hL, hB, hP⟩ := three_even (r := r) hn (by omega) (by omega) (by omega)
      exact ⟨X, 3, hS, hL, hB, fun t ht => by rw [hP t ht]; push_cast; rfl, by omega,
        fun _ => le_rfl⟩
    · obtain ⟨X, hS, hL, hB, hP⟩ := four_even (s := r) hn (by omega) (by omega)
      exact ⟨X, 4, hS, hL, hB, fun t ht => by rw [hP t ht]; push_cast; rfl, le_rfl,
        fun h => by omega⟩
  · obtain ⟨h, rfl⟩ : ∃ h, c = n + h := ⟨c - n, by omega⟩
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · obtain ⟨X, hS, hL, hB, hP⟩ := odd_a hn
      exact ⟨X, 2, hS.congr (by ring), hL, hB, fun t ht => by
        convert hP t ht using 3; push_cast; ring, by omega, fun _ => by omega⟩
    by_cases h3 : 2 * (n + h) + 1 < 3 * n
    · obtain ⟨X, hS, hL, hB, hP⟩ := odd_b (n := n) (h := h) hh (by omega)
      exact ⟨X, 3, hS.congr (by ring), hL, hB, fun t ht => by
        convert hP t ht using 3; push_cast; ring, by omega, fun _ => le_rfl⟩
    · obtain ⟨X, hS, hL, hB, hP⟩ := odd_c (n := n) (s := h) hh (by omega)
      exact ⟨X, 4, hS.congr (by ring), hL, hB, fun t ht => by
        convert hP t ht using 3; push_cast; ring, le_rfl, fun h' => by omega⟩

/-- Proposition 21, case (I): `B = 2n`, `B + 1 ≤ C` and `2C < KB`. -/
theorem lowerI {n K C : ℕ} (hn : 1 ≤ n) (hK : 3 ≤ K) (hC1 : 2 * n + 1 ≤ C)
    (hC2 : 2 * C < K * (2 * n)) :
    IsLower (K * (2 * n + 1) - C) (2 * n) K (1 - (4 * (C : ℚ) / (2 * n + 2)) / K ^ 2) := by
  obtain ⟨m, r, hr, rfl⟩ := divmod_split (C := C) (c₀ := 2 * n + 1) (s := 2 * n + 2)
    (by omega) hC1
  obtain ⟨X, K₀, hS, hL, hB, hP, hK4, hK3⟩ := baseI (C₀ := 2 * n + 1 + r) hn (by omega) (by omega)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  -- part count
  have hm3 : 2 * m + 3 ≤ K := by
    by_contra hc
    have : K * n ≤ (2 * m + 2) * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hKK : K₀ + 2 * m ≤ K := by
    by_cases h : 2 * n + 1 + r < 3 * n ∨ 2 * n + 1 + r = 2 * n + 1
    · have := hK3 h; omega
    · have hm4 : 2 * m + 4 ≤ K := by
        by_contra hc
        have : K * n ≤ (2 * m + 3) * n := Nat.mul_le_mul_right _ (by omega)
        push Not at h
        nlinarith
      omega
  have hPP : ∀ t ≤ 2 * n, Phi (2 * n) (blkP n hn).M t = (2 / n : ℚ) * t := fun t ht =>
    Phi_lin (fun v h1 h2 => by rw [blkP_M hn v h1 h2, show 2 * n % 2 = 0 by omega]) ht
  exact lower_of_lin (by omega : 0 < K) (C := m * (2 * n + 2) + (2 * n + 1 + r))
    (oplus X (blocks (blkP n hn) m))
    ((oplus_Sums hS (blocks_Sums (blkP_Sums hn) m)).congr (by ring))
    ((oplus_Len hL (blocks_Len (blkP_Len hn) m)).mono hKK)
    (oplus_Le hB (blocks_Le (blkP_Le hn) m))
    (lam := ((m * (2 * n + 2) + (2 * n + 1 + r) : ℕ) : ℚ) / (n * (n + 1)))
    (D := 4 * ((m * (2 * n + 2) + (2 * n + 1 + r) : ℕ) : ℚ) / (2 * n + 2))
    (fun t ht => by
      rw [Phi_oplus, Phi_blocks, hPP t ht]
      have := hP t ht
      have e : ((m * (2 * n + 2) + (2 * n + 1 + r) : ℕ) : ℚ) / (n * (n + 1)) * t =
          ((2 * n + 1 + r : ℕ) : ℚ) / (n * (n + 1)) * t + m * (2 / n * t) := by
        push_cast; field_simp; ring
      rw [e]; linarith)
    (le_of_eq (by push_cast; field_simp; ring))

/-! ### Generic assembly -/

/-- A base with `δ ≤ λ₀t` and `m` blocks with `δ = λ_Y t` (Lemma 6(a)). -/
theorem lin_assemble {K B C₀ s K₀ : ℕ} (hK : 0 < K) (m : ℕ) {X Y : DStrat} (hS : X.Sums C₀)
    (hL : X.Len K₀) (hB : X.Le B) (hYS : Y.Sums s) (hYL : Y.Len 2) (hYB : Y.Le B)
    (hKK : K₀ + 2 * m ≤ K) {lam₀ lamY D : ℚ} (hP : ∀ t ≤ B, Phi B X.M t ≤ lam₀ * t)
    (hPY : ∀ t ≤ B, Phi B Y.M t = lamY * t) (hD : (lam₀ + m * lamY) * B ≤ D) :
    IsLower (K * (B + 1) - (C₀ + m * s)) B K (1 - D / K ^ 2) :=
  lower_of_lin hK (oplus X (blocks Y m)) (oplus_Sums hS (blocks_Sums hYS m))
    ((oplus_Len hL (blocks_Len hYL m)).mono hKK) (oplus_Le hB (blocks_Le hYB m))
    (fun t ht => by
      rw [Phi_oplus, Phi_blocks, hPY t ht]
      have := hP t ht
      nlinarith) hD

/-- A base whose shortfall is that of a marginal `μ` with superadditive shortfall, and `m` blocks
with `δ = λ_Y t` (Lemma 6(b)). -/
theorem sup_assemble {K B C₀ s K₀ : ℕ} (hK : 0 < K) (m : ℕ) {X Y : DStrat} (hS : X.Sums C₀)
    (hL : X.Len K₀) (hB : X.Le B) (hYS : Y.Sums s) (hYL : Y.Len 2) (hYB : Y.Le B)
    (hKK : K₀ + 2 * m ≤ K) {μ : ℕ → ℚ} {lamY D : ℚ} (hP : ∀ t, Phi B X.M t = Phi B μ t)
    (hsup : ∀ t₁ t₂, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ B → Phi B μ t₁ + Phi B μ t₂ ≤ Phi B μ (t₁ + t₂))
    (hPY : ∀ t ≤ B, Phi B Y.M t = lamY * t) (hD : Phi B μ B + m * lamY * B ≤ D) :
    IsLower (K * (B + 1) - (C₀ + m * s)) B K (1 - D / K ^ 2) :=
  lower_of_sup hK (oplus X (blocks Y m)) (oplus_Sums hS (blocks_Sums hYS m))
    ((oplus_Len hL (blocks_Len hYL m)).mono hKK) (oplus_Le hB (blocks_Le hYB m))
    (fun t₁ t₂ h1 h2 h12 => by
      simp only [Phi_oplus, Phi_blocks, hP, hPY _ (by omega : t₁ ≤ B),
        hPY _ (by omega : t₂ ≤ B), hPY _ h12]
      have := hsup t₁ t₂ h1 h2 h12
      push_cast; nlinarith)
    (by rw [Phi_oplus, Phi_blocks, hP, hPY B le_rfl]; linarith)

lemma Phi_blkO {N : ℕ} (hN : 1 ≤ N) {t : ℕ} (ht : t ≤ 2 * N - 1) :
    Phi (2 * N - 1) (blkO N hN).M t = (2 / N : ℚ) * t :=
  Phi_lin (fun v h1 h2 => by rw [blkO_M hN v h1 h2, show (2 * N - 1) % 2 = 1 by omega]) ht

/-! ### Case (II), `B = 2N - 1` -/

/-- Case (II) with even `C`. -/
theorem lowerII_even {B N K C : ℕ} (hB : B + 1 = 2 * N) (hN : 1 ≤ N) (hK : 3 ≤ K)
    (hC1 : 2 * N ≤ C) (hCe : C % 2 = 0)
    (hC2 : C < K * N) (hC3 : K % 2 = 1 → C ≤ (K - 1) * N) :
    IsLower (K * (B + 1) - C) B K (1 - (4 * (B : ℚ) * C / ((B : ℚ) + 1) ^ 2) / K ^ 2) := by
  obtain rfl : B = 2 * N - 1 := by omega
  have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨q, r, hr, rfl⟩ := divmod_split (C := C) (c₀ := 2 * N) (s := 2 * N) (by omega) hC1
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hrE : r % 2 = 0 := by
    have : (q * (2 * N)) % 2 = 0 := by rw [Nat.mul_mod, show 2 * N % 2 = 0 by omega]; simp
    omega
  have eC : q * (2 * N) + (2 * N + r) = (2 * N + r) + q * (2 * N) := by ring
  rw [eC]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have hKK : 2 + 2 * q ≤ K := by
      by_contra hc
      have : K * N ≤ (2 * q + 1) * N := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    refine lin_assemble (by omega) q (blkO_Sums hN) (blkO_Len hN) (blkO_Le hN) (blkO_Sums hN)
      (blkO_Len hN) (blkO_Le hN) hKK (lam₀ := 2 / N) (lamY := 2 / N)
      (fun t ht => (Phi_blkO hN ht).le) (fun t ht => Phi_blkO hN ht) (le_of_eq ?_)
    push_cast [hBq]; field_simp; ring
  · obtain ⟨g, rfl⟩ : ∃ g, r = 2 * g := ⟨r / 2, by omega⟩
    obtain ⟨X, hS, hL, hB, hP⟩ := II_even (g := g) hN (by omega)
    have hKK : 4 + 2 * q ≤ K := by
      rcases Nat.mod_two_eq_zero_or_one K with hK2 | hK2
      · by_contra hc
        have : K * N ≤ (2 * q + 2) * N := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have h3 := hC3 hK2
        by_contra hc
        have : (K - 1) * N ≤ (2 * q + 2) * N := Nat.mul_le_mul_right _ (by omega)
        nlinarith
    refine lin_assemble (by omega) q hS hL hB (blkO_Sums hN) (blkO_Len hN) (blkO_Le hN) hKK
      (lam₀ := (2 * N + 2 * g : ℚ) / N ^ 2) (lamY := 2 / N)
      (fun t ht => (hP t ht).le) (fun t ht => Phi_blkO hN ht) (le_of_eq ?_)
    push_cast [hBq]; field_simp; ring

/-- Case (II) with odd `C`. -/
theorem lowerII_odd {B N K C : ℕ} (hB : B + 1 = 2 * N) (hN : 1 ≤ N) (hK : 3 ≤ K)
    (hC1 : 3 * N ≤ C) (hCo : C % 2 = 1)
    (hC2 : C < K * N) (hC3 : K % 2 = 0 → C ≤ (K - 1) * N) :
    IsLower (K * (B + 1) - C) B K (1 - (4 * (B : ℚ) * C / ((B : ℚ) + 1) ^ 2) / K ^ 2) := by
  obtain rfl : B = 2 * N - 1 := by omega
  have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨q, r, hr, rfl⟩ := divmod_split (C := C) (c₀ := 3 * N) (s := 2 * N) (by omega) hC1
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hq2 : (q * (2 * N)) % 2 = 0 := by rw [Nat.mul_mod, show 2 * N % 2 = 0 by omega]; simp
  have eC : q * (2 * N) + (3 * N + r) = (3 * N + r) + q * (2 * N) := by ring
  rw [eC]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
    obtain ⟨X, hS, -, hL, hB, hP⟩ := II_odd_o (m := k) (d := 0) (by omega)
    have hKK : 3 + 2 * q ≤ K := by
      by_contra hc
      have : K * (2 * k + 1) ≤ (2 * q + 2) * (2 * k + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    refine lin_assemble (by omega) q (hS.congr (by ring)) (hL rfl) hB (blkO_Sums hN)
      (blkO_Len hN) (blkO_Le hN) hKK (lam₀ := (3 * (2 * k + 1) : ℚ) / ((2 * k + 1 : ℕ) : ℚ) ^ 2)
      (lamY := 2 / ((2 * k + 1 : ℕ) : ℚ))
      (fun t ht => by rw [hP t ht]; push_cast; ring_nf; rfl) (fun t ht => Phi_blkO hN ht)
      (le_of_eq ?_)
    push_cast [hBq]; field_simp; ring
  · have hKK : 5 + 2 * q ≤ K := by
      rcases Nat.mod_two_eq_zero_or_one K with hK2 | hK2
      · have h3 := hC3 hK2
        by_contra hc
        have : (K - 1) * N ≤ (2 * q + 3) * N := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · by_contra hc
        have : K * N ≤ (2 * q + 3) * N := Nat.mul_le_mul_right _ (by omega)
        nlinarith
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d, r = 2 * d + 1 := ⟨r / 2, by omega⟩
      obtain ⟨X, hS, hL, hB, hP⟩ := II_odd_e (M := M) (d := d) (by omega) (by omega)
      refine lin_assemble (by omega) q (hS.congr (by ring)) hL hB (blkO_Sums hN)
        (blkO_Len hN) (blkO_Le hN) hKK
        (lam₀ := (3 * (2 * M) + 2 * d + 1 : ℚ) / ((2 * M : ℕ) : ℚ) ^ 2)
        (lamY := 2 / ((2 * M : ℕ) : ℚ)) (fun t ht => (hP t ht).le) (fun t ht => Phi_blkO hN ht)
        (le_of_eq ?_)
      push_cast [hBq]; field_simp; ring
    · obtain ⟨d, rfl⟩ : ∃ d, r = 2 * d := ⟨r / 2, by omega⟩
      obtain ⟨X, hS, hL, -, hB, hP⟩ := II_odd_o (m := M) (d := d) (by omega)
      refine lin_assemble (by omega) q hS hL hB (blkO_Sums hN)
        (blkO_Len hN) (blkO_Le hN) hKK
        (lam₀ := (3 * (2 * M + 1) + 2 * d : ℚ) / ((2 * M + 1 : ℕ) : ℚ) ^ 2)
        (lamY := 2 / ((2 * M + 1 : ℕ) : ℚ)) (fun t ht => (hP t ht).le)
        (fun t ht => Phi_blkO hN ht) (le_of_eq ?_)
      push_cast [hBq]; field_simp; ring

/-! ### Case (III), `C = B + 2` or `C = B + 4` -/

theorem lowerIII {B N K C : ℕ} (hB : B + 1 = 2 * N) (hK : 3 ≤ K) (hC : C = B + 2 ∨ C = B + 4)
    (hC3 : 2 * C < 3 * (B + 1)) :
    IsLower (K * (B + 1) - C) B K
      (1 - (4 * (((B : ℚ) - 2) * C + 3) / (((B : ℚ) - 1) * (B + 1))) / K ^ 2) := by
  obtain rfl : B = 2 * N - 1 := by omega
  have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hN1 : 1 ≤ N := by omega
  rw [show C = C + 0 * (2 * N) by ring]
  rcases hC with rfl | rfl
  · have hN : 2 ≤ N := by omega
    obtain ⟨X, hS, hL, hB', hP⟩ := III_a hN
    have h3 : (1 : ℚ) < N := by exact_mod_cast hN
    refine sup_assemble (by omega) 0 (hS.congr (by omega)) hL hB' (blkO_Sums hN1) (blkO_Len hN1)
      (blkO_Le hN1) (by omega) hP (fun t₁ t₂ h1 h2 h12 => Phi_Mab_sup hN _
        (by have : (0 : ℚ) < (N : ℚ) - 1 := by linarith
            positivity) h1 h2 h12)
      (fun t ht => Phi_blkO hN1 ht) (le_of_eq ?_)
    rw [Phi_Mab hN _ _ le_rfl]
    simp (disch := omega) only [ite_T]
    have : (N : ℚ) - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) + 2 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 2 ≠ 0 := by linarith
    push_cast [hBq]; field_simp; ring
  · have hN : 4 ≤ N := by omega
    obtain ⟨X, hS, hL, hB', hP⟩ := III_b hN
    have h3 : (4 : ℚ) ≤ N := by exact_mod_cast hN
    refine sup_assemble (by omega) 0 (hS.congr (by omega)) hL hB' (blkO_Sums hN1) (blkO_Len hN1)
      (blkO_Le hN1) (by omega) hP (fun t₁ t₂ h1 h2 h12 => Phi_Mlow_sup (by omega) _
        (by have : (0 : ℚ) ≤ (N : ℚ) - 3 := by linarith
            positivity) h1 h2 h12)
      (fun t ht => Phi_blkO hN1 ht) (le_of_eq ?_)
    rw [Phi_Mlow (by omega) _ _ le_rfl]
    simp (disch := omega) only [ite_T, ite_F]
    have : (N : ℚ) - 1 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    have : (2 * N - 1 - 1 : ℚ) ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) + 2 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 2 ≠ 0 := by linarith
    push_cast [hBq]
    rw [eq_div_iff (mul_ne_zero (by linarith) (by linarith))]
    field_simp; ring

/-! ### Case (IV) -/

theorem lowerIV {B N K C : ℕ} (hB : B + 1 = 2 * N) (hK : 3 ≤ K) (hCK : (C + K) % 2 = 1)
    (hC1 : (K - 1) * N < C) (hC2 : C < K * N) :
    IsLower (K * (B + 1) - C) B K
      (1 - (4 * (((B : ℚ) + 2) * C - ((K : ℚ) - 1)) / (((B : ℚ) + 1) * (B + 3))) / K ^ 2) := by
  obtain rfl : B = 2 * N - 1 := by omega
  have hBq : ((2 * N - 1 : ℕ) : ℚ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hC2
    · exact h
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN1
  rcases Nat.even_or_odd' K with ⟨j, rfl | rfl⟩
  · -- `K = 4 + 2j'`: Lemma 19 with `j'` blocks
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    set P := j' * (2 * N) with hP
    have e1 : (2 * (j' + 2) - 1) * N = 3 * N + P := by
      rw [show 2 * (j' + 2) - 1 = 3 + 2 * j' by omega, hP]; ring
    have e2 : 2 * (j' + 2) * N = 4 * N + P := by rw [hP]; ring
    rw [e1] at hC1; rw [e2] at hC2
    have hP2 : P % 2 = 0 := by rw [hP, Nat.mul_mod, show 2 * N % 2 = 0 by omega]; simp
    obtain ⟨h, hh, hC⟩ : ∃ h, 1 ≤ h ∧ C = 3 * N + h + P := ⟨C - P - 3 * N, by omega, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, N = h + 1 + 2 * m := ⟨(N - h - 1) / 2, by omega⟩
    obtain ⟨X, hS, hL, hB', hPX⟩ := IV_four (m := m) hh
    rw [← hm] at hS hB' hPX
    have hN2 : 2 ≤ N := by omega
    subst hC
    refine sup_assemble (by omega) j' (C₀ := 3 * N + h) hS hL hB' (blkO_Sums hN1) (blkO_Len hN1)
      (blkO_Le hN1) (by omega) hPX (fun t₁ t₂ h1 h2 h12 => by
        exact Phi_Mab_sup hN2 _ (by
          have : (2 : ℚ) ≤ N := by exact_mod_cast hN2
          have : (0 : ℚ) < (N : ℚ) ^ 2 - 1 := by nlinarith
          positivity) h1 h2 h12)
      (fun t ht => Phi_blkO hN1 ht) (le_of_eq ?_)
    rw [Phi_Mab hN2 _ _ le_rfl]
    simp (disch := omega) only [ite_T]
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN2
    have : (N : ℚ) - 1 ≠ 0 := by linarith
    have : (N : ℚ) + 1 ≠ 0 := by linarith
    have : (N : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    have : 2 * (N : ℚ) - 1 + 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 + 3 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) + 2 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 2 ≠ 0 := by linarith
    rw [hP]; push_cast [hBq]
    rw [eq_div_iff (mul_ne_zero (by linarith) (by linarith))]
    field_simp; ring
  · -- `K = 3 + 2j`: Lemma 18 with `j` blocks
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    set P := j' * (2 * N) with hP
    have e1 : (2 * (j' + 1) + 1 - 1) * N = 2 * N + P := by
      rw [show 2 * (j' + 1) + 1 - 1 = 2 + 2 * j' by omega, hP]; ring
    have e2 : (2 * (j' + 1) + 1) * N = 3 * N + P := by rw [hP]; ring
    rw [e1] at hC1; rw [e2] at hC2
    have hP2 : P % 2 = 0 := by rw [hP, Nat.mul_mod, show 2 * N % 2 = 0 by omega]; simp
    obtain ⟨g, hg, hC⟩ : ∃ g, 1 ≤ g ∧ C = 2 * N + 2 * g + P :=
      ⟨(C - P - 2 * N) / 2, by omega, by omega⟩
    obtain ⟨X, hS, hL, hB', hPX⟩ := IV_three (N := N) (g := g) hg (by omega)
    have hN2 : 2 ≤ N := by omega
    subst hC
    refine sup_assemble (by omega) j' (C₀ := 2 * N + 2 * g) hS hL hB' (blkO_Sums hN1)
      (blkO_Len hN1) (blkO_Le hN1) (by omega) hPX (fun t₁ t₂ h1 h2 h12 =>
        Phi_Mab_sup hN2 _ (by
          have : (2 : ℚ) ≤ N := by exact_mod_cast hN2
          have : (0 : ℚ) < (N : ℚ) ^ 2 - 1 := by nlinarith
          positivity) h1 h2 h12)
      (fun t ht => Phi_blkO hN1 ht) (le_of_eq ?_)
    rw [Phi_Mab hN2 _ _ le_rfl]
    simp (disch := omega) only [ite_T]
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN2
    have : (N : ℚ) - 1 ≠ 0 := by linarith
    have : (N : ℚ) + 1 ≠ 0 := by linarith
    have : (N : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    have : 2 * (N : ℚ) - 1 + 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 + 3 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 1 - 1 ≠ 0 := by linarith
    have : 2 * (N : ℚ) + 2 ≠ 0 := by linarith
    have : 2 * (N : ℚ) - 2 ≠ 0 := by linarith
    rw [hP]; push_cast [hBq]; field_simp; ring

/-! ### Proposition 21 and Theorem 11 -/

/-- Proposition 21: for `(A, B, K) ∈ 𝓡`, except in case (III) with `C ≥ B + 6`,
`v(A, B, K) ≥ 1 - D/K²`. -/
theorem prop21 {A B K : ℕ} (h : InR A B K)
    (hex : ¬ (B % 2 = 1 ∧ CC A B K % 2 = 1 ∧ 2 * CC A B K < 3 * ((B : ℤ) + 1) ∧
      (B : ℤ) + 6 ≤ CC A B K)) :
    IsLower A B K (1 - D11 A B K / K ^ 2) := by
  obtain ⟨hK, hCB, hcond⟩ := h
  obtain ⟨C, hCe⟩ : ∃ C : ℕ, CC A B K = C := ⟨(CC A B K).toNat, by omega⟩
  have hA : A = K * (B + 1) - C := by
    have h1 := hCe; unfold CC at h1
    have e : ((K * (B + 1) : ℕ) : ℤ) = K * ((B : ℤ) + 1) := by push_cast; ring
    omega
  unfold Cond2 at hcond
  unfold D11
  rw [hCe] at hcond hCB hex ⊢
  rw [hA]
  have hK1 : 1 ≤ K := by omega
  rcases Nat.even_or_odd' B with ⟨n, rfl | rfl⟩
  · rw [ite_T (by omega)] at hcond ⊢
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · push_cast at hcond; omega
      · exact hn
    have hc2 : 2 * C < K * (2 * n) := by exact_mod_cast hcond
    have := lowerI hn hK (by push_cast at hCB; omega) hc2
    convert this using 3; push_cast; ring
  · rw [ite_F (by omega)] at hcond ⊢
    have hB : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    have hc2 : C < K * (n + 1) := by
      have : 2 * C < K * (2 * n + 1 + 1) := by exact_mod_cast hcond
      nlinarith
    by_cases h3 : (C : ℤ) % 2 = 1 ∧ 2 * (C : ℤ) < 3 * (((2 * n + 1 : ℕ) : ℤ) + 1)
    · rw [ite_T h3]
      have hC : C = 2 * n + 1 + 2 ∨ C = 2 * n + 1 + 4 := by push_cast at hCB hex h3; omega
      have := lowerIII (C := C) hB hK hC (by push_cast at h3; omega)
      exact this
    rw [ite_F h3]
    by_cases h4 : ((C : ℤ) - K) % 2 = 1 ∧ ((K : ℤ) - 1) * (((2 * n + 1 : ℕ) : ℤ) + 1) < 2 * C
    · rw [ite_T h4]
      have hc1 : (K - 1) * (n + 1) < C := by
        have h4' := h4.2; push_cast at h4'
        zify [hK1]; nlinarith
      have := lowerIV (C := C) hB hK (by omega) hc1 hc2
      exact this
    rw [ite_F h4]
    have hnot : ((C : ℤ) - K) % 2 = 1 → C ≤ (K - 1) * (n + 1) := fun hp => by
      have h5 : ¬ (((K : ℤ) - 1) * (((2 * n + 1 : ℕ) : ℤ) + 1) < 2 * C) := fun h5 => h4 ⟨hp, h5⟩
      push_cast at h5
      zify [hK1]; nlinarith
    rcases Nat.mod_two_eq_zero_or_one C with hCp | hCp
    · have := lowerII_even (C := C) hB (by omega) hK (by push_cast at hCB; omega) hCp hc2
        (fun hKo => hnot (by omega))
      exact this
    · have h3N : 3 * (n + 1) ≤ C := by
        have : ¬ (2 * (C : ℤ) < 3 * (((2 * n + 1 : ℕ) : ℤ) + 1)) := fun h5 => h3 ⟨by omega, h5⟩
        push_cast at this; omega
      have := lowerII_odd (C := C) hB (by omega) hK h3N hCp hc2 (fun hKe => hnot (by omega))
      exact this

/-- Theorem 11 for `(A, B, K) ∈ 𝓡`, except in case (III) with `C ≥ B + 6`:
`v(A, B, K) = 1 - D/K²`. -/
theorem theorem11_partial {A B K : ℕ} (h : InR A B K)
    (hex : ¬ (B % 2 = 1 ∧ CC A B K % 2 = 1 ∧ 2 * CC A B K < 3 * ((B : ℤ) + 1) ∧
      (B : ℤ) + 6 ≤ CC A B K)) :
    IsValue A B K (1 - D11 A B K / K ^ 2) :=
  isValue_of (prop21 h hex) (prop12 h)

end Blotto
