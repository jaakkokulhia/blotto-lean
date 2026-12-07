import Blotto.Defs

/-!
# Item B2: the range (1) is covered by Theorems 7 and 11 (Section 3)

With `C = K(B+1) - A` and `ℓ = A - (K-1)(B+1) = B + 1 - C`, every game in the range
`⌊A/K⌋ + 1 ≤ B ≤ 2(⌈A/K⌉ - 1) - 1` satisfies the hypotheses of Theorem 7 (`ℓ ≥ 1`, `B ≥ ℓ + 1`,
and not `K ≥ 3`, `ℓ = 1`, `B = 3`) or those of Theorem 11 (`ℓ ≤ 0` and `(A,B,K) ∈ 𝓡`).
-/

namespace Blotto

/-- `ℓ = A - (K-1)(B+1)`. -/
def ell (A B K : ℕ) : ℤ := A - ((K : ℤ) - 1) * (B + 1)

/-- `C = K(B+1) - A`. -/
def CC (A B K : ℕ) : ℤ := K * ((B : ℤ) + 1) - A

/-- The range (1): `⌊A/K⌋ + 1 ≤ B ≤ 2(⌈A/K⌉ - 1) - 1`. -/
def InRange (A B K : ℕ) : Prop :=
  ⌊(A : ℚ) / K⌋ + 1 ≤ B ∧ (B : ℤ) ≤ 2 * (⌈(A : ℚ) / K⌉ - 1) - 1

/-- Condition (2): `2C < KB` for even `B`, `2C < K(B+1)` for odd `B`. -/
def Cond2 (A B K : ℕ) : Prop :=
  if B % 2 = 0 then 2 * CC A B K < K * (B : ℤ) else 2 * CC A B K < K * ((B : ℤ) + 1)

/-- The set `𝓡`: `K ≥ 3`, `C ≥ B + 1` and condition (2). -/
def InR (A B K : ℕ) : Prop := 3 ≤ K ∧ (B : ℤ) + 1 ≤ CC A B K ∧ Cond2 A B K

/-- The hypotheses of Theorem 7. -/
def Thm7Hyp (A B K : ℕ) : Prop :=
  2 ≤ K ∧ 1 ≤ ell A B K ∧ ell A B K + 1 ≤ B ∧ ¬ (3 ≤ K ∧ ell A B K = 1 ∧ B = 3)

/-- Section 3: every game of the range (1) satisfies the hypotheses of Theorem 7 or those of
Theorem 11. -/
theorem range_covered {A B K : ℕ} (hK : 2 ≤ K) (hB : 1 ≤ B) (hAB : B < A)
    (h : InRange A B K) : Thm7Hyp A B K ∨ (ell A B K ≤ 0 ∧ InR A B K) := by
  obtain ⟨h1, h2⟩ := h
  have hK0 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
  -- The lower bound: `A < KB`.
  have lower : (A : ℤ) < K * B := by
    have hf : ⌊(A : ℚ) / K⌋ < (B : ℤ) := by omega
    have : (A : ℚ) / K < ((B : ℤ) : ℚ) := Int.floor_lt.1 hf
    push_cast at this
    rw [div_lt_iff₀ hK0] at this
    have : (A : ℚ) < (K * B : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- The upper bound: `K(t - 1) < A` with `t = ⌈A/K⌉` and `B + 3 ≤ 2t`.
  set t := ⌈(A : ℚ) / K⌉
  have ht : (t - 1) * (K : ℤ) < A := by
    have : (t : ℚ) - 1 < A / K := by linarith [Int.ceil_lt_add_one ((A : ℚ) / K)]
    rw [lt_div_iff₀ hK0] at this
    have : (((t - 1) * K : ℤ) : ℚ) < A := by push_cast; linarith
    exact_mod_cast this
  clear_value t
  have hK' : (2 : ℤ) ≤ K := by exact_mod_cast hK
  unfold Thm7Hyp InR Cond2 ell CC
  rcases Nat.even_or_odd' B with ⟨b, rfl | rfl⟩
  · -- `B = 2b`: then `b + 1 ≤ t - 1` and `2A > K(B+2)`.
    have hb : (b : ℤ) + 1 ≤ t - 1 := by push_cast at h2; omega
    have := mul_le_mul_of_nonneg_left hb (by omega : (0 : ℤ) ≤ K)
    have hpar : (2 * b) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte]
    push_cast at lower ⊢
    rcases Nat.lt_or_ge K 3 with hK3 | hK3
    · obtain rfl : K = 2 := by omega
      left; push_cast at *; refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> omega
    · have hK3' : (3 : ℤ) ≤ K := by exact_mod_cast hK3
      by_cases hl : (1 : ℤ) ≤ A - (K - 1) * (2 * b + 1)
      · left
        refine ⟨hK, hl, by nlinarith, fun ⟨_, _, h3⟩ => by omega⟩
      · right
        refine ⟨by linarith, hK3, by nlinarith, by nlinarith⟩
  · -- `B = 2b + 1`: then `b + 1 ≤ t - 1` and `2A > K(B+1)`.
    have hb : (b : ℤ) + 1 ≤ t - 1 := by push_cast at h2; omega
    have := mul_le_mul_of_nonneg_left hb (by omega : (0 : ℤ) ≤ K)
    have hpar : ¬ (2 * b + 1) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte]
    push_cast at lower ⊢
    rcases Nat.lt_or_ge K 3 with hK3 | hK3
    · obtain rfl : K = 2 := by omega
      left; push_cast at *; refine ⟨by norm_num, by linarith, by linarith, by simp⟩
    · have hK3' : (3 : ℤ) ≤ K := by exact_mod_cast hK3
      by_cases hl : (1 : ℤ) ≤ A - (K - 1) * (2 * b + 1 + 1)
      · left
        refine ⟨hK, hl, by nlinarith, fun ⟨_, h4, h3⟩ => ?_⟩
        obtain rfl : b = 1 := by omega
        push_cast at *
        omega
      · right
        refine ⟨by linarith, hK3, by nlinarith, by nlinarith⟩

end Blotto
