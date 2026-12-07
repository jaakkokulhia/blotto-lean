import Blotto.Range32K8Certs

/-!
# Theorem 32, `K = 8`, `A ≤ 22`

Every case of Theorem 5 of Dziubiński (2025) with `K = 8` and `A ≤ 22` (57 cases) has the
value `V*(A,B,8)`, and every case of his Theorem 2 in the same range (70 cases) has the value
given by the first two terms of the printed formula (15).
-/

namespace Blotto

namespace R32

theorem t5_8_0 (B : ℕ) (h : Thm5Hyp 0 B 8) :
    IsValue 0 B 8 (Vstar 0 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_1 (B : ℕ) (h : Thm5Hyp 1 B 8) :
    IsValue 1 B 8 (Vstar 1 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_2 (B : ℕ) (h : Thm5Hyp 2 B 8) :
    IsValue 2 B 8 (Vstar 2 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_3 (B : ℕ) (h : Thm5Hyp 3 B 8) :
    IsValue 3 B 8 (Vstar 3 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_4 (B : ℕ) (h : Thm5Hyp 4 B 8) :
    IsValue 4 B 8 (Vstar 4 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_5 (B : ℕ) (h : Thm5Hyp 5 B 8) :
    IsValue 5 B 8 (Vstar 5 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_6 (B : ℕ) (h : Thm5Hyp 6 B 8) :
    IsValue 6 B 8 (Vstar 6 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_7 (B : ℕ) (h : Thm5Hyp 7 B 8) :
    IsValue 7 B 8 (Vstar 7 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_8 (B : ℕ) (h : Thm5Hyp 8 B 8) :
    IsValue 8 B 8 (Vstar 8 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_9 (B : ℕ) (h : Thm5Hyp 9 B 8) :
    IsValue 9 B 8 (Vstar 9 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_9_3, v5_8_9_5, v5_8_9_7]

theorem t5_8_10 (B : ℕ) (h : Thm5Hyp 10 B 8) :
    IsValue 10 B 8 (Vstar 10 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_10_3, v5_8_10_5, v5_8_10_7]

theorem t5_8_11 (B : ℕ) (h : Thm5Hyp 11 B 8) :
    IsValue 11 B 8 (Vstar 11 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_11_3, v5_8_11_5, v5_8_11_7]

theorem t5_8_12 (B : ℕ) (h : Thm5Hyp 12 B 8) :
    IsValue 12 B 8 (Vstar 12 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_12_3, v5_8_12_5, v5_8_12_7]

theorem t5_8_13 (B : ℕ) (h : Thm5Hyp 13 B 8) :
    IsValue 13 B 8 (Vstar 13 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_13_3, v5_8_13_5, v5_8_13_7]

theorem t5_8_14 (B : ℕ) (h : Thm5Hyp 14 B 8) :
    IsValue 14 B 8 (Vstar 14 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_14_3, v5_8_14_5, v5_8_14_7]

theorem t5_8_15 (B : ℕ) (h : Thm5Hyp 15 B 8) :
    IsValue 15 B 8 (Vstar 15 B 8) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_15_3, v5_8_15_5, v5_8_15_7]

theorem t5_8_16 (B : ℕ) (h : Thm5Hyp 16 B 8) :
    IsValue 16 B 8 (Vstar 16 B 8) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_8_17 (B : ℕ) (h : Thm5Hyp 17 B 8) :
    IsValue 17 B 8 (Vstar 17 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_17_5, v5_8_17_7, v5_8_17_9, v5_8_17_11, v5_8_17_13, v5_8_17_15]

theorem t5_8_18 (B : ℕ) (h : Thm5Hyp 18 B 8) :
    IsValue 18 B 8 (Vstar 18 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_18_5, v5_8_18_7, v5_8_18_9, v5_8_18_11, v5_8_18_13, v5_8_18_15]

theorem t5_8_19 (B : ℕ) (h : Thm5Hyp 19 B 8) :
    IsValue 19 B 8 (Vstar 19 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_19_5, v5_8_19_7, v5_8_19_9, v5_8_19_11, v5_8_19_13, v5_8_19_15]

theorem t5_8_20 (B : ℕ) (h : Thm5Hyp 20 B 8) :
    IsValue 20 B 8 (Vstar 20 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_20_5, v5_8_20_7, v5_8_20_9, v5_8_20_11, v5_8_20_13, v5_8_20_15]

theorem t5_8_21 (B : ℕ) (h : Thm5Hyp 21 B 8) :
    IsValue 21 B 8 (Vstar 21 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_21_5, v5_8_21_7, v5_8_21_9, v5_8_21_11, v5_8_21_13, v5_8_21_15]

theorem t5_8_22 (B : ℕ) (h : Thm5Hyp 22 B 8) :
    IsValue 22 B 8 (Vstar 22 B 8) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 15 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_8_22_5, v5_8_22_7, v5_8_22_9, v5_8_22_11, v5_8_22_13, v5_8_22_15]

theorem t2_8_0 (B : ℕ) (h : Thm2Hyp 0 B 8) :
    IsValue 0 B 8 (thm2Formula 0 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_1 (B : ℕ) (h : Thm2Hyp 1 B 8) :
    IsValue 1 B 8 (thm2Formula 1 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_2 (B : ℕ) (h : Thm2Hyp 2 B 8) :
    IsValue 2 B 8 (thm2Formula 2 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_3 (B : ℕ) (h : Thm2Hyp 3 B 8) :
    IsValue 3 B 8 (thm2Formula 3 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_4 (B : ℕ) (h : Thm2Hyp 4 B 8) :
    IsValue 4 B 8 (thm2Formula 4 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_5 (B : ℕ) (h : Thm2Hyp 5 B 8) :
    IsValue 5 B 8 (thm2Formula 5 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_6 (B : ℕ) (h : Thm2Hyp 6 B 8) :
    IsValue 6 B 8 (thm2Formula 6 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_7 (B : ℕ) (h : Thm2Hyp 7 B 8) :
    IsValue 7 B 8 (thm2Formula 7 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_8 (B : ℕ) (h : Thm2Hyp 8 B 8) :
    IsValue 8 B 8 (thm2Formula 8 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_9 (B : ℕ) (h : Thm2Hyp 9 B 8) :
    IsValue 9 B 8 (thm2Formula 9 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_9_2, v2_8_9_4, v2_8_9_6, v2_8_9_8]

theorem t2_8_10 (B : ℕ) (h : Thm2Hyp 10 B 8) :
    IsValue 10 B 8 (thm2Formula 10 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_10_2, v2_8_10_4, v2_8_10_6, v2_8_10_8]

theorem t2_8_11 (B : ℕ) (h : Thm2Hyp 11 B 8) :
    IsValue 11 B 8 (thm2Formula 11 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_11_2, v2_8_11_4, v2_8_11_6, v2_8_11_8]

theorem t2_8_12 (B : ℕ) (h : Thm2Hyp 12 B 8) :
    IsValue 12 B 8 (thm2Formula 12 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_12_2, v2_8_12_4, v2_8_12_6, v2_8_12_8]

theorem t2_8_13 (B : ℕ) (h : Thm2Hyp 13 B 8) :
    IsValue 13 B 8 (thm2Formula 13 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_13_2, v2_8_13_4, v2_8_13_6, v2_8_13_8]

theorem t2_8_14 (B : ℕ) (h : Thm2Hyp 14 B 8) :
    IsValue 14 B 8 (thm2Formula 14 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_14_2, v2_8_14_4, v2_8_14_6, v2_8_14_8]

theorem t2_8_15 (B : ℕ) (h : Thm2Hyp 15 B 8) :
    IsValue 15 B 8 (thm2Formula 15 B 8) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 8 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_15_2, v2_8_15_4, v2_8_15_6, v2_8_15_8]

theorem t2_8_16 (B : ℕ) (h : Thm2Hyp 16 B 8) :
    IsValue 16 B 8 (thm2Formula 16 B 8) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_8_17 (B : ℕ) (h : Thm2Hyp 17 B 8) :
    IsValue 17 B 8 (thm2Formula 17 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_17_4, v2_8_17_6, v2_8_17_8, v2_8_17_10, v2_8_17_12, v2_8_17_14, v2_8_17_16]

theorem t2_8_18 (B : ℕ) (h : Thm2Hyp 18 B 8) :
    IsValue 18 B 8 (thm2Formula 18 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_18_4, v2_8_18_6, v2_8_18_8, v2_8_18_10, v2_8_18_12, v2_8_18_14, v2_8_18_16]

theorem t2_8_19 (B : ℕ) (h : Thm2Hyp 19 B 8) :
    IsValue 19 B 8 (thm2Formula 19 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_19_4, v2_8_19_6, v2_8_19_8, v2_8_19_10, v2_8_19_12, v2_8_19_14, v2_8_19_16]

theorem t2_8_20 (B : ℕ) (h : Thm2Hyp 20 B 8) :
    IsValue 20 B 8 (thm2Formula 20 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_20_4, v2_8_20_6, v2_8_20_8, v2_8_20_10, v2_8_20_12, v2_8_20_14, v2_8_20_16]

theorem t2_8_21 (B : ℕ) (h : Thm2Hyp 21 B 8) :
    IsValue 21 B 8 (thm2Formula 21 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_21_4, v2_8_21_6, v2_8_21_8, v2_8_21_10, v2_8_21_12, v2_8_21_14, v2_8_21_16]

theorem t2_8_22 (B : ℕ) (h : Thm2Hyp 22 B 8) :
    IsValue 22 B 8 (thm2Formula 22 B 8) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 16 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_8_22_4, v2_8_22_6, v2_8_22_8, v2_8_22_10, v2_8_22_12, v2_8_22_14, v2_8_22_16]

end R32

/-- Theorem 32 for `K = 8`: for `A ≤ 22`, every case of Theorem 5 of Dziubiński (2025) has
the value `V*(A,B,8)`, and every case of his Theorem 2 has the value `thm2Formula A B 8`. -/
theorem thm32_K8 : ∀ A B, A ≤ 22 →
    (Thm5Hyp A B 8 → IsValue A B 8 (Vstar A B 8)) ∧
      (Thm2Hyp A B 8 → IsValue A B 8 (thm2Formula A B 8)) := by
  intro A B hA
  interval_cases A
  · exact ⟨R32.t5_8_0 B, R32.t2_8_0 B⟩
  · exact ⟨R32.t5_8_1 B, R32.t2_8_1 B⟩
  · exact ⟨R32.t5_8_2 B, R32.t2_8_2 B⟩
  · exact ⟨R32.t5_8_3 B, R32.t2_8_3 B⟩
  · exact ⟨R32.t5_8_4 B, R32.t2_8_4 B⟩
  · exact ⟨R32.t5_8_5 B, R32.t2_8_5 B⟩
  · exact ⟨R32.t5_8_6 B, R32.t2_8_6 B⟩
  · exact ⟨R32.t5_8_7 B, R32.t2_8_7 B⟩
  · exact ⟨R32.t5_8_8 B, R32.t2_8_8 B⟩
  · exact ⟨R32.t5_8_9 B, R32.t2_8_9 B⟩
  · exact ⟨R32.t5_8_10 B, R32.t2_8_10 B⟩
  · exact ⟨R32.t5_8_11 B, R32.t2_8_11 B⟩
  · exact ⟨R32.t5_8_12 B, R32.t2_8_12 B⟩
  · exact ⟨R32.t5_8_13 B, R32.t2_8_13 B⟩
  · exact ⟨R32.t5_8_14 B, R32.t2_8_14 B⟩
  · exact ⟨R32.t5_8_15 B, R32.t2_8_15 B⟩
  · exact ⟨R32.t5_8_16 B, R32.t2_8_16 B⟩
  · exact ⟨R32.t5_8_17 B, R32.t2_8_17 B⟩
  · exact ⟨R32.t5_8_18 B, R32.t2_8_18 B⟩
  · exact ⟨R32.t5_8_19 B, R32.t2_8_19 B⟩
  · exact ⟨R32.t5_8_20 B, R32.t2_8_20 B⟩
  · exact ⟨R32.t5_8_21 B, R32.t2_8_21 B⟩
  · exact ⟨R32.t5_8_22 B, R32.t2_8_22 B⟩

end Blotto
