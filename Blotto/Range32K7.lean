import Blotto.Range32K7Certs

/-!
# Theorem 32, `K = 7`, `A ≤ 24`

Every case of Theorem 5 of Dziubiński (2025) with `K = 7` and `A ≤ 24` (72 cases) has the
value `V*(A,B,7)`, and every case of his Theorem 2 in the same range (78 cases) has the value
given by the first two terms of the printed formula (15).
-/

namespace Blotto

namespace R32

theorem t5_7_0 (B : ℕ) (h : Thm5Hyp 0 B 7) :
    IsValue 0 B 7 (Vstar 0 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_1 (B : ℕ) (h : Thm5Hyp 1 B 7) :
    IsValue 1 B 7 (Vstar 1 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_2 (B : ℕ) (h : Thm5Hyp 2 B 7) :
    IsValue 2 B 7 (Vstar 2 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_3 (B : ℕ) (h : Thm5Hyp 3 B 7) :
    IsValue 3 B 7 (Vstar 3 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_4 (B : ℕ) (h : Thm5Hyp 4 B 7) :
    IsValue 4 B 7 (Vstar 4 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_5 (B : ℕ) (h : Thm5Hyp 5 B 7) :
    IsValue 5 B 7 (Vstar 5 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_6 (B : ℕ) (h : Thm5Hyp 6 B 7) :
    IsValue 6 B 7 (Vstar 6 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_7 (B : ℕ) (h : Thm5Hyp 7 B 7) :
    IsValue 7 B 7 (Vstar 7 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_8 (B : ℕ) (h : Thm5Hyp 8 B 7) :
    IsValue 8 B 7 (Vstar 8 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_8_3, v5_7_8_5, v5_7_8_7]

theorem t5_7_9 (B : ℕ) (h : Thm5Hyp 9 B 7) :
    IsValue 9 B 7 (Vstar 9 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_9_3, v5_7_9_5, v5_7_9_7]

theorem t5_7_10 (B : ℕ) (h : Thm5Hyp 10 B 7) :
    IsValue 10 B 7 (Vstar 10 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_10_3, v5_7_10_5, v5_7_10_7]

theorem t5_7_11 (B : ℕ) (h : Thm5Hyp 11 B 7) :
    IsValue 11 B 7 (Vstar 11 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_11_3, v5_7_11_5, v5_7_11_7]

theorem t5_7_12 (B : ℕ) (h : Thm5Hyp 12 B 7) :
    IsValue 12 B 7 (Vstar 12 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_12_3, v5_7_12_5, v5_7_12_7]

theorem t5_7_13 (B : ℕ) (h : Thm5Hyp 13 B 7) :
    IsValue 13 B 7 (Vstar 13 B 7) := by
  have h1 : 3 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 7 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_13_3, v5_7_13_5, v5_7_13_7]

theorem t5_7_14 (B : ℕ) (h : Thm5Hyp 14 B 7) :
    IsValue 14 B 7 (Vstar 14 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_15 (B : ℕ) (h : Thm5Hyp 15 B 7) :
    IsValue 15 B 7 (Vstar 15 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_15_5, v5_7_15_7, v5_7_15_9, v5_7_15_11, v5_7_15_13]

theorem t5_7_16 (B : ℕ) (h : Thm5Hyp 16 B 7) :
    IsValue 16 B 7 (Vstar 16 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_16_5, v5_7_16_7, v5_7_16_9, v5_7_16_11, v5_7_16_13]

theorem t5_7_17 (B : ℕ) (h : Thm5Hyp 17 B 7) :
    IsValue 17 B 7 (Vstar 17 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_17_5, v5_7_17_7, v5_7_17_9, v5_7_17_11, v5_7_17_13]

theorem t5_7_18 (B : ℕ) (h : Thm5Hyp 18 B 7) :
    IsValue 18 B 7 (Vstar 18 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_18_5, v5_7_18_7, v5_7_18_9, v5_7_18_11, v5_7_18_13]

theorem t5_7_19 (B : ℕ) (h : Thm5Hyp 19 B 7) :
    IsValue 19 B 7 (Vstar 19 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_19_5, v5_7_19_7, v5_7_19_9, v5_7_19_11, v5_7_19_13]

theorem t5_7_20 (B : ℕ) (h : Thm5Hyp 20 B 7) :
    IsValue 20 B 7 (Vstar 20 B 7) := by
  have h1 : 5 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 13 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_20_5, v5_7_20_7, v5_7_20_9, v5_7_20_11, v5_7_20_13]

theorem t5_7_21 (B : ℕ) (h : Thm5Hyp 21 B 7) :
    IsValue 21 B 7 (Vstar 21 B 7) := by
  exfalso; unfold Thm5Hyp at h; omega

theorem t5_7_22 (B : ℕ) (h : Thm5Hyp 22 B 7) :
    IsValue 22 B 7 (Vstar 22 B 7) := by
  have h1 : 7 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 21 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_22_7, v5_7_22_9, v5_7_22_11, v5_7_22_13, v5_7_22_15, v5_7_22_17, v5_7_22_19,
            v5_7_22_21]

theorem t5_7_23 (B : ℕ) (h : Thm5Hyp 23 B 7) :
    IsValue 23 B 7 (Vstar 23 B 7) := by
  have h1 : 7 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 21 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_23_7, v5_7_23_9, v5_7_23_11, v5_7_23_13, v5_7_23_15, v5_7_23_17, v5_7_23_19,
            v5_7_23_21]

theorem t5_7_24 (B : ℕ) (h : Thm5Hyp 24 B 7) :
    IsValue 24 B 7 (Vstar 24 B 7) := by
  have h1 : 7 ≤ B := by unfold Thm5Hyp at h; omega
  have h2 : B ≤ 21 := by unfold Thm5Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v5_7_24_7, v5_7_24_9, v5_7_24_11, v5_7_24_13, v5_7_24_15, v5_7_24_17, v5_7_24_19,
            v5_7_24_21]

theorem t2_7_0 (B : ℕ) (h : Thm2Hyp 0 B 7) :
    IsValue 0 B 7 (thm2Formula 0 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_1 (B : ℕ) (h : Thm2Hyp 1 B 7) :
    IsValue 1 B 7 (thm2Formula 1 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_2 (B : ℕ) (h : Thm2Hyp 2 B 7) :
    IsValue 2 B 7 (thm2Formula 2 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_3 (B : ℕ) (h : Thm2Hyp 3 B 7) :
    IsValue 3 B 7 (thm2Formula 3 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_4 (B : ℕ) (h : Thm2Hyp 4 B 7) :
    IsValue 4 B 7 (thm2Formula 4 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_5 (B : ℕ) (h : Thm2Hyp 5 B 7) :
    IsValue 5 B 7 (thm2Formula 5 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_6 (B : ℕ) (h : Thm2Hyp 6 B 7) :
    IsValue 6 B 7 (thm2Formula 6 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_7 (B : ℕ) (h : Thm2Hyp 7 B 7) :
    IsValue 7 B 7 (thm2Formula 7 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_8 (B : ℕ) (h : Thm2Hyp 8 B 7) :
    IsValue 8 B 7 (thm2Formula 8 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_8_2, v2_7_8_4, v2_7_8_6]

theorem t2_7_9 (B : ℕ) (h : Thm2Hyp 9 B 7) :
    IsValue 9 B 7 (thm2Formula 9 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_9_2, v2_7_9_4, v2_7_9_6]

theorem t2_7_10 (B : ℕ) (h : Thm2Hyp 10 B 7) :
    IsValue 10 B 7 (thm2Formula 10 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_10_2, v2_7_10_4, v2_7_10_6]

theorem t2_7_11 (B : ℕ) (h : Thm2Hyp 11 B 7) :
    IsValue 11 B 7 (thm2Formula 11 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_11_2, v2_7_11_4, v2_7_11_6]

theorem t2_7_12 (B : ℕ) (h : Thm2Hyp 12 B 7) :
    IsValue 12 B 7 (thm2Formula 12 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_12_2, v2_7_12_4, v2_7_12_6]

theorem t2_7_13 (B : ℕ) (h : Thm2Hyp 13 B 7) :
    IsValue 13 B 7 (thm2Formula 13 B 7) := by
  have h1 : 2 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 6 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_13_2, v2_7_13_4, v2_7_13_6]

theorem t2_7_14 (B : ℕ) (h : Thm2Hyp 14 B 7) :
    IsValue 14 B 7 (thm2Formula 14 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_15 (B : ℕ) (h : Thm2Hyp 15 B 7) :
    IsValue 15 B 7 (thm2Formula 15 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_15_4, v2_7_15_6, v2_7_15_8, v2_7_15_10, v2_7_15_12, v2_7_15_14]

theorem t2_7_16 (B : ℕ) (h : Thm2Hyp 16 B 7) :
    IsValue 16 B 7 (thm2Formula 16 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_16_4, v2_7_16_6, v2_7_16_8, v2_7_16_10, v2_7_16_12, v2_7_16_14]

theorem t2_7_17 (B : ℕ) (h : Thm2Hyp 17 B 7) :
    IsValue 17 B 7 (thm2Formula 17 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_17_4, v2_7_17_6, v2_7_17_8, v2_7_17_10, v2_7_17_12, v2_7_17_14]

theorem t2_7_18 (B : ℕ) (h : Thm2Hyp 18 B 7) :
    IsValue 18 B 7 (thm2Formula 18 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_18_4, v2_7_18_6, v2_7_18_8, v2_7_18_10, v2_7_18_12, v2_7_18_14]

theorem t2_7_19 (B : ℕ) (h : Thm2Hyp 19 B 7) :
    IsValue 19 B 7 (thm2Formula 19 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_19_4, v2_7_19_6, v2_7_19_8, v2_7_19_10, v2_7_19_12, v2_7_19_14]

theorem t2_7_20 (B : ℕ) (h : Thm2Hyp 20 B 7) :
    IsValue 20 B 7 (thm2Formula 20 B 7) := by
  have h1 : 4 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 14 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_20_4, v2_7_20_6, v2_7_20_8, v2_7_20_10, v2_7_20_12, v2_7_20_14]

theorem t2_7_21 (B : ℕ) (h : Thm2Hyp 21 B 7) :
    IsValue 21 B 7 (thm2Formula 21 B 7) := by
  exfalso; unfold Thm2Hyp at h; omega

theorem t2_7_22 (B : ℕ) (h : Thm2Hyp 22 B 7) :
    IsValue 22 B 7 (thm2Formula 22 B 7) := by
  have h1 : 6 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 20 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_22_6, v2_7_22_8, v2_7_22_10, v2_7_22_12, v2_7_22_14, v2_7_22_16, v2_7_22_18,
            v2_7_22_20]

theorem t2_7_23 (B : ℕ) (h : Thm2Hyp 23 B 7) :
    IsValue 23 B 7 (thm2Formula 23 B 7) := by
  have h1 : 6 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 20 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_23_6, v2_7_23_8, v2_7_23_10, v2_7_23_12, v2_7_23_14, v2_7_23_16, v2_7_23_18,
            v2_7_23_20]

theorem t2_7_24 (B : ℕ) (h : Thm2Hyp 24 B 7) :
    IsValue 24 B 7 (thm2Formula 24 B 7) := by
  have h1 : 6 ≤ B := by unfold Thm2Hyp at h; omega
  have h2 : B ≤ 20 := by unfold Thm2Hyp at h; omega
  interval_cases B
  all_goals try (exact absurd h (by decide))
  exacts [v2_7_24_6, v2_7_24_8, v2_7_24_10, v2_7_24_12, v2_7_24_14, v2_7_24_16, v2_7_24_18,
            v2_7_24_20]

end R32

/-- Theorem 32 for `K = 7`: for `A ≤ 24`, every case of Theorem 5 of Dziubiński (2025) has
the value `V*(A,B,7)`, and every case of his Theorem 2 has the value `thm2Formula A B 7`. -/
theorem thm32_K7 : ∀ A B, A ≤ 24 →
    (Thm5Hyp A B 7 → IsValue A B 7 (Vstar A B 7)) ∧
      (Thm2Hyp A B 7 → IsValue A B 7 (thm2Formula A B 7)) := by
  intro A B hA
  interval_cases A
  · exact ⟨R32.t5_7_0 B, R32.t2_7_0 B⟩
  · exact ⟨R32.t5_7_1 B, R32.t2_7_1 B⟩
  · exact ⟨R32.t5_7_2 B, R32.t2_7_2 B⟩
  · exact ⟨R32.t5_7_3 B, R32.t2_7_3 B⟩
  · exact ⟨R32.t5_7_4 B, R32.t2_7_4 B⟩
  · exact ⟨R32.t5_7_5 B, R32.t2_7_5 B⟩
  · exact ⟨R32.t5_7_6 B, R32.t2_7_6 B⟩
  · exact ⟨R32.t5_7_7 B, R32.t2_7_7 B⟩
  · exact ⟨R32.t5_7_8 B, R32.t2_7_8 B⟩
  · exact ⟨R32.t5_7_9 B, R32.t2_7_9 B⟩
  · exact ⟨R32.t5_7_10 B, R32.t2_7_10 B⟩
  · exact ⟨R32.t5_7_11 B, R32.t2_7_11 B⟩
  · exact ⟨R32.t5_7_12 B, R32.t2_7_12 B⟩
  · exact ⟨R32.t5_7_13 B, R32.t2_7_13 B⟩
  · exact ⟨R32.t5_7_14 B, R32.t2_7_14 B⟩
  · exact ⟨R32.t5_7_15 B, R32.t2_7_15 B⟩
  · exact ⟨R32.t5_7_16 B, R32.t2_7_16 B⟩
  · exact ⟨R32.t5_7_17 B, R32.t2_7_17 B⟩
  · exact ⟨R32.t5_7_18 B, R32.t2_7_18 B⟩
  · exact ⟨R32.t5_7_19 B, R32.t2_7_19 B⟩
  · exact ⟨R32.t5_7_20 B, R32.t2_7_20 B⟩
  · exact ⟨R32.t5_7_21 B, R32.t2_7_21 B⟩
  · exact ⟨R32.t5_7_22 B, R32.t2_7_22 B⟩
  · exact ⟨R32.t5_7_23 B, R32.t2_7_23 B⟩
  · exact ⟨R32.t5_7_24 B, R32.t2_7_24 B⟩

end Blotto
