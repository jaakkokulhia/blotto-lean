import Blotto.Range32K6Cert1
import Blotto.Range32K6Cert2
import Blotto.Range32K6Cert3
import Blotto.Range32K6Cert4
import Blotto.Range32K6Cert5
import Blotto.Range32K6Cert6
import Blotto.Range32K6Cert7

/-!
# Theorem 32 for K = 6 (A ≤ 27)

Every case of Theorem 5 of Dziubiński (2025) with `K = 6` and `A ≤ 27` (84 cases) has the
value `V*(A,B,6)`, and every case of his Theorem 2 in the same range (102 cases) has the
value given by the first two terms of the printed formula (`thm2Formula`).  The certificates are
in `Range32K6Cert*.lean`.
-/

namespace Blotto

open R32K56

lemma thm5_cases_K6 (A B : ℕ) (hA : A ≤ 27) (h : Thm5Hyp A B 6) :
    (A = 7 ∧ B = 3) ∨
      (A = 7 ∧ B = 5) ∨
      (A = 8 ∧ B = 3) ∨
      (A = 8 ∧ B = 5) ∨
      (A = 9 ∧ B = 3) ∨
      (A = 9 ∧ B = 5) ∨
      (A = 10 ∧ B = 3) ∨
      (A = 10 ∧ B = 5) ∨
      (A = 11 ∧ B = 3) ∨
      (A = 11 ∧ B = 5) ∨
      (A = 13 ∧ B = 5) ∨
      (A = 13 ∧ B = 7) ∨
      (A = 13 ∧ B = 9) ∨
      (A = 13 ∧ B = 11) ∨
      (A = 14 ∧ B = 5) ∨
      (A = 14 ∧ B = 7) ∨
      (A = 14 ∧ B = 9) ∨
      (A = 14 ∧ B = 11) ∨
      (A = 15 ∧ B = 5) ∨
      (A = 15 ∧ B = 7) ∨
      (A = 15 ∧ B = 9) ∨
      (A = 15 ∧ B = 11) ∨
      (A = 16 ∧ B = 5) ∨
      (A = 16 ∧ B = 7) ∨
      (A = 16 ∧ B = 9) ∨
      (A = 16 ∧ B = 11) ∨
      (A = 17 ∧ B = 5) ∨
      (A = 17 ∧ B = 7) ∨
      (A = 17 ∧ B = 9) ∨
      (A = 17 ∧ B = 11) ∨
      (A = 19 ∧ B = 7) ∨
      (A = 19 ∧ B = 9) ∨
      (A = 19 ∧ B = 11) ∨
      (A = 19 ∧ B = 13) ∨
      (A = 19 ∧ B = 15) ∨
      (A = 19 ∧ B = 17) ∨
      (A = 20 ∧ B = 7) ∨
      (A = 20 ∧ B = 9) ∨
      (A = 20 ∧ B = 11) ∨
      (A = 20 ∧ B = 13) ∨
      (A = 20 ∧ B = 15) ∨
      (A = 20 ∧ B = 17) ∨
      (A = 21 ∧ B = 7) ∨
      (A = 21 ∧ B = 9) ∨
      (A = 21 ∧ B = 11) ∨
      (A = 21 ∧ B = 13) ∨
      (A = 21 ∧ B = 15) ∨
      (A = 21 ∧ B = 17) ∨
      (A = 22 ∧ B = 7) ∨
      (A = 22 ∧ B = 9) ∨
      (A = 22 ∧ B = 11) ∨
      (A = 22 ∧ B = 13) ∨
      (A = 22 ∧ B = 15) ∨
      (A = 22 ∧ B = 17) ∨
      (A = 23 ∧ B = 7) ∨
      (A = 23 ∧ B = 9) ∨
      (A = 23 ∧ B = 11) ∨
      (A = 23 ∧ B = 13) ∨
      (A = 23 ∧ B = 15) ∨
      (A = 23 ∧ B = 17) ∨
      (A = 25 ∧ B = 9) ∨
      (A = 25 ∧ B = 11) ∨
      (A = 25 ∧ B = 13) ∨
      (A = 25 ∧ B = 15) ∨
      (A = 25 ∧ B = 17) ∨
      (A = 25 ∧ B = 19) ∨
      (A = 25 ∧ B = 21) ∨
      (A = 25 ∧ B = 23) ∨
      (A = 26 ∧ B = 9) ∨
      (A = 26 ∧ B = 11) ∨
      (A = 26 ∧ B = 13) ∨
      (A = 26 ∧ B = 15) ∨
      (A = 26 ∧ B = 17) ∨
      (A = 26 ∧ B = 19) ∨
      (A = 26 ∧ B = 21) ∨
      (A = 26 ∧ B = 23) ∨
      (A = 27 ∧ B = 9) ∨
      (A = 27 ∧ B = 11) ∨
      (A = 27 ∧ B = 13) ∨
      (A = 27 ∧ B = 15) ∨
      (A = 27 ∧ B = 17) ∨
      (A = 27 ∧ B = 19) ∨
      (A = 27 ∧ B = 21) ∨
      (A = 27 ∧ B = 23) := by
  have key : ∀ A < 28, ∀ B < 28, Thm5Hyp A B 6 →
      ([(7, 3), (7, 5), (8, 3), (8, 5), (9, 3), (9, 5), (10, 3), (10, 5), (11, 3), (11, 5), (13, 5), (13, 7), (13, 9), (13, 11), (14, 5), (14, 7), (14, 9), (14, 11), (15, 5), (15, 7), (15, 9), (15, 11), (16, 5), (16, 7), (16, 9), (16, 11), (17, 5), (17, 7), (17, 9), (17, 11), (19, 7), (19, 9), (19, 11), (19, 13), (19, 15), (19, 17), (20, 7), (20, 9), (20, 11), (20, 13), (20, 15), (20, 17), (21, 7), (21, 9), (21, 11), (21, 13), (21, 15), (21, 17), (22, 7), (22, 9), (22, 11), (22, 13), (22, 15), (22, 17), (23, 7), (23, 9), (23, 11), (23, 13), (23, 15), (23, 17), (25, 9), (25, 11), (25, 13), (25, 15), (25, 17), (25, 19), (25, 21), (25, 23), (26, 9), (26, 11), (26, 13), (26, 15), (26, 17), (26, 19), (26, 21), (26, 23), (27, 9), (27, 11), (27, 13), (27, 15), (27, 17), (27, 19), (27, 21), (27, 23)] : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm5Hyp at h; have := Nat.mul_div_le A 6; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

lemma thm2_cases_K6 (A B : ℕ) (hA : A ≤ 27) (h : Thm2Hyp A B 6) :
    (A = 7 ∧ B = 2) ∨
      (A = 7 ∧ B = 4) ∨
      (A = 7 ∧ B = 6) ∨
      (A = 8 ∧ B = 2) ∨
      (A = 8 ∧ B = 4) ∨
      (A = 8 ∧ B = 6) ∨
      (A = 9 ∧ B = 2) ∨
      (A = 9 ∧ B = 4) ∨
      (A = 9 ∧ B = 6) ∨
      (A = 10 ∧ B = 2) ∨
      (A = 10 ∧ B = 4) ∨
      (A = 10 ∧ B = 6) ∨
      (A = 11 ∧ B = 2) ∨
      (A = 11 ∧ B = 4) ∨
      (A = 11 ∧ B = 6) ∨
      (A = 13 ∧ B = 4) ∨
      (A = 13 ∧ B = 6) ∨
      (A = 13 ∧ B = 8) ∨
      (A = 13 ∧ B = 10) ∨
      (A = 13 ∧ B = 12) ∨
      (A = 14 ∧ B = 4) ∨
      (A = 14 ∧ B = 6) ∨
      (A = 14 ∧ B = 8) ∨
      (A = 14 ∧ B = 10) ∨
      (A = 14 ∧ B = 12) ∨
      (A = 15 ∧ B = 4) ∨
      (A = 15 ∧ B = 6) ∨
      (A = 15 ∧ B = 8) ∨
      (A = 15 ∧ B = 10) ∨
      (A = 15 ∧ B = 12) ∨
      (A = 16 ∧ B = 4) ∨
      (A = 16 ∧ B = 6) ∨
      (A = 16 ∧ B = 8) ∨
      (A = 16 ∧ B = 10) ∨
      (A = 16 ∧ B = 12) ∨
      (A = 17 ∧ B = 4) ∨
      (A = 17 ∧ B = 6) ∨
      (A = 17 ∧ B = 8) ∨
      (A = 17 ∧ B = 10) ∨
      (A = 17 ∧ B = 12) ∨
      (A = 19 ∧ B = 6) ∨
      (A = 19 ∧ B = 8) ∨
      (A = 19 ∧ B = 10) ∨
      (A = 19 ∧ B = 12) ∨
      (A = 19 ∧ B = 14) ∨
      (A = 19 ∧ B = 16) ∨
      (A = 19 ∧ B = 18) ∨
      (A = 20 ∧ B = 6) ∨
      (A = 20 ∧ B = 8) ∨
      (A = 20 ∧ B = 10) ∨
      (A = 20 ∧ B = 12) ∨
      (A = 20 ∧ B = 14) ∨
      (A = 20 ∧ B = 16) ∨
      (A = 20 ∧ B = 18) ∨
      (A = 21 ∧ B = 6) ∨
      (A = 21 ∧ B = 8) ∨
      (A = 21 ∧ B = 10) ∨
      (A = 21 ∧ B = 12) ∨
      (A = 21 ∧ B = 14) ∨
      (A = 21 ∧ B = 16) ∨
      (A = 21 ∧ B = 18) ∨
      (A = 22 ∧ B = 6) ∨
      (A = 22 ∧ B = 8) ∨
      (A = 22 ∧ B = 10) ∨
      (A = 22 ∧ B = 12) ∨
      (A = 22 ∧ B = 14) ∨
      (A = 22 ∧ B = 16) ∨
      (A = 22 ∧ B = 18) ∨
      (A = 23 ∧ B = 6) ∨
      (A = 23 ∧ B = 8) ∨
      (A = 23 ∧ B = 10) ∨
      (A = 23 ∧ B = 12) ∨
      (A = 23 ∧ B = 14) ∨
      (A = 23 ∧ B = 16) ∨
      (A = 23 ∧ B = 18) ∨
      (A = 25 ∧ B = 8) ∨
      (A = 25 ∧ B = 10) ∨
      (A = 25 ∧ B = 12) ∨
      (A = 25 ∧ B = 14) ∨
      (A = 25 ∧ B = 16) ∨
      (A = 25 ∧ B = 18) ∨
      (A = 25 ∧ B = 20) ∨
      (A = 25 ∧ B = 22) ∨
      (A = 25 ∧ B = 24) ∨
      (A = 26 ∧ B = 8) ∨
      (A = 26 ∧ B = 10) ∨
      (A = 26 ∧ B = 12) ∨
      (A = 26 ∧ B = 14) ∨
      (A = 26 ∧ B = 16) ∨
      (A = 26 ∧ B = 18) ∨
      (A = 26 ∧ B = 20) ∨
      (A = 26 ∧ B = 22) ∨
      (A = 26 ∧ B = 24) ∨
      (A = 27 ∧ B = 8) ∨
      (A = 27 ∧ B = 10) ∨
      (A = 27 ∧ B = 12) ∨
      (A = 27 ∧ B = 14) ∨
      (A = 27 ∧ B = 16) ∨
      (A = 27 ∧ B = 18) ∨
      (A = 27 ∧ B = 20) ∨
      (A = 27 ∧ B = 22) ∨
      (A = 27 ∧ B = 24) := by
  have key : ∀ A < 28, ∀ B < 28, Thm2Hyp A B 6 →
      ([(7, 2), (7, 4), (7, 6), (8, 2), (8, 4), (8, 6), (9, 2), (9, 4), (9, 6), (10, 2), (10, 4), (10, 6), (11, 2), (11, 4), (11, 6), (13, 4), (13, 6), (13, 8), (13, 10), (13, 12), (14, 4), (14, 6), (14, 8), (14, 10), (14, 12), (15, 4), (15, 6), (15, 8), (15, 10), (15, 12), (16, 4), (16, 6), (16, 8), (16, 10), (16, 12), (17, 4), (17, 6), (17, 8), (17, 10), (17, 12), (19, 6), (19, 8), (19, 10), (19, 12), (19, 14), (19, 16), (19, 18), (20, 6), (20, 8), (20, 10), (20, 12), (20, 14), (20, 16), (20, 18), (21, 6), (21, 8), (21, 10), (21, 12), (21, 14), (21, 16), (21, 18), (22, 6), (22, 8), (22, 10), (22, 12), (22, 14), (22, 16), (22, 18), (23, 6), (23, 8), (23, 10), (23, 12), (23, 14), (23, 16), (23, 18), (25, 8), (25, 10), (25, 12), (25, 14), (25, 16), (25, 18), (25, 20), (25, 22), (25, 24), (26, 8), (26, 10), (26, 12), (26, 14), (26, 16), (26, 18), (26, 20), (26, 22), (26, 24), (27, 8), (27, 10), (27, 12), (27, 14), (27, 16), (27, 18), (27, 20), (27, 22), (27, 24)] : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm2Hyp at h; have := Nat.mul_div_le A 6; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

/-- Theorem 32 for `K = 6`: for `A ≤ 27`, every case of Theorem 5 of Dziubiński (2025) has the
value `V*(A,B,6)`, and every case of his Theorem 2 has the value of its formula. -/
theorem thm32_K6 : ∀ A B, A ≤ 27 →
    (Thm5Hyp A B 6 → IsValue A B 6 (Vstar A B 6)) ∧
      (Thm2Hyp A B 6 → IsValue A B 6 (thm2Formula A B 6)) := by
  intro A B hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases thm5_cases_K6 A B hA h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact K6.val_7_3
    · exact K6.val_7_5
    · exact K6.val_8_3
    · exact K6.val_8_5
    · exact K6.val_9_3
    · exact K6.val_9_5
    · exact K6.val_10_3
    · exact K6.val_10_5
    · exact K6.val_11_3
    · exact K6.val_11_5
    · exact K6.val_13_5
    · exact K6.val_13_7
    · exact K6.val_13_9
    · exact K6.val_13_11
    · exact K6.val_14_5
    · exact K6.val_14_7
    · exact K6.val_14_9
    · exact K6.val_14_11
    · exact K6.val_15_5
    · exact K6.val_15_7
    · exact K6.val_15_9
    · exact K6.val_15_11
    · exact K6.val_16_5
    · exact K6.val_16_7
    · exact K6.val_16_9
    · exact K6.val_16_11
    · exact K6.val_17_5
    · exact K6.val_17_7
    · exact K6.val_17_9
    · exact K6.val_17_11
    · exact K6.val_19_7
    · exact K6.val_19_9
    · exact K6.val_19_11
    · exact K6.val_19_13
    · exact K6.val_19_15
    · exact K6.val_19_17
    · exact K6.val_20_7
    · exact K6.val_20_9
    · exact K6.val_20_11
    · exact K6.val_20_13
    · exact K6.val_20_15
    · exact K6.val_20_17
    · exact K6.val_21_7
    · exact K6.val_21_9
    · exact K6.val_21_11
    · exact K6.val_21_13
    · exact K6.val_21_15
    · exact K6.val_21_17
    · exact K6.val_22_7
    · exact K6.val_22_9
    · exact K6.val_22_11
    · exact K6.val_22_13
    · exact K6.val_22_15
    · exact K6.val_22_17
    · exact K6.val_23_7
    · exact K6.val_23_9
    · exact K6.val_23_11
    · exact K6.val_23_13
    · exact K6.val_23_15
    · exact K6.val_23_17
    · exact K6.val_25_9
    · exact K6.val_25_11
    · exact K6.val_25_13
    · exact K6.val_25_15
    · exact K6.val_25_17
    · exact K6.val_25_19
    · exact K6.val_25_21
    · exact K6.val_25_23
    · exact K6.val_26_9
    · exact K6.val_26_11
    · exact K6.val_26_13
    · exact K6.val_26_15
    · exact K6.val_26_17
    · exact K6.val_26_19
    · exact K6.val_26_21
    · exact K6.val_26_23
    · exact K6.val_27_9
    · exact K6.val_27_11
    · exact K6.val_27_13
    · exact K6.val_27_15
    · exact K6.val_27_17
    · exact K6.val_27_19
    · exact K6.val_27_21
    · exact K6.val_27_23
  · rcases thm2_cases_K6 A B hA h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact K6.val_7_2
    · exact K6.val_7_4
    · exact K6.val_7_6
    · exact K6.val_8_2
    · exact K6.val_8_4
    · exact K6.val_8_6
    · exact K6.val_9_2
    · exact K6.val_9_4
    · exact K6.val_9_6
    · exact K6.val_10_2
    · exact K6.val_10_4
    · exact K6.val_10_6
    · exact K6.val_11_2
    · exact K6.val_11_4
    · exact K6.val_11_6
    · exact K6.val_13_4
    · exact K6.val_13_6
    · exact K6.val_13_8
    · exact K6.val_13_10
    · exact K6.val_13_12
    · exact K6.val_14_4
    · exact K6.val_14_6
    · exact K6.val_14_8
    · exact K6.val_14_10
    · exact K6.val_14_12
    · exact K6.val_15_4
    · exact K6.val_15_6
    · exact K6.val_15_8
    · exact K6.val_15_10
    · exact K6.val_15_12
    · exact K6.val_16_4
    · exact K6.val_16_6
    · exact K6.val_16_8
    · exact K6.val_16_10
    · exact K6.val_16_12
    · exact K6.val_17_4
    · exact K6.val_17_6
    · exact K6.val_17_8
    · exact K6.val_17_10
    · exact K6.val_17_12
    · exact K6.val_19_6
    · exact K6.val_19_8
    · exact K6.val_19_10
    · exact K6.val_19_12
    · exact K6.val_19_14
    · exact K6.val_19_16
    · exact K6.val_19_18
    · exact K6.val_20_6
    · exact K6.val_20_8
    · exact K6.val_20_10
    · exact K6.val_20_12
    · exact K6.val_20_14
    · exact K6.val_20_16
    · exact K6.val_20_18
    · exact K6.val_21_6
    · exact K6.val_21_8
    · exact K6.val_21_10
    · exact K6.val_21_12
    · exact K6.val_21_14
    · exact K6.val_21_16
    · exact K6.val_21_18
    · exact K6.val_22_6
    · exact K6.val_22_8
    · exact K6.val_22_10
    · exact K6.val_22_12
    · exact K6.val_22_14
    · exact K6.val_22_16
    · exact K6.val_22_18
    · exact K6.val_23_6
    · exact K6.val_23_8
    · exact K6.val_23_10
    · exact K6.val_23_12
    · exact K6.val_23_14
    · exact K6.val_23_16
    · exact K6.val_23_18
    · exact K6.val_25_8
    · exact K6.val_25_10
    · exact K6.val_25_12
    · exact K6.val_25_14
    · exact K6.val_25_16
    · exact K6.val_25_18
    · exact K6.val_25_20
    · exact K6.val_25_22
    · exact K6.val_25_24
    · exact K6.val_26_8
    · exact K6.val_26_10
    · exact K6.val_26_12
    · exact K6.val_26_14
    · exact K6.val_26_16
    · exact K6.val_26_18
    · exact K6.val_26_20
    · exact K6.val_26_22
    · exact K6.val_26_24
    · exact K6.val_27_8
    · exact K6.val_27_10
    · exact K6.val_27_12
    · exact K6.val_27_14
    · exact K6.val_27_16
    · exact K6.val_27_18
    · exact K6.val_27_20
    · exact K6.val_27_22
    · exact K6.val_27_24

end Blotto
