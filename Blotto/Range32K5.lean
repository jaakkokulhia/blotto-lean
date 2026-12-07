import Blotto.Range32K5Cert1
import Blotto.Range32K5Cert2
import Blotto.Range32K5Cert3
import Blotto.Range32K5Cert4
import Blotto.Range32K5Cert5
import Blotto.Range32K5Cert6

/-!
# Theorem 32 for K = 5 (A ≤ 31)

Every case of Theorem 5 of Dziubiński (2025) with `K = 5` and `A ≤ 31` (105 cases) has the
value `V*(A,B,5)`, and every case of his Theorem 2 in the same range (114 cases) has the
value given by the first two terms of the printed formula (`thm2Formula`).  The certificates are
in `Range32K5Cert*.lean`.
-/

namespace Blotto

open R32K56

lemma thm5_cases_K5 (A B : ℕ) (hA : A ≤ 31) (h : Thm5Hyp A B 5) :
    (A = 6 ∧ B = 3) ∨
      (A = 6 ∧ B = 5) ∨
      (A = 7 ∧ B = 3) ∨
      (A = 7 ∧ B = 5) ∨
      (A = 8 ∧ B = 3) ∨
      (A = 8 ∧ B = 5) ∨
      (A = 9 ∧ B = 3) ∨
      (A = 9 ∧ B = 5) ∨
      (A = 11 ∧ B = 5) ∨
      (A = 11 ∧ B = 7) ∨
      (A = 11 ∧ B = 9) ∨
      (A = 12 ∧ B = 5) ∨
      (A = 12 ∧ B = 7) ∨
      (A = 12 ∧ B = 9) ∨
      (A = 13 ∧ B = 5) ∨
      (A = 13 ∧ B = 7) ∨
      (A = 13 ∧ B = 9) ∨
      (A = 14 ∧ B = 5) ∨
      (A = 14 ∧ B = 7) ∨
      (A = 14 ∧ B = 9) ∨
      (A = 16 ∧ B = 7) ∨
      (A = 16 ∧ B = 9) ∨
      (A = 16 ∧ B = 11) ∨
      (A = 16 ∧ B = 13) ∨
      (A = 16 ∧ B = 15) ∨
      (A = 17 ∧ B = 7) ∨
      (A = 17 ∧ B = 9) ∨
      (A = 17 ∧ B = 11) ∨
      (A = 17 ∧ B = 13) ∨
      (A = 17 ∧ B = 15) ∨
      (A = 18 ∧ B = 7) ∨
      (A = 18 ∧ B = 9) ∨
      (A = 18 ∧ B = 11) ∨
      (A = 18 ∧ B = 13) ∨
      (A = 18 ∧ B = 15) ∨
      (A = 19 ∧ B = 7) ∨
      (A = 19 ∧ B = 9) ∨
      (A = 19 ∧ B = 11) ∨
      (A = 19 ∧ B = 13) ∨
      (A = 19 ∧ B = 15) ∨
      (A = 21 ∧ B = 9) ∨
      (A = 21 ∧ B = 11) ∨
      (A = 21 ∧ B = 13) ∨
      (A = 21 ∧ B = 15) ∨
      (A = 21 ∧ B = 17) ∨
      (A = 21 ∧ B = 19) ∨
      (A = 22 ∧ B = 9) ∨
      (A = 22 ∧ B = 11) ∨
      (A = 22 ∧ B = 13) ∨
      (A = 22 ∧ B = 15) ∨
      (A = 22 ∧ B = 17) ∨
      (A = 22 ∧ B = 19) ∨
      (A = 23 ∧ B = 9) ∨
      (A = 23 ∧ B = 11) ∨
      (A = 23 ∧ B = 13) ∨
      (A = 23 ∧ B = 15) ∨
      (A = 23 ∧ B = 17) ∨
      (A = 23 ∧ B = 19) ∨
      (A = 24 ∧ B = 9) ∨
      (A = 24 ∧ B = 11) ∨
      (A = 24 ∧ B = 13) ∨
      (A = 24 ∧ B = 15) ∨
      (A = 24 ∧ B = 17) ∨
      (A = 24 ∧ B = 19) ∨
      (A = 26 ∧ B = 11) ∨
      (A = 26 ∧ B = 13) ∨
      (A = 26 ∧ B = 15) ∨
      (A = 26 ∧ B = 17) ∨
      (A = 26 ∧ B = 19) ∨
      (A = 26 ∧ B = 21) ∨
      (A = 26 ∧ B = 23) ∨
      (A = 26 ∧ B = 25) ∨
      (A = 27 ∧ B = 11) ∨
      (A = 27 ∧ B = 13) ∨
      (A = 27 ∧ B = 15) ∨
      (A = 27 ∧ B = 17) ∨
      (A = 27 ∧ B = 19) ∨
      (A = 27 ∧ B = 21) ∨
      (A = 27 ∧ B = 23) ∨
      (A = 27 ∧ B = 25) ∨
      (A = 28 ∧ B = 11) ∨
      (A = 28 ∧ B = 13) ∨
      (A = 28 ∧ B = 15) ∨
      (A = 28 ∧ B = 17) ∨
      (A = 28 ∧ B = 19) ∨
      (A = 28 ∧ B = 21) ∨
      (A = 28 ∧ B = 23) ∨
      (A = 28 ∧ B = 25) ∨
      (A = 29 ∧ B = 11) ∨
      (A = 29 ∧ B = 13) ∨
      (A = 29 ∧ B = 15) ∨
      (A = 29 ∧ B = 17) ∨
      (A = 29 ∧ B = 19) ∨
      (A = 29 ∧ B = 21) ∨
      (A = 29 ∧ B = 23) ∨
      (A = 29 ∧ B = 25) ∨
      (A = 31 ∧ B = 13) ∨
      (A = 31 ∧ B = 15) ∨
      (A = 31 ∧ B = 17) ∨
      (A = 31 ∧ B = 19) ∨
      (A = 31 ∧ B = 21) ∨
      (A = 31 ∧ B = 23) ∨
      (A = 31 ∧ B = 25) ∨
      (A = 31 ∧ B = 27) ∨
      (A = 31 ∧ B = 29) := by
  have key : ∀ A < 32, ∀ B < 32, Thm5Hyp A B 5 →
      ([(6, 3), (6, 5), (7, 3), (7, 5), (8, 3), (8, 5), (9, 3), (9, 5), (11, 5), (11, 7), (11, 9), (12, 5), (12, 7), (12, 9), (13, 5), (13, 7), (13, 9), (14, 5), (14, 7), (14, 9), (16, 7), (16, 9), (16, 11), (16, 13), (16, 15), (17, 7), (17, 9), (17, 11), (17, 13), (17, 15), (18, 7), (18, 9), (18, 11), (18, 13), (18, 15), (19, 7), (19, 9), (19, 11), (19, 13), (19, 15), (21, 9), (21, 11), (21, 13), (21, 15), (21, 17), (21, 19), (22, 9), (22, 11), (22, 13), (22, 15), (22, 17), (22, 19), (23, 9), (23, 11), (23, 13), (23, 15), (23, 17), (23, 19), (24, 9), (24, 11), (24, 13), (24, 15), (24, 17), (24, 19), (26, 11), (26, 13), (26, 15), (26, 17), (26, 19), (26, 21), (26, 23), (26, 25), (27, 11), (27, 13), (27, 15), (27, 17), (27, 19), (27, 21), (27, 23), (27, 25), (28, 11), (28, 13), (28, 15), (28, 17), (28, 19), (28, 21), (28, 23), (28, 25), (29, 11), (29, 13), (29, 15), (29, 17), (29, 19), (29, 21), (29, 23), (29, 25), (31, 13), (31, 15), (31, 17), (31, 19), (31, 21), (31, 23), (31, 25), (31, 27), (31, 29)] : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm5Hyp at h; have := Nat.mul_div_le A 5; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

lemma thm2_cases_K5 (A B : ℕ) (hA : A ≤ 31) (h : Thm2Hyp A B 5) :
    (A = 6 ∧ B = 2) ∨
      (A = 6 ∧ B = 4) ∨
      (A = 7 ∧ B = 2) ∨
      (A = 7 ∧ B = 4) ∨
      (A = 8 ∧ B = 2) ∨
      (A = 8 ∧ B = 4) ∨
      (A = 9 ∧ B = 2) ∨
      (A = 9 ∧ B = 4) ∨
      (A = 11 ∧ B = 4) ∨
      (A = 11 ∧ B = 6) ∨
      (A = 11 ∧ B = 8) ∨
      (A = 11 ∧ B = 10) ∨
      (A = 12 ∧ B = 4) ∨
      (A = 12 ∧ B = 6) ∨
      (A = 12 ∧ B = 8) ∨
      (A = 12 ∧ B = 10) ∨
      (A = 13 ∧ B = 4) ∨
      (A = 13 ∧ B = 6) ∨
      (A = 13 ∧ B = 8) ∨
      (A = 13 ∧ B = 10) ∨
      (A = 14 ∧ B = 4) ∨
      (A = 14 ∧ B = 6) ∨
      (A = 14 ∧ B = 8) ∨
      (A = 14 ∧ B = 10) ∨
      (A = 16 ∧ B = 6) ∨
      (A = 16 ∧ B = 8) ∨
      (A = 16 ∧ B = 10) ∨
      (A = 16 ∧ B = 12) ∨
      (A = 16 ∧ B = 14) ∨
      (A = 17 ∧ B = 6) ∨
      (A = 17 ∧ B = 8) ∨
      (A = 17 ∧ B = 10) ∨
      (A = 17 ∧ B = 12) ∨
      (A = 17 ∧ B = 14) ∨
      (A = 18 ∧ B = 6) ∨
      (A = 18 ∧ B = 8) ∨
      (A = 18 ∧ B = 10) ∨
      (A = 18 ∧ B = 12) ∨
      (A = 18 ∧ B = 14) ∨
      (A = 19 ∧ B = 6) ∨
      (A = 19 ∧ B = 8) ∨
      (A = 19 ∧ B = 10) ∨
      (A = 19 ∧ B = 12) ∨
      (A = 19 ∧ B = 14) ∨
      (A = 21 ∧ B = 8) ∨
      (A = 21 ∧ B = 10) ∨
      (A = 21 ∧ B = 12) ∨
      (A = 21 ∧ B = 14) ∨
      (A = 21 ∧ B = 16) ∨
      (A = 21 ∧ B = 18) ∨
      (A = 21 ∧ B = 20) ∨
      (A = 22 ∧ B = 8) ∨
      (A = 22 ∧ B = 10) ∨
      (A = 22 ∧ B = 12) ∨
      (A = 22 ∧ B = 14) ∨
      (A = 22 ∧ B = 16) ∨
      (A = 22 ∧ B = 18) ∨
      (A = 22 ∧ B = 20) ∨
      (A = 23 ∧ B = 8) ∨
      (A = 23 ∧ B = 10) ∨
      (A = 23 ∧ B = 12) ∨
      (A = 23 ∧ B = 14) ∨
      (A = 23 ∧ B = 16) ∨
      (A = 23 ∧ B = 18) ∨
      (A = 23 ∧ B = 20) ∨
      (A = 24 ∧ B = 8) ∨
      (A = 24 ∧ B = 10) ∨
      (A = 24 ∧ B = 12) ∨
      (A = 24 ∧ B = 14) ∨
      (A = 24 ∧ B = 16) ∨
      (A = 24 ∧ B = 18) ∨
      (A = 24 ∧ B = 20) ∨
      (A = 26 ∧ B = 10) ∨
      (A = 26 ∧ B = 12) ∨
      (A = 26 ∧ B = 14) ∨
      (A = 26 ∧ B = 16) ∨
      (A = 26 ∧ B = 18) ∨
      (A = 26 ∧ B = 20) ∨
      (A = 26 ∧ B = 22) ∨
      (A = 26 ∧ B = 24) ∨
      (A = 27 ∧ B = 10) ∨
      (A = 27 ∧ B = 12) ∨
      (A = 27 ∧ B = 14) ∨
      (A = 27 ∧ B = 16) ∨
      (A = 27 ∧ B = 18) ∨
      (A = 27 ∧ B = 20) ∨
      (A = 27 ∧ B = 22) ∨
      (A = 27 ∧ B = 24) ∨
      (A = 28 ∧ B = 10) ∨
      (A = 28 ∧ B = 12) ∨
      (A = 28 ∧ B = 14) ∨
      (A = 28 ∧ B = 16) ∨
      (A = 28 ∧ B = 18) ∨
      (A = 28 ∧ B = 20) ∨
      (A = 28 ∧ B = 22) ∨
      (A = 28 ∧ B = 24) ∨
      (A = 29 ∧ B = 10) ∨
      (A = 29 ∧ B = 12) ∨
      (A = 29 ∧ B = 14) ∨
      (A = 29 ∧ B = 16) ∨
      (A = 29 ∧ B = 18) ∨
      (A = 29 ∧ B = 20) ∨
      (A = 29 ∧ B = 22) ∨
      (A = 29 ∧ B = 24) ∨
      (A = 31 ∧ B = 12) ∨
      (A = 31 ∧ B = 14) ∨
      (A = 31 ∧ B = 16) ∨
      (A = 31 ∧ B = 18) ∨
      (A = 31 ∧ B = 20) ∨
      (A = 31 ∧ B = 22) ∨
      (A = 31 ∧ B = 24) ∨
      (A = 31 ∧ B = 26) ∨
      (A = 31 ∧ B = 28) ∨
      (A = 31 ∧ B = 30) := by
  have key : ∀ A < 32, ∀ B < 32, Thm2Hyp A B 5 →
      ([(6, 2), (6, 4), (7, 2), (7, 4), (8, 2), (8, 4), (9, 2), (9, 4), (11, 4), (11, 6), (11, 8), (11, 10), (12, 4), (12, 6), (12, 8), (12, 10), (13, 4), (13, 6), (13, 8), (13, 10), (14, 4), (14, 6), (14, 8), (14, 10), (16, 6), (16, 8), (16, 10), (16, 12), (16, 14), (17, 6), (17, 8), (17, 10), (17, 12), (17, 14), (18, 6), (18, 8), (18, 10), (18, 12), (18, 14), (19, 6), (19, 8), (19, 10), (19, 12), (19, 14), (21, 8), (21, 10), (21, 12), (21, 14), (21, 16), (21, 18), (21, 20), (22, 8), (22, 10), (22, 12), (22, 14), (22, 16), (22, 18), (22, 20), (23, 8), (23, 10), (23, 12), (23, 14), (23, 16), (23, 18), (23, 20), (24, 8), (24, 10), (24, 12), (24, 14), (24, 16), (24, 18), (24, 20), (26, 10), (26, 12), (26, 14), (26, 16), (26, 18), (26, 20), (26, 22), (26, 24), (27, 10), (27, 12), (27, 14), (27, 16), (27, 18), (27, 20), (27, 22), (27, 24), (28, 10), (28, 12), (28, 14), (28, 16), (28, 18), (28, 20), (28, 22), (28, 24), (29, 10), (29, 12), (29, 14), (29, 16), (29, 18), (29, 20), (29, 22), (29, 24), (31, 12), (31, 14), (31, 16), (31, 18), (31, 20), (31, 22), (31, 24), (31, 26), (31, 28), (31, 30)] : List (ℕ × ℕ)).contains (A, B) = true := by
    decide +kernel
  have hm := key A (by omega) B (by unfold Thm2Hyp at h; have := Nat.mul_div_le A 5; omega) h
  simpa only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] using hm

/-- Theorem 32 for `K = 5`: for `A ≤ 31`, every case of Theorem 5 of Dziubiński (2025) has the
value `V*(A,B,5)`, and every case of his Theorem 2 has the value of its formula. -/
theorem thm32_K5 : ∀ A B, A ≤ 31 →
    (Thm5Hyp A B 5 → IsValue A B 5 (Vstar A B 5)) ∧
      (Thm2Hyp A B 5 → IsValue A B 5 (thm2Formula A B 5)) := by
  intro A B hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases thm5_cases_K5 A B hA h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact K5.val_6_3
    · exact K5.val_6_5
    · exact K5.val_7_3
    · exact K5.val_7_5
    · exact K5.val_8_3
    · exact K5.val_8_5
    · exact K5.val_9_3
    · exact K5.val_9_5
    · exact K5.val_11_5
    · exact K5.val_11_7
    · exact K5.val_11_9
    · exact K5.val_12_5
    · exact K5.val_12_7
    · exact K5.val_12_9
    · exact K5.val_13_5
    · exact K5.val_13_7
    · exact K5.val_13_9
    · exact K5.val_14_5
    · exact K5.val_14_7
    · exact K5.val_14_9
    · exact K5.val_16_7
    · exact K5.val_16_9
    · exact K5.val_16_11
    · exact K5.val_16_13
    · exact K5.val_16_15
    · exact K5.val_17_7
    · exact K5.val_17_9
    · exact K5.val_17_11
    · exact K5.val_17_13
    · exact K5.val_17_15
    · exact K5.val_18_7
    · exact K5.val_18_9
    · exact K5.val_18_11
    · exact K5.val_18_13
    · exact K5.val_18_15
    · exact K5.val_19_7
    · exact K5.val_19_9
    · exact K5.val_19_11
    · exact K5.val_19_13
    · exact K5.val_19_15
    · exact K5.val_21_9
    · exact K5.val_21_11
    · exact K5.val_21_13
    · exact K5.val_21_15
    · exact K5.val_21_17
    · exact K5.val_21_19
    · exact K5.val_22_9
    · exact K5.val_22_11
    · exact K5.val_22_13
    · exact K5.val_22_15
    · exact K5.val_22_17
    · exact K5.val_22_19
    · exact K5.val_23_9
    · exact K5.val_23_11
    · exact K5.val_23_13
    · exact K5.val_23_15
    · exact K5.val_23_17
    · exact K5.val_23_19
    · exact K5.val_24_9
    · exact K5.val_24_11
    · exact K5.val_24_13
    · exact K5.val_24_15
    · exact K5.val_24_17
    · exact K5.val_24_19
    · exact K5.val_26_11
    · exact K5.val_26_13
    · exact K5.val_26_15
    · exact K5.val_26_17
    · exact K5.val_26_19
    · exact K5.val_26_21
    · exact K5.val_26_23
    · exact K5.val_26_25
    · exact K5.val_27_11
    · exact K5.val_27_13
    · exact K5.val_27_15
    · exact K5.val_27_17
    · exact K5.val_27_19
    · exact K5.val_27_21
    · exact K5.val_27_23
    · exact K5.val_27_25
    · exact K5.val_28_11
    · exact K5.val_28_13
    · exact K5.val_28_15
    · exact K5.val_28_17
    · exact K5.val_28_19
    · exact K5.val_28_21
    · exact K5.val_28_23
    · exact K5.val_28_25
    · exact K5.val_29_11
    · exact K5.val_29_13
    · exact K5.val_29_15
    · exact K5.val_29_17
    · exact K5.val_29_19
    · exact K5.val_29_21
    · exact K5.val_29_23
    · exact K5.val_29_25
    · exact K5.val_31_13
    · exact K5.val_31_15
    · exact K5.val_31_17
    · exact K5.val_31_19
    · exact K5.val_31_21
    · exact K5.val_31_23
    · exact K5.val_31_25
    · exact K5.val_31_27
    · exact K5.val_31_29
  · rcases thm2_cases_K5 A B hA h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact K5.val_6_2
    · exact K5.val_6_4
    · exact K5.val_7_2
    · exact K5.val_7_4
    · exact K5.val_8_2
    · exact K5.val_8_4
    · exact K5.val_9_2
    · exact K5.val_9_4
    · exact K5.val_11_4
    · exact K5.val_11_6
    · exact K5.val_11_8
    · exact K5.val_11_10
    · exact K5.val_12_4
    · exact K5.val_12_6
    · exact K5.val_12_8
    · exact K5.val_12_10
    · exact K5.val_13_4
    · exact K5.val_13_6
    · exact K5.val_13_8
    · exact K5.val_13_10
    · exact K5.val_14_4
    · exact K5.val_14_6
    · exact K5.val_14_8
    · exact K5.val_14_10
    · exact K5.val_16_6
    · exact K5.val_16_8
    · exact K5.val_16_10
    · exact K5.val_16_12
    · exact K5.val_16_14
    · exact K5.val_17_6
    · exact K5.val_17_8
    · exact K5.val_17_10
    · exact K5.val_17_12
    · exact K5.val_17_14
    · exact K5.val_18_6
    · exact K5.val_18_8
    · exact K5.val_18_10
    · exact K5.val_18_12
    · exact K5.val_18_14
    · exact K5.val_19_6
    · exact K5.val_19_8
    · exact K5.val_19_10
    · exact K5.val_19_12
    · exact K5.val_19_14
    · exact K5.val_21_8
    · exact K5.val_21_10
    · exact K5.val_21_12
    · exact K5.val_21_14
    · exact K5.val_21_16
    · exact K5.val_21_18
    · exact K5.val_21_20
    · exact K5.val_22_8
    · exact K5.val_22_10
    · exact K5.val_22_12
    · exact K5.val_22_14
    · exact K5.val_22_16
    · exact K5.val_22_18
    · exact K5.val_22_20
    · exact K5.val_23_8
    · exact K5.val_23_10
    · exact K5.val_23_12
    · exact K5.val_23_14
    · exact K5.val_23_16
    · exact K5.val_23_18
    · exact K5.val_23_20
    · exact K5.val_24_8
    · exact K5.val_24_10
    · exact K5.val_24_12
    · exact K5.val_24_14
    · exact K5.val_24_16
    · exact K5.val_24_18
    · exact K5.val_24_20
    · exact K5.val_26_10
    · exact K5.val_26_12
    · exact K5.val_26_14
    · exact K5.val_26_16
    · exact K5.val_26_18
    · exact K5.val_26_20
    · exact K5.val_26_22
    · exact K5.val_26_24
    · exact K5.val_27_10
    · exact K5.val_27_12
    · exact K5.val_27_14
    · exact K5.val_27_16
    · exact K5.val_27_18
    · exact K5.val_27_20
    · exact K5.val_27_22
    · exact K5.val_27_24
    · exact K5.val_28_10
    · exact K5.val_28_12
    · exact K5.val_28_14
    · exact K5.val_28_16
    · exact K5.val_28_18
    · exact K5.val_28_20
    · exact K5.val_28_22
    · exact K5.val_28_24
    · exact K5.val_29_10
    · exact K5.val_29_12
    · exact K5.val_29_14
    · exact K5.val_29_16
    · exact K5.val_29_18
    · exact K5.val_29_20
    · exact K5.val_29_22
    · exact K5.val_29_24
    · exact K5.val_31_12
    · exact K5.val_31_14
    · exact K5.val_31_16
    · exact K5.val_31_18
    · exact K5.val_31_20
    · exact K5.val_31_22
    · exact K5.val_31_24
    · exact K5.val_31_26
    · exact K5.val_31_28
    · exact K5.val_31_30

end Blotto
