import Blotto.Range32K3Data1
import Blotto.Range32K3Data2
import Blotto.Range32K3Data3
import Blotto.Range32K3Data4
import Blotto.Range32K3Data5
import Blotto.Range32K3Data6

/-!
# Theorem 32 for `K = 3`

For `K = 3` and `A ≤ 49`: every case of Theorem 5 of Dziubiński (2025) has the value `V*(A,B,3)`,
and every case of his Theorem 2 has the value given by the first two terms of the printed formula
(15) (`thm2Formula`).  The certificates are in `Range32K3Data*.lean`; here they are assembled,
`A` by `A`.  Also: there are 130 cases of Theorem 5 and 151 of Theorem 2 in this range, and in every
case of Theorem 5 with `K = 3` (where `2R ≠ K` always) the printed formula differs from `V*`, so
that it is not the value.
-/

namespace Blotto.R32K3

theorem t5_0 : ∀ B, Thm5Hyp 0 B 3 → IsValue 0 B 3 (Vstar 0 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_0 : ∀ B, Thm2Hyp 0 B 3 → IsValue 0 B 3 (thm2Formula 0 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_1 : ∀ B, Thm5Hyp 1 B 3 → IsValue 1 B 3 (Vstar 1 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_1 : ∀ B, Thm2Hyp 1 B 3 → IsValue 1 B 3 (thm2Formula 1 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_2 : ∀ B, Thm5Hyp 2 B 3 → IsValue 2 B 3 (Vstar 2 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_2 : ∀ B, Thm2Hyp 2 B 3 → IsValue 2 B 3 (thm2Formula 2 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_3 : ∀ B, Thm5Hyp 3 B 3 → IsValue 3 B 3 (Vstar 3 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_3 : ∀ B, Thm2Hyp 3 B 3 → IsValue 3 B 3 (thm2Formula 3 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_4 : ∀ B, Thm5Hyp 4 B 3 → IsValue 4 B 3 (Vstar 4 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 3 := by omega
  rcases hB with rfl
  · exact c_4_3

theorem t2_4 : ∀ B, Thm2Hyp 4 B 3 → IsValue 4 B 3 (thm2Formula 4 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 2 := by omega
  rcases hB with rfl
  · exact c_4_2

theorem t5_5 : ∀ B, Thm5Hyp 5 B 3 → IsValue 5 B 3 (Vstar 5 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 3 := by omega
  rcases hB with rfl
  · exact c_5_3

theorem t2_5 : ∀ B, Thm2Hyp 5 B 3 → IsValue 5 B 3 (thm2Formula 5 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 2 := by omega
  rcases hB with rfl
  · exact c_5_2

theorem t5_6 : ∀ B, Thm5Hyp 6 B 3 → IsValue 6 B 3 (Vstar 6 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_6 : ∀ B, Thm2Hyp 6 B 3 → IsValue 6 B 3 (thm2Formula 6 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_7 : ∀ B, Thm5Hyp 7 B 3 → IsValue 7 B 3 (Vstar 7 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_7 : ∀ B, Thm2Hyp 7 B 3 → IsValue 7 B 3 (thm2Formula 7 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 4 ∨ B = 6 := by omega
  rcases hB with rfl | rfl
  · exact c_7_4
  · exact c_7_6

theorem t5_8 : ∀ B, Thm5Hyp 8 B 3 → IsValue 8 B 3 (Vstar 8 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 5 := by omega
  rcases hB with rfl
  · exact c_8_5

theorem t2_8 : ∀ B, Thm2Hyp 8 B 3 → IsValue 8 B 3 (thm2Formula 8 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 4 ∨ B = 6 := by omega
  rcases hB with rfl | rfl
  · exact c_8_4
  · exact c_8_6

theorem t5_9 : ∀ B, Thm5Hyp 9 B 3 → IsValue 9 B 3 (Vstar 9 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_9 : ∀ B, Thm2Hyp 9 B 3 → IsValue 9 B 3 (thm2Formula 9 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_10 : ∀ B, Thm5Hyp 10 B 3 → IsValue 10 B 3 (Vstar 10 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 7 ∨ B = 9 := by omega
  rcases hB with rfl | rfl
  · exact c_10_7
  · exact c_10_9

theorem t2_10 : ∀ B, Thm2Hyp 10 B 3 → IsValue 10 B 3 (thm2Formula 10 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 6 ∨ B = 8 := by omega
  rcases hB with rfl | rfl
  · exact c_10_6
  · exact c_10_8

theorem t5_11 : ∀ B, Thm5Hyp 11 B 3 → IsValue 11 B 3 (Vstar 11 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 7 ∨ B = 9 := by omega
  rcases hB with rfl | rfl
  · exact c_11_7
  · exact c_11_9

theorem t2_11 : ∀ B, Thm2Hyp 11 B 3 → IsValue 11 B 3 (thm2Formula 11 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 6 ∨ B = 8 := by omega
  rcases hB with rfl | rfl
  · exact c_11_6
  · exact c_11_8

theorem t5_12 : ∀ B, Thm5Hyp 12 B 3 → IsValue 12 B 3 (Vstar 12 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_12 : ∀ B, Thm2Hyp 12 B 3 → IsValue 12 B 3 (thm2Formula 12 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_13 : ∀ B, Thm5Hyp 13 B 3 → IsValue 13 B 3 (Vstar 13 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_13 : ∀ B, Thm2Hyp 13 B 3 → IsValue 13 B 3 (thm2Formula 13 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 8 ∨ B = 10 ∨ B = 12 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_13_8
  · exact c_13_10
  · exact c_13_12

theorem t5_14 : ∀ B, Thm5Hyp 14 B 3 → IsValue 14 B 3 (Vstar 14 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 9 ∨ B = 11 := by omega
  rcases hB with rfl | rfl
  · exact c_14_9
  · exact c_14_11

theorem t2_14 : ∀ B, Thm2Hyp 14 B 3 → IsValue 14 B 3 (thm2Formula 14 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 8 ∨ B = 10 ∨ B = 12 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_14_8
  · exact c_14_10
  · exact c_14_12

theorem t5_15 : ∀ B, Thm5Hyp 15 B 3 → IsValue 15 B 3 (Vstar 15 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_15 : ∀ B, Thm2Hyp 15 B 3 → IsValue 15 B 3 (thm2Formula 15 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_16 : ∀ B, Thm5Hyp 16 B 3 → IsValue 16 B 3 (Vstar 16 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 11 ∨ B = 13 ∨ B = 15 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_16_11
  · exact c_16_13
  · exact c_16_15

theorem t2_16 : ∀ B, Thm2Hyp 16 B 3 → IsValue 16 B 3 (thm2Formula 16 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 10 ∨ B = 12 ∨ B = 14 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_16_10
  · exact c_16_12
  · exact c_16_14

theorem t5_17 : ∀ B, Thm5Hyp 17 B 3 → IsValue 17 B 3 (Vstar 17 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 11 ∨ B = 13 ∨ B = 15 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_17_11
  · exact c_17_13
  · exact c_17_15

theorem t2_17 : ∀ B, Thm2Hyp 17 B 3 → IsValue 17 B 3 (thm2Formula 17 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 10 ∨ B = 12 ∨ B = 14 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_17_10
  · exact c_17_12
  · exact c_17_14

theorem t5_18 : ∀ B, Thm5Hyp 18 B 3 → IsValue 18 B 3 (Vstar 18 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_18 : ∀ B, Thm2Hyp 18 B 3 → IsValue 18 B 3 (thm2Formula 18 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_19 : ∀ B, Thm5Hyp 19 B 3 → IsValue 19 B 3 (Vstar 19 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_19 : ∀ B, Thm2Hyp 19 B 3 → IsValue 19 B 3 (thm2Formula 19 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 12 ∨ B = 14 ∨ B = 16 ∨ B = 18 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_19_12
  · exact c_19_14
  · exact c_19_16
  · exact c_19_18

theorem t5_20 : ∀ B, Thm5Hyp 20 B 3 → IsValue 20 B 3 (Vstar 20 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 13 ∨ B = 15 ∨ B = 17 := by omega
  rcases hB with rfl | rfl | rfl
  · exact c_20_13
  · exact c_20_15
  · exact c_20_17

theorem t2_20 : ∀ B, Thm2Hyp 20 B 3 → IsValue 20 B 3 (thm2Formula 20 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 12 ∨ B = 14 ∨ B = 16 ∨ B = 18 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_20_12
  · exact c_20_14
  · exact c_20_16
  · exact c_20_18

theorem t5_21 : ∀ B, Thm5Hyp 21 B 3 → IsValue 21 B 3 (Vstar 21 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_21 : ∀ B, Thm2Hyp 21 B 3 → IsValue 21 B 3 (thm2Formula 21 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_22 : ∀ B, Thm5Hyp 22 B 3 → IsValue 22 B 3 (Vstar 22 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 15 ∨ B = 17 ∨ B = 19 ∨ B = 21 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_22_15
  · exact c_22_17
  · exact c_22_19
  · exact c_22_21

theorem t2_22 : ∀ B, Thm2Hyp 22 B 3 → IsValue 22 B 3 (thm2Formula 22 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 14 ∨ B = 16 ∨ B = 18 ∨ B = 20 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_22_14
  · exact c_22_16
  · exact c_22_18
  · exact c_22_20

theorem t5_23 : ∀ B, Thm5Hyp 23 B 3 → IsValue 23 B 3 (Vstar 23 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 15 ∨ B = 17 ∨ B = 19 ∨ B = 21 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_23_15
  · exact c_23_17
  · exact c_23_19
  · exact c_23_21

theorem t2_23 : ∀ B, Thm2Hyp 23 B 3 → IsValue 23 B 3 (thm2Formula 23 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 14 ∨ B = 16 ∨ B = 18 ∨ B = 20 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_23_14
  · exact c_23_16
  · exact c_23_18
  · exact c_23_20

theorem t5_24 : ∀ B, Thm5Hyp 24 B 3 → IsValue 24 B 3 (Vstar 24 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_24 : ∀ B, Thm2Hyp 24 B 3 → IsValue 24 B 3 (thm2Formula 24 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_25 : ∀ B, Thm5Hyp 25 B 3 → IsValue 25 B 3 (Vstar 25 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 17 ∨ B = 19 ∨ B = 21 ∨ B = 23 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_25_17
  · exact c_25_19
  · exact c_25_21
  · exact c_25_23

theorem t2_25 : ∀ B, Thm2Hyp 25 B 3 → IsValue 25 B 3 (thm2Formula 25 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 16 ∨ B = 18 ∨ B = 20 ∨ B = 22 ∨ B = 24 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_25_16
  · exact c_25_18
  · exact c_25_20
  · exact c_25_22
  · exact c_25_24

theorem t5_26 : ∀ B, Thm5Hyp 26 B 3 → IsValue 26 B 3 (Vstar 26 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 17 ∨ B = 19 ∨ B = 21 ∨ B = 23 := by omega
  rcases hB with rfl | rfl | rfl | rfl
  · exact c_26_17
  · exact c_26_19
  · exact c_26_21
  · exact c_26_23

theorem t2_26 : ∀ B, Thm2Hyp 26 B 3 → IsValue 26 B 3 (thm2Formula 26 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 16 ∨ B = 18 ∨ B = 20 ∨ B = 22 ∨ B = 24 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_26_16
  · exact c_26_18
  · exact c_26_20
  · exact c_26_22
  · exact c_26_24

theorem t5_27 : ∀ B, Thm5Hyp 27 B 3 → IsValue 27 B 3 (Vstar 27 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_27 : ∀ B, Thm2Hyp 27 B 3 → IsValue 27 B 3 (thm2Formula 27 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_28 : ∀ B, Thm5Hyp 28 B 3 → IsValue 28 B 3 (Vstar 28 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 19 ∨ B = 21 ∨ B = 23 ∨ B = 25 ∨ B = 27 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_28_19
  · exact c_28_21
  · exact c_28_23
  · exact c_28_25
  · exact c_28_27

theorem t2_28 : ∀ B, Thm2Hyp 28 B 3 → IsValue 28 B 3 (thm2Formula 28 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 18 ∨ B = 20 ∨ B = 22 ∨ B = 24 ∨ B = 26 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_28_18
  · exact c_28_20
  · exact c_28_22
  · exact c_28_24
  · exact c_28_26

theorem t5_29 : ∀ B, Thm5Hyp 29 B 3 → IsValue 29 B 3 (Vstar 29 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 19 ∨ B = 21 ∨ B = 23 ∨ B = 25 ∨ B = 27 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_29_19
  · exact c_29_21
  · exact c_29_23
  · exact c_29_25
  · exact c_29_27

theorem t2_29 : ∀ B, Thm2Hyp 29 B 3 → IsValue 29 B 3 (thm2Formula 29 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 18 ∨ B = 20 ∨ B = 22 ∨ B = 24 ∨ B = 26 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_29_18
  · exact c_29_20
  · exact c_29_22
  · exact c_29_24
  · exact c_29_26

theorem t5_30 : ∀ B, Thm5Hyp 30 B 3 → IsValue 30 B 3 (Vstar 30 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_30 : ∀ B, Thm2Hyp 30 B 3 → IsValue 30 B 3 (thm2Formula 30 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_31 : ∀ B, Thm5Hyp 31 B 3 → IsValue 31 B 3 (Vstar 31 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 21 ∨ B = 23 ∨ B = 25 ∨ B = 27 ∨ B = 29 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_31_21
  · exact c_31_23
  · exact c_31_25
  · exact c_31_27
  · exact c_31_29

theorem t2_31 : ∀ B, Thm2Hyp 31 B 3 → IsValue 31 B 3 (thm2Formula 31 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 20 ∨ B = 22 ∨ B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_31_20
  · exact c_31_22
  · exact c_31_24
  · exact c_31_26
  · exact c_31_28
  · exact c_31_30

theorem t5_32 : ∀ B, Thm5Hyp 32 B 3 → IsValue 32 B 3 (Vstar 32 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 21 ∨ B = 23 ∨ B = 25 ∨ B = 27 ∨ B = 29 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact c_32_21
  · exact c_32_23
  · exact c_32_25
  · exact c_32_27
  · exact c_32_29

theorem t2_32 : ∀ B, Thm2Hyp 32 B 3 → IsValue 32 B 3 (thm2Formula 32 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 20 ∨ B = 22 ∨ B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_32_20
  · exact c_32_22
  · exact c_32_24
  · exact c_32_26
  · exact c_32_28
  · exact c_32_30

theorem t5_33 : ∀ B, Thm5Hyp 33 B 3 → IsValue 33 B 3 (Vstar 33 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_33 : ∀ B, Thm2Hyp 33 B 3 → IsValue 33 B 3 (thm2Formula 33 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_34 : ∀ B, Thm5Hyp 34 B 3 → IsValue 34 B 3 (Vstar 34 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 23 ∨ B = 25 ∨ B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_34_23
  · exact c_34_25
  · exact c_34_27
  · exact c_34_29
  · exact c_34_31
  · exact c_34_33

theorem t2_34 : ∀ B, Thm2Hyp 34 B 3 → IsValue 34 B 3 (thm2Formula 34 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 22 ∨ B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_34_22
  · exact c_34_24
  · exact c_34_26
  · exact c_34_28
  · exact c_34_30
  · exact c_34_32

theorem t5_35 : ∀ B, Thm5Hyp 35 B 3 → IsValue 35 B 3 (Vstar 35 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 23 ∨ B = 25 ∨ B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_35_23
  · exact c_35_25
  · exact c_35_27
  · exact c_35_29
  · exact c_35_31
  · exact c_35_33

theorem t2_35 : ∀ B, Thm2Hyp 35 B 3 → IsValue 35 B 3 (thm2Formula 35 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 22 ∨ B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_35_22
  · exact c_35_24
  · exact c_35_26
  · exact c_35_28
  · exact c_35_30
  · exact c_35_32

theorem t5_36 : ∀ B, Thm5Hyp 36 B 3 → IsValue 36 B 3 (Vstar 36 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_36 : ∀ B, Thm2Hyp 36 B 3 → IsValue 36 B 3 (thm2Formula 36 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_37 : ∀ B, Thm5Hyp 37 B 3 → IsValue 37 B 3 (Vstar 37 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 25 ∨ B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_37_25
  · exact c_37_27
  · exact c_37_29
  · exact c_37_31
  · exact c_37_33
  · exact c_37_35

theorem t2_37 : ∀ B, Thm2Hyp 37 B 3 → IsValue 37 B 3 (thm2Formula 37 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_37_24
  · exact c_37_26
  · exact c_37_28
  · exact c_37_30
  · exact c_37_32
  · exact c_37_34
  · exact c_37_36

theorem t5_38 : ∀ B, Thm5Hyp 38 B 3 → IsValue 38 B 3 (Vstar 38 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 25 ∨ B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_38_25
  · exact c_38_27
  · exact c_38_29
  · exact c_38_31
  · exact c_38_33
  · exact c_38_35

theorem t2_38 : ∀ B, Thm2Hyp 38 B 3 → IsValue 38 B 3 (thm2Formula 38 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_38_24
  · exact c_38_26
  · exact c_38_28
  · exact c_38_30
  · exact c_38_32
  · exact c_38_34
  · exact c_38_36

theorem t5_39 : ∀ B, Thm5Hyp 39 B 3 → IsValue 39 B 3 (Vstar 39 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_39 : ∀ B, Thm2Hyp 39 B 3 → IsValue 39 B 3 (thm2Formula 39 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_40 : ∀ B, Thm5Hyp 40 B 3 → IsValue 40 B 3 (Vstar 40 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_40_27
  · exact c_40_29
  · exact c_40_31
  · exact c_40_33
  · exact c_40_35
  · exact c_40_37
  · exact c_40_39

theorem t2_40 : ∀ B, Thm2Hyp 40 B 3 → IsValue 40 B 3 (thm2Formula 40 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_40_26
  · exact c_40_28
  · exact c_40_30
  · exact c_40_32
  · exact c_40_34
  · exact c_40_36
  · exact c_40_38

theorem t5_41 : ∀ B, Thm5Hyp 41 B 3 → IsValue 41 B 3 (Vstar 41 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 27 ∨ B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_41_27
  · exact c_41_29
  · exact c_41_31
  · exact c_41_33
  · exact c_41_35
  · exact c_41_37
  · exact c_41_39

theorem t2_41 : ∀ B, Thm2Hyp 41 B 3 → IsValue 41 B 3 (thm2Formula 41 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_41_26
  · exact c_41_28
  · exact c_41_30
  · exact c_41_32
  · exact c_41_34
  · exact c_41_36
  · exact c_41_38

theorem t5_42 : ∀ B, Thm5Hyp 42 B 3 → IsValue 42 B 3 (Vstar 42 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_42 : ∀ B, Thm2Hyp 42 B 3 → IsValue 42 B 3 (thm2Formula 42 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_43 : ∀ B, Thm5Hyp 43 B 3 → IsValue 43 B 3 (Vstar 43 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 ∨ B = 41 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_43_29
  · exact c_43_31
  · exact c_43_33
  · exact c_43_35
  · exact c_43_37
  · exact c_43_39
  · exact c_43_41

theorem t2_43 : ∀ B, Thm2Hyp 43 B 3 → IsValue 43 B 3 (thm2Formula 43 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 ∨ B = 40 ∨ B = 42 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_43_28
  · exact c_43_30
  · exact c_43_32
  · exact c_43_34
  · exact c_43_36
  · exact c_43_38
  · exact c_43_40
  · exact c_43_42

theorem t5_44 : ∀ B, Thm5Hyp 44 B 3 → IsValue 44 B 3 (Vstar 44 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 29 ∨ B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 ∨ B = 41 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_44_29
  · exact c_44_31
  · exact c_44_33
  · exact c_44_35
  · exact c_44_37
  · exact c_44_39
  · exact c_44_41

theorem t2_44 : ∀ B, Thm2Hyp 44 B 3 → IsValue 44 B 3 (thm2Formula 44 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 28 ∨ B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 ∨ B = 40 ∨ B = 42 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_44_28
  · exact c_44_30
  · exact c_44_32
  · exact c_44_34
  · exact c_44_36
  · exact c_44_38
  · exact c_44_40
  · exact c_44_42

theorem t5_45 : ∀ B, Thm5Hyp 45 B 3 → IsValue 45 B 3 (Vstar 45 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_45 : ∀ B, Thm2Hyp 45 B 3 → IsValue 45 B 3 (thm2Formula 45 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_46 : ∀ B, Thm5Hyp 46 B 3 → IsValue 46 B 3 (Vstar 46 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 ∨ B = 41 ∨ B = 43 ∨ B = 45 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_46_31
  · exact c_46_33
  · exact c_46_35
  · exact c_46_37
  · exact c_46_39
  · exact c_46_41
  · exact c_46_43
  · exact c_46_45

theorem t2_46 : ∀ B, Thm2Hyp 46 B 3 → IsValue 46 B 3 (thm2Formula 46 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 ∨ B = 40 ∨ B = 42 ∨ B = 44 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_46_30
  · exact c_46_32
  · exact c_46_34
  · exact c_46_36
  · exact c_46_38
  · exact c_46_40
  · exact c_46_42
  · exact c_46_44

theorem t5_47 : ∀ B, Thm5Hyp 47 B 3 → IsValue 47 B 3 (Vstar 47 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 31 ∨ B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 ∨ B = 41 ∨ B = 43 ∨ B = 45 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_47_31
  · exact c_47_33
  · exact c_47_35
  · exact c_47_37
  · exact c_47_39
  · exact c_47_41
  · exact c_47_43
  · exact c_47_45

theorem t2_47 : ∀ B, Thm2Hyp 47 B 3 → IsValue 47 B 3 (thm2Formula 47 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 30 ∨ B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 ∨ B = 40 ∨ B = 42 ∨ B = 44 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_47_30
  · exact c_47_32
  · exact c_47_34
  · exact c_47_36
  · exact c_47_38
  · exact c_47_40
  · exact c_47_42
  · exact c_47_44

theorem t5_48 : ∀ B, Thm5Hyp 48 B 3 → IsValue 48 B 3 (Vstar 48 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  omega

theorem t2_48 : ∀ B, Thm2Hyp 48 B 3 → IsValue 48 B 3 (thm2Formula 48 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  omega

theorem t5_49 : ∀ B, Thm5Hyp 49 B 3 → IsValue 49 B 3 (Vstar 49 B 3) := by
  intro B h
  unfold Thm5Hyp at h
  have hB : B = 33 ∨ B = 35 ∨ B = 37 ∨ B = 39 ∨ B = 41 ∨ B = 43 ∨ B = 45 ∨ B = 47 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_49_33
  · exact c_49_35
  · exact c_49_37
  · exact c_49_39
  · exact c_49_41
  · exact c_49_43
  · exact c_49_45
  · exact c_49_47

theorem t2_49 : ∀ B, Thm2Hyp 49 B 3 → IsValue 49 B 3 (thm2Formula 49 B 3) := by
  intro B h
  unfold Thm2Hyp at h
  have hB : B = 32 ∨ B = 34 ∨ B = 36 ∨ B = 38 ∨ B = 40 ∨ B = 42 ∨ B = 44 ∨ B = 46 ∨ B = 48 := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_49_32
  · exact c_49_34
  · exact c_49_36
  · exact c_49_38
  · exact c_49_40
  · exact c_49_42
  · exact c_49_44
  · exact c_49_46
  · exact c_49_48

end R32K3

/-- Theorem 32 for `K = 3`: for `A ≤ 49`, every case of Theorem 5 of Dziubiński (2025) has the
value `V*(A,B,3)`, and every case of his Theorem 2 has the value `thm2Formula A B 3`. -/
theorem thm32_K3 : ∀ A B, A ≤ 49 → (Thm5Hyp A B 3 → IsValue A B 3 (Vstar A B 3)) ∧
    (Thm2Hyp A B 3 → IsValue A B 3 (thm2Formula A B 3)) := by
  intro A B hA
  interval_cases A
  · exact ⟨R32K3.t5_0 B, R32K3.t2_0 B⟩
  · exact ⟨R32K3.t5_1 B, R32K3.t2_1 B⟩
  · exact ⟨R32K3.t5_2 B, R32K3.t2_2 B⟩
  · exact ⟨R32K3.t5_3 B, R32K3.t2_3 B⟩
  · exact ⟨R32K3.t5_4 B, R32K3.t2_4 B⟩
  · exact ⟨R32K3.t5_5 B, R32K3.t2_5 B⟩
  · exact ⟨R32K3.t5_6 B, R32K3.t2_6 B⟩
  · exact ⟨R32K3.t5_7 B, R32K3.t2_7 B⟩
  · exact ⟨R32K3.t5_8 B, R32K3.t2_8 B⟩
  · exact ⟨R32K3.t5_9 B, R32K3.t2_9 B⟩
  · exact ⟨R32K3.t5_10 B, R32K3.t2_10 B⟩
  · exact ⟨R32K3.t5_11 B, R32K3.t2_11 B⟩
  · exact ⟨R32K3.t5_12 B, R32K3.t2_12 B⟩
  · exact ⟨R32K3.t5_13 B, R32K3.t2_13 B⟩
  · exact ⟨R32K3.t5_14 B, R32K3.t2_14 B⟩
  · exact ⟨R32K3.t5_15 B, R32K3.t2_15 B⟩
  · exact ⟨R32K3.t5_16 B, R32K3.t2_16 B⟩
  · exact ⟨R32K3.t5_17 B, R32K3.t2_17 B⟩
  · exact ⟨R32K3.t5_18 B, R32K3.t2_18 B⟩
  · exact ⟨R32K3.t5_19 B, R32K3.t2_19 B⟩
  · exact ⟨R32K3.t5_20 B, R32K3.t2_20 B⟩
  · exact ⟨R32K3.t5_21 B, R32K3.t2_21 B⟩
  · exact ⟨R32K3.t5_22 B, R32K3.t2_22 B⟩
  · exact ⟨R32K3.t5_23 B, R32K3.t2_23 B⟩
  · exact ⟨R32K3.t5_24 B, R32K3.t2_24 B⟩
  · exact ⟨R32K3.t5_25 B, R32K3.t2_25 B⟩
  · exact ⟨R32K3.t5_26 B, R32K3.t2_26 B⟩
  · exact ⟨R32K3.t5_27 B, R32K3.t2_27 B⟩
  · exact ⟨R32K3.t5_28 B, R32K3.t2_28 B⟩
  · exact ⟨R32K3.t5_29 B, R32K3.t2_29 B⟩
  · exact ⟨R32K3.t5_30 B, R32K3.t2_30 B⟩
  · exact ⟨R32K3.t5_31 B, R32K3.t2_31 B⟩
  · exact ⟨R32K3.t5_32 B, R32K3.t2_32 B⟩
  · exact ⟨R32K3.t5_33 B, R32K3.t2_33 B⟩
  · exact ⟨R32K3.t5_34 B, R32K3.t2_34 B⟩
  · exact ⟨R32K3.t5_35 B, R32K3.t2_35 B⟩
  · exact ⟨R32K3.t5_36 B, R32K3.t2_36 B⟩
  · exact ⟨R32K3.t5_37 B, R32K3.t2_37 B⟩
  · exact ⟨R32K3.t5_38 B, R32K3.t2_38 B⟩
  · exact ⟨R32K3.t5_39 B, R32K3.t2_39 B⟩
  · exact ⟨R32K3.t5_40 B, R32K3.t2_40 B⟩
  · exact ⟨R32K3.t5_41 B, R32K3.t2_41 B⟩
  · exact ⟨R32K3.t5_42 B, R32K3.t2_42 B⟩
  · exact ⟨R32K3.t5_43 B, R32K3.t2_43 B⟩
  · exact ⟨R32K3.t5_44 B, R32K3.t2_44 B⟩
  · exact ⟨R32K3.t5_45 B, R32K3.t2_45 B⟩
  · exact ⟨R32K3.t5_46 B, R32K3.t2_46 B⟩
  · exact ⟨R32K3.t5_47 B, R32K3.t2_47 B⟩
  · exact ⟨R32K3.t5_48 B, R32K3.t2_48 B⟩
  · exact ⟨R32K3.t5_49 B, R32K3.t2_49 B⟩

/-- The cases of Theorem 5 (resp. Theorem 2) of Dziubiński (2025) with `K = 3` and `A ≤ 49`,
listed as pairs `(A, B)`. -/
def cases5 : List (ℕ × ℕ) :=
  ((List.range 50).flatMap fun A => (List.range 50).map fun B => (A, B)).filter
    fun c => decide (Thm5Hyp c.1 c.2 3)

def cases2 : List (ℕ × ℕ) :=
  ((List.range 50).flatMap fun A => (List.range 50).map fun B => (A, B)).filter
    fun c => decide (Thm2Hyp c.1 c.2 3)

lemma mem_cases5 {A B : ℕ} (hA : A ≤ 49) (h : Thm5Hyp A B 3) : (A, B) ∈ cases5 := by
  have hB : B ≤ 49 := by unfold Thm5Hyp at h; omega
  simp only [cases5, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  exact ⟨⟨A, by omega, B, by omega, rfl⟩, h⟩

/-- The counts: 130 cases of Theorem 5 and 151 of Theorem 2 with `K = 3` and `A ≤ 49`; the printed
formula differs from `V*` (hence from the value) in each of the 130 cases of Theorem 5, all of them
having `2R ≠ K`. -/
theorem thm32_K3_counts : cases5.length = 130 ∧ cases2.length = 151 ∧
    (∀ c ∈ cases5, c.1 ≤ 49 ∧ 2 * (c.1 % 3) ≠ 3 ∧ printed c.1 c.2 3 ≠ Vstar c.1 c.2 3 ∧
      IsValue c.1 c.2 3 (Vstar c.1 c.2 3)) := by
  refine ⟨by decide +kernel, by decide +kernel, fun c hc => ?_⟩
  simp only [cases5, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq] at hc
  obtain ⟨⟨A, hA, B, hB, rfl⟩, h⟩ := hc
  exact ⟨by omega, by omega, printed_ne_Vstar_K3 h, (thm32_K3 A B (by omega)).1 h⟩

end Blotto
