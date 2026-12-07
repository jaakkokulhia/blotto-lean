import Blotto.Range32K7Check

/-!
# Theorem 32, `K = 7`: the certificates

For each of the 72 cases `(A, B)` of Theorem 5 of Dziubiński (2025) with `K = 7`, `A ≤ 24`,
optimal strategies of both players certifying the value `V*(A,B,7)`, and for each of the 78
cases of his Theorem 2, strategies certifying `thm2Formula A B 7`.  Each strategy is a list of
partitions of `A` (or `B`) into `7` parts with whole-number weights, played in random order.
The strategies were computed by `programs/lean_gen/bl6_export.py` (exact simplex of
`programs/parts/p07/blotto7.py`); `R32.isValue_of_checkK` turns the kernel-evaluated check into
`IsValue`.
-/

namespace Blotto

namespace R32

-- value 36/49
theorem v2_7_8_2 : IsValue 8 2 7 (thm2Formula 8 2 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 2)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 30/49
theorem v5_7_8_3 : IsValue 8 3 7 (Vstar 8 3 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 3)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/49
theorem v2_7_8_4 : IsValue 8 4 7 (thm2Formula 8 4 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 4)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/49
theorem v5_7_8_5 : IsValue 8 5 7 (Vstar 8 5 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 5)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 10/49
theorem v2_7_8_6 : IsValue 8 6 7 (thm2Formula 8 6 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 6)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 4/49
theorem v5_7_8_7 : IsValue 8 7 7 (Vstar 8 7 7) :=
  isValue_of_checkK (K := 7) (A := 8) (B := 7)
    (L := [([2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 37/49
theorem v2_7_9_2 : IsValue 9 2 7 (thm2Formula 9 2 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 2)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 32/49
theorem v5_7_9_3 : IsValue 9 3 7 (Vstar 9 3 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 3)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/49
theorem v2_7_9_4 : IsValue 9 4 7 (thm2Formula 9 4 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 4)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 20/49
theorem v5_7_9_5 : IsValue 9 5 7 (Vstar 9 5 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 5)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/49
theorem v2_7_9_6 : IsValue 9 6 7 (thm2Formula 9 6 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 6)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 8/49
theorem v5_7_9_7 : IsValue 9 7 7 (Vstar 9 7 7) :=
  isValue_of_checkK (K := 7) (A := 9) (B := 7)
    (L := [([2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 38/49
theorem v2_7_10_2 : IsValue 10 2 7 (thm2Formula 10 2 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 2)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 34/49
theorem v5_7_10_3 : IsValue 10 3 7 (Vstar 10 3 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 3)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 27/49
theorem v2_7_10_4 : IsValue 10 4 7 (thm2Formula 10 4 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 4)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/49
theorem v5_7_10_5 : IsValue 10 5 7 (Vstar 10 5 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 5)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 16/49
theorem v2_7_10_6 : IsValue 10 6 7 (thm2Formula 10 6 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 6)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 12/49
theorem v5_7_10_7 : IsValue 10 7 7 (Vstar 10 7 7) :=
  isValue_of_checkK (K := 7) (A := 10) (B := 7)
    (L := [([2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 39/49
theorem v2_7_11_2 : IsValue 11 2 7 (thm2Formula 11 2 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 2)
    (L := [([2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 71/98
theorem v5_7_11_3 : IsValue 11 3 7 (Vstar 11 3 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 3)
    (L := [([3, 2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/49
theorem v2_7_11_4 : IsValue 11 4 7 (thm2Formula 11 4 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 4)
    (L := [([2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 51/98
theorem v5_7_11_5 : IsValue 11 5 7 (Vstar 11 5 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 5)
    (L := [([3, 3, 1, 1, 1, 1, 1], 1), ([2, 2, 2, 2, 1, 1, 1], 3)])
    (M := [([3, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/49
theorem v2_7_11_6 : IsValue 11 6 7 (thm2Formula 11 6 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 6)
    (L := [([2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/98
theorem v5_7_11_7 : IsValue 11 7 7 (Vstar 11 7 7) :=
  isValue_of_checkK (K := 7) (A := 11) (B := 7)
    (L := [([3, 2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 40/49
theorem v2_7_12_2 : IsValue 12 2 7 (thm2Formula 12 2 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 2)
    (L := [([2, 2, 2, 2, 2, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 73/98
theorem v5_7_12_3 : IsValue 12 3 7 (Vstar 12 3 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 3)
    (L := [([3, 3, 2, 1, 1, 1, 1], 1), ([3, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/49
theorem v2_7_12_4 : IsValue 12 4 7 (thm2Formula 12 4 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 4)
    (L := [([2, 2, 2, 2, 2, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 55/98
theorem v5_7_12_5 : IsValue 12 5 7 (Vstar 12 5 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 5)
    (L := [([3, 3, 2, 1, 1, 1, 1], 1), ([3, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 22/49
theorem v2_7_12_6 : IsValue 12 6 7 (thm2Formula 12 6 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 6)
    (L := [([3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 37/98
theorem v5_7_12_7 : IsValue 12 7 7 (Vstar 12 7 7) :=
  isValue_of_checkK (K := 7) (A := 12) (B := 7)
    (L := [([3, 3, 2, 1, 1, 1, 1], 1), ([3, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 41/49
theorem v2_7_13_2 : IsValue 13 2 7 (thm2Formula 13 2 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 2)
    (L := [([2, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 75/98
theorem v5_7_13_3 : IsValue 13 3 7 (Vstar 13 3 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 3)
    (L := [([3, 3, 3, 1, 1, 1, 1], 5), ([2, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 33/49
theorem v2_7_13_4 : IsValue 13 4 7 (thm2Formula 13 4 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 4)
    (L := [([2, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 59/98
theorem v5_7_13_5 : IsValue 13 5 7 (Vstar 13 5 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 5)
    (L := [([3, 3, 3, 1, 1, 1, 1], 1), ([3, 3, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/49
theorem v2_7_13_6 : IsValue 13 6 7 (thm2Formula 13 6 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 6)
    (L := [([3, 3, 3, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 43/98
theorem v5_7_13_7 : IsValue 13 7 7 (Vstar 13 7 7) :=
  isValue_of_checkK (K := 7) (A := 13) (B := 7)
    (L := [([3, 3, 3, 1, 1, 1, 1], 1), ([3, 3, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 107/147
theorem v2_7_15_4 : IsValue 15 4 7 (thm2Formula 15 4 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 4)
    (L := [([4, 2, 2, 2, 2, 2, 1], 2), ([3, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 65/98
theorem v5_7_15_5 : IsValue 15 5 7 (Vstar 15 5 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 5)
    (L := [([3, 3, 3, 3, 1, 1, 1], 1), ([3, 3, 3, 2, 2, 1, 1], 1)])
    (M := [([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/49
theorem v2_7_15_6 : IsValue 15 6 7 (thm2Formula 15 6 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 6)
    (L := [([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 155/294
theorem v5_7_15_7 : IsValue 15 7 7 (Vstar 15 7 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 7)
    (L := [([4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 3)])
    (M := [([4, 3, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 67/147
theorem v2_7_15_8 : IsValue 15 8 7 (thm2Formula 15 8 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 8)
    (L := [([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 115/294
theorem v5_7_15_9 : IsValue 15 9 7 (Vstar 15 9 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 9)
    (L := [([4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 3)])
    (M := [([4, 4, 1, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 47/147
theorem v2_7_15_10 : IsValue 15 10 7 (thm2Formula 15 10 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 10)
    (L := [([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/98
theorem v5_7_15_11 : IsValue 15 11 7 (Vstar 15 11 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 11)
    (L := [([4, 4, 3, 1, 1, 1, 1], 6), ([3, 3, 3, 3, 1, 1, 1], 11), ([3, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 2, 1, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 9/49
theorem v2_7_15_12 : IsValue 15 12 7 (thm2Formula 15 12 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 12)
    (L := [([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/42
theorem v5_7_15_13 : IsValue 15 13 7 (Vstar 15 13 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 13)
    (L := [([4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 3, 3, 1, 1, 1], 3)])
    (M := [([4, 4, 4, 1, 0, 0, 0], 8), ([4, 3, 2, 2, 2, 0, 0], 9), ([2, 2, 2, 2, 2, 2, 1], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/21
theorem v2_7_15_14 : IsValue 15 14 7 (thm2Formula 15 14 7) :=
  isValue_of_checkK (K := 7) (A := 15) (B := 14)
    (L := [([5, 4, 2, 1, 1, 1, 1], 3), ([4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 0, 0], 3),
      ([3, 3, 3, 3, 2, 1, 0], 2)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 109/147
theorem v2_7_16_4 : IsValue 16 4 7 (thm2Formula 16 4 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 4)
    (L := [([5, 2, 2, 2, 2, 2, 1], 1), ([4, 2, 2, 2, 2, 2, 2], 2)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 67/98
theorem v5_7_16_5 : IsValue 16 5 7 (Vstar 16 5 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 5)
    (L := [([4, 4, 3, 2, 1, 1, 1], 7), ([4, 3, 3, 3, 1, 1, 1], 10), ([3, 3, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 30/49
theorem v2_7_16_6 : IsValue 16 6 7 (thm2Formula 16 6 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 6)
    (L := [([4, 4, 3, 2, 1, 1, 1], 1), ([4, 3, 3, 3, 1, 1, 1], 2)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 163/294
theorem v5_7_16_7 : IsValue 16 7 7 (Vstar 16 7 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 7)
    (L := [([4, 4, 3, 2, 1, 1, 1], 1), ([4, 4, 2, 2, 2, 1, 1], 1), ([4, 3, 3, 3, 1, 1, 1], 4)])
    (M := [([4, 3, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 71/147
theorem v2_7_16_8 : IsValue 16 8 7 (thm2Formula 16 8 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 8)
    (L := [([5, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 1, 1, 1], 5)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 125/294
theorem v5_7_16_9 : IsValue 16 9 7 (Vstar 16 9 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 9)
    (L := [([4, 4, 3, 2, 1, 1, 1], 7), ([4, 3, 3, 3, 1, 1, 1], 10), ([3, 3, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 1, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 52/147
theorem v2_7_16_10 : IsValue 16 10 7 (thm2Formula 16 10 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 10)
    (L := [([4, 4, 3, 2, 1, 1, 1], 1), ([4, 3, 3, 3, 1, 1, 1], 2)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/98
theorem v5_7_16_11 : IsValue 16 11 7 (Vstar 16 11 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 11)
    (L := [([4, 4, 3, 2, 1, 1, 1], 7), ([4, 3, 3, 3, 1, 1, 1], 10), ([3, 3, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 2, 1, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/49
theorem v2_7_16_12 : IsValue 16 12 7 (thm2Formula 16 12 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 12)
    (L := [([4, 4, 3, 2, 1, 1, 1], 1), ([4, 3, 3, 3, 1, 1, 1], 2)])
    (M := [([4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/6
theorem v5_7_16_13 : IsValue 16 13 7 (Vstar 16 13 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 13)
    (L := [([4, 4, 3, 2, 1, 1, 1], 7), ([4, 3, 3, 3, 1, 1, 1], 10), ([3, 3, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 4, 1, 0, 0, 0], 5), ([4, 4, 3, 2, 0, 0, 0], 9), ([2, 2, 2, 2, 2, 2, 1], 4)])
    (by norm_num) (by decide +kernel)

-- value 2/21
theorem v2_7_16_14 : IsValue 16 14 7 (thm2Formula 16 14 7) :=
  isValue_of_checkK (K := 7) (A := 16) (B := 14)
    (L := [([5, 5, 2, 1, 1, 1, 1], 4), ([4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 1, 0], 5),
      ([3, 3, 3, 3, 2, 2, 0], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2], 2)])
    (by norm_num) (by decide +kernel)

-- value 37/49
theorem v2_7_17_4 : IsValue 17 4 7 (thm2Formula 17 4 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 4)
    (L := [([5, 3, 2, 2, 2, 2, 1], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 69/98
theorem v5_7_17_5 : IsValue 17 5 7 (Vstar 17 5 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 5)
    (L := [([4, 4, 3, 3, 1, 1, 1], 1), ([3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/49
theorem v2_7_17_6 : IsValue 17 6 7 (thm2Formula 17 6 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 6)
    (L := [([4, 4, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 57/98
theorem v5_7_17_7 : IsValue 17 7 7 (Vstar 17 7 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 7)
    (L := [([4, 4, 3, 3, 1, 1, 1], 1), ([4, 4, 3, 2, 2, 1, 1], 1)])
    (M := [([4, 3, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/49
theorem v2_7_17_8 : IsValue 17 8 7 (thm2Formula 17 8 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 8)
    (L := [([5, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 45/98
theorem v5_7_17_9 : IsValue 17 9 7 (Vstar 17 9 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 9)
    (L := [([4, 4, 4, 2, 1, 1, 1], 2), ([4, 4, 3, 3, 1, 1, 1], 3), ([3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 1, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 19/49
theorem v2_7_17_10 : IsValue 17 10 7 (thm2Formula 17 10 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 10)
    (L := [([4, 4, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 33/98
theorem v5_7_17_11 : IsValue 17 11 7 (Vstar 17 11 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 11)
    (L := [([4, 4, 4, 2, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1], 1)])
    (M := [([4, 4, 3, 0, 0, 0, 0], 2), ([4, 4, 2, 1, 0, 0, 0], 1), ([2, 2, 2, 2, 2, 1, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/49
theorem v2_7_17_12 : IsValue 17 12 7 (thm2Formula 17 12 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 12)
    (L := [([4, 4, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/14
theorem v5_7_17_13 : IsValue 17 13 7 (Vstar 17 13 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 13)
    (L := [([4, 4, 4, 2, 1, 1, 1], 2), ([4, 4, 3, 3, 1, 1, 1], 3), ([3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 4, 1, 0, 0, 0], 5), ([4, 4, 3, 2, 0, 0, 0], 9), ([2, 2, 2, 2, 2, 2, 1], 4)])
    (by norm_num) (by decide +kernel)

-- value 1/7
theorem v2_7_17_14 : IsValue 17 14 7 (thm2Formula 17 14 7) :=
  isValue_of_checkK (K := 7) (A := 17) (B := 14)
    (L := [([5, 5, 3, 1, 1, 1, 1], 2), ([5, 4, 4, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 2, 0], 2)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2], 2)])
    (by norm_num) (by decide +kernel)

-- value 113/147
theorem v2_7_18_4 : IsValue 18 4 7 (thm2Formula 18 4 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 4)
    (L := [([5, 5, 4, 1, 1, 1, 1], 2), ([4, 4, 2, 2, 2, 2, 2], 7)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 106/147
theorem v5_7_18_5 : IsValue 18 5 7 (Vstar 18 5 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 5)
    (L := [([5, 4, 4, 2, 1, 1, 1], 1), ([3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([5, 0, 0, 0, 0, 0, 0], 1), ([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 32/49
theorem v2_7_18_6 : IsValue 18 6 7 (thm2Formula 18 6 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 6)
    (L := [([5, 4, 3, 3, 1, 1, 1], 2), ([4, 4, 3, 3, 2, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 89/147
theorem v5_7_18_7 : IsValue 18 7 7 (Vstar 18 7 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 7)
    (L := [([4, 4, 4, 3, 1, 1, 1], 1), ([4, 4, 3, 3, 2, 1, 1], 2)])
    (M := [([5, 2, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0], 1), ([4, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 79/147
theorem v2_7_18_8 : IsValue 18 8 7 (thm2Formula 18 8 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 8)
    (L := [([5, 4, 3, 3, 1, 1, 1], 2), ([4, 4, 3, 3, 2, 1, 1], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 24/49
theorem v5_7_18_9 : IsValue 18 9 7 (Vstar 18 9 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 9)
    (L := [([5, 4, 3, 3, 1, 1, 1], 1), ([4, 4, 4, 2, 2, 1, 1], 1), ([4, 4, 3, 3, 2, 1, 1], 1)])
    (M := [([5, 4, 0, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 62/147
theorem v2_7_18_10 : IsValue 18 10 7 (thm2Formula 18 10 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 10)
    (L := [([5, 5, 4, 1, 1, 1, 1], 5), ([5, 4, 3, 3, 1, 1, 1], 13), ([3, 3, 3, 3, 2, 2, 2], 6)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 55/147
theorem v5_7_18_11 : IsValue 18 11 7 (Vstar 18 11 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 11)
    (L := [([5, 4, 4, 2, 1, 1, 1], 3), ([4, 4, 4, 3, 1, 1, 1], 4), ([3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([5, 2, 2, 2, 0, 0, 0], 1), ([4, 4, 3, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 15/49
theorem v2_7_18_12 : IsValue 18 12 7 (thm2Formula 18 12 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 12)
    (L := [([4, 4, 4, 3, 1, 1, 1], 2), ([4, 4, 3, 3, 2, 1, 1], 1)])
    (M := [([4, 4, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 38/147
theorem v5_7_18_13 : IsValue 18 13 7 (Vstar 18 13 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 13)
    (L := [([5, 4, 4, 2, 1, 1, 1], 3), ([4, 4, 4, 3, 1, 1, 1], 4), ([3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([5, 4, 4, 0, 0, 0, 0], 3), ([4, 4, 4, 1, 0, 0, 0], 1), ([4, 4, 3, 2, 0, 0, 0], 3),
      ([2, 2, 2, 2, 2, 2, 1], 2)])
    (by norm_num) (by decide +kernel)

-- value 4/21
theorem v2_7_18_14 : IsValue 18 14 7 (thm2Formula 18 14 7) :=
  isValue_of_checkK (K := 7) (A := 18) (B := 14)
    (L := [([5, 4, 4, 2, 1, 1, 1], 1), ([4, 4, 4, 3, 1, 1, 1], 7), ([3, 3, 3, 3, 3, 3, 0], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2], 2)])
    (by norm_num) (by decide +kernel)

-- value 115/147
theorem v2_7_19_4 : IsValue 19 4 7 (thm2Formula 19 4 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 4)
    (L := [([5, 5, 2, 2, 2, 2, 1], 1), ([5, 4, 3, 2, 2, 2, 1], 2)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 36/49
theorem v5_7_19_5 : IsValue 19 5 7 (Vstar 19 5 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 5)
    (L := [([5, 4, 2, 2, 2, 2, 2], 1), ([5, 3, 3, 3, 3, 1, 1], 2)])
    (M := [([5, 0, 0, 0, 0, 0, 0], 1), ([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 33/49
theorem v2_7_19_6 : IsValue 19 6 7 (thm2Formula 19 6 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 6)
    (L := [([5, 4, 4, 3, 1, 1, 1], 1), ([4, 4, 4, 3, 2, 1, 1], 2)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 92/147
theorem v5_7_19_7 : IsValue 19 7 7 (Vstar 19 7 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 7)
    (L := [([5, 5, 5, 1, 1, 1, 1], 1), ([4, 4, 4, 3, 2, 1, 1], 1), ([4, 4, 3, 3, 3, 1, 1], 4)])
    (M := [([5, 2, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0], 1), ([4, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 83/147
theorem v2_7_19_8 : IsValue 19 8 7 (thm2Formula 19 8 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 8)
    (L := [([5, 5, 5, 1, 1, 1, 1], 3), ([4, 4, 4, 4, 1, 1, 1], 13), ([3, 3, 3, 3, 3, 2, 2], 5)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 76/147
theorem v5_7_19_9 : IsValue 19 9 7 (Vstar 19 9 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 9)
    (L := [([5, 5, 4, 2, 1, 1, 1], 2), ([5, 4, 4, 3, 1, 1, 1], 5), ([3, 3, 3, 3, 3, 2, 2], 2)])
    (M := [([5, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1), ([4, 3, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 67/147
theorem v2_7_19_10 : IsValue 19 10 7 (thm2Formula 19 10 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 10)
    (L := [([5, 5, 5, 1, 1, 1, 1], 1), ([4, 4, 3, 3, 3, 1, 1], 2)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 20/49
theorem v5_7_19_11 : IsValue 19 11 7 (Vstar 19 11 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 11)
    (L := [([5, 5, 3, 3, 1, 1, 1], 5), ([5, 4, 4, 2, 2, 1, 1], 2), ([4, 4, 4, 4, 1, 1, 1], 3),
      ([3, 3, 3, 3, 3, 2, 2], 2)])
    (M := [([5, 2, 2, 2, 0, 0, 0], 1), ([4, 4, 3, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/49
theorem v2_7_19_12 : IsValue 19 12 7 (thm2Formula 19 12 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 12)
    (L := [([5, 4, 4, 3, 1, 1, 1], 5), ([3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([4, 4, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 44/147
theorem v5_7_19_13 : IsValue 19 13 7 (Vstar 19 13 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 13)
    (L := [([5, 5, 4, 2, 1, 1, 1], 2), ([5, 5, 3, 2, 2, 1, 1], 1), ([4, 4, 3, 3, 3, 1, 1], 3)])
    (M := [([5, 4, 4, 0, 0, 0, 0], 1), ([4, 4, 4, 1, 0, 0, 0], 1), ([3, 2, 2, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/21
theorem v2_7_19_14 : IsValue 19 14 7 (thm2Formula 19 14 7) :=
  isValue_of_checkK (K := 7) (A := 19) (B := 14)
    (L := [([5, 4, 4, 3, 1, 1, 1], 5), ([3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2], 2)])
    (by norm_num) (by decide +kernel)

-- value 39/49
theorem v2_7_20_4 : IsValue 20 4 7 (thm2Formula 20 4 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 4)
    (L := [([5, 5, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 110/147
theorem v5_7_20_5 : IsValue 20 5 7 (Vstar 20 5 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 5)
    (L := [([5, 5, 3, 3, 2, 1, 1], 2), ([5, 4, 3, 3, 3, 1, 1], 1)])
    (M := [([5, 0, 0, 0, 0, 0, 0], 3), ([4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 34/49
theorem v2_7_20_6 : IsValue 20 6 7 (thm2Formula 20 6 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 6)
    (L := [([5, 4, 4, 3, 2, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 95/147
theorem v5_7_20_7 : IsValue 20 7 7 (Vstar 20 7 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 7)
    (L := [([5, 5, 5, 2, 1, 1, 1], 1), ([5, 5, 4, 3, 1, 1, 1], 6), ([3, 3, 3, 3, 3, 3, 2], 2)])
    (M := [([5, 2, 0, 0, 0, 0, 0], 2), ([4, 3, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/49
theorem v2_7_20_8 : IsValue 20 8 7 (thm2Formula 20 8 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 8)
    (L := [([5, 5, 5, 2, 1, 1, 1], 5), ([4, 4, 4, 3, 3, 1, 1], 6), ([3, 3, 3, 3, 3, 3, 2], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 80/147
theorem v5_7_20_9 : IsValue 20 9 7 (Vstar 20 9 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 9)
    (L := [([5, 5, 5, 2, 1, 1, 1], 1), ([5, 5, 4, 3, 1, 1, 1], 6), ([3, 3, 3, 3, 3, 3, 2], 2)])
    (M := [([5, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1), ([4, 3, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 24/49
theorem v2_7_20_10 : IsValue 20 10 7 (thm2Formula 20 10 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 10)
    (L := [([5, 5, 5, 2, 1, 1, 1], 1), ([5, 5, 4, 3, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2], 1)])
    (M := [([4, 4, 2, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 65/147
theorem v5_7_20_11 : IsValue 20 11 7 (Vstar 20 11 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 11)
    (L := [([5, 5, 5, 2, 1, 1, 1], 1), ([5, 5, 4, 3, 1, 1, 1], 6), ([3, 3, 3, 3, 3, 3, 2], 2)])
    (M := [([5, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/49
theorem v2_7_20_12 : IsValue 20 12 7 (thm2Formula 20 12 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 12)
    (L := [([5, 5, 4, 3, 1, 1, 1], 12), ([4, 4, 4, 4, 2, 1, 1], 1), ([3, 3, 3, 3, 3, 3, 2], 3)])
    (M := [([4, 4, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 50/147
theorem v5_7_20_13 : IsValue 20 13 7 (Vstar 20 13 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 13)
    (L := [([5, 5, 5, 2, 1, 1, 1], 1), ([5, 5, 4, 3, 1, 1, 1], 6), ([3, 3, 3, 3, 3, 3, 2], 2)])
    (M := [([5, 4, 4, 0, 0, 0, 0], 3), ([4, 4, 4, 1, 0, 0, 0], 1), ([4, 4, 3, 2, 0, 0, 0], 3),
      ([2, 2, 2, 2, 2, 2, 1], 2)])
    (by norm_num) (by decide +kernel)

-- value 2/7
theorem v2_7_20_14 : IsValue 20 14 7 (thm2Formula 20 14 7) :=
  isValue_of_checkK (K := 7) (A := 20) (B := 14)
    (L := [([5, 5, 4, 3, 1, 1, 1], 12), ([4, 4, 4, 4, 2, 1, 1], 1), ([3, 3, 3, 3, 3, 3, 2], 3)])
    (M := [([4, 4, 4, 2, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2], 2)])
    (by norm_num) (by decide +kernel)

-- value 71/98
theorem v2_7_22_6 : IsValue 22 6 7 (thm2Formula 22 6 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 6)
    (L := [([7, 4, 3, 2, 2, 2, 2], 1), ([4, 3, 3, 3, 3, 3, 3], 3)])
    (M := [([6, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 100/147
theorem v5_7_22_7 : IsValue 22 7 7 (Vstar 22 7 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 7)
    (L := [([6, 5, 5, 3, 1, 1, 1], 9), ([5, 5, 5, 4, 1, 1, 1], 4), ([4, 3, 3, 3, 3, 3, 3], 5)])
    (M := [([6, 1, 0, 0, 0, 0, 0], 1), ([5, 2, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/49
theorem v2_7_22_8 : IsValue 22 8 7 (thm2Formula 22 8 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 8)
    (L := [([6, 5, 5, 3, 1, 1, 1], 2), ([5, 5, 5, 4, 1, 1, 1], 1), ([4, 3, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 2, 0, 0, 0, 0, 0], 2), ([4, 4, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 173/294
theorem v5_7_22_9 : IsValue 22 9 7 (Vstar 22 9 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 9)
    (L := [([6, 5, 5, 3, 1, 1, 1], 9), ([5, 5, 5, 4, 1, 1, 1], 2), ([5, 5, 5, 3, 2, 1, 1], 3),
      ([4, 3, 3, 3, 3, 3, 3], 4)])
    (M := [([6, 3, 0, 0, 0, 0, 0], 2), ([6, 2, 1, 0, 0, 0, 0], 1), ([5, 4, 0, 0, 0, 0, 0], 1),
      ([5, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 53/98
theorem v2_7_22_10 : IsValue 22 10 7 (thm2Formula 22 10 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 10)
    (L := [([6, 6, 6, 1, 1, 1, 1], 1), ([6, 5, 5, 3, 1, 1, 1], 3), ([5, 5, 5, 4, 1, 1, 1], 3),
      ([5, 5, 5, 2, 2, 2, 1], 2), ([4, 3, 3, 3, 3, 3, 3], 3)])
    (M := [([6, 4, 0, 0, 0, 0, 0], 3), ([6, 2, 2, 0, 0, 0, 0], 2), ([4, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 73/147
theorem v5_7_22_11 : IsValue 22 11 7 (Vstar 22 11 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 11)
    (L := [([6, 5, 5, 3, 1, 1, 1], 9), ([5, 5, 5, 4, 1, 1, 1], 2), ([5, 5, 5, 3, 2, 1, 1], 3),
      ([4, 3, 3, 3, 3, 3, 3], 4)])
    (M := [([6, 4, 1, 0, 0, 0, 0], 1), ([6, 3, 2, 0, 0, 0, 0], 1), ([5, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 22/49
theorem v2_7_22_12 : IsValue 22 12 7 (thm2Formula 22 12 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 12)
    (L := [([6, 5, 5, 3, 1, 1, 1], 2), ([5, 5, 5, 4, 1, 1, 1], 1), ([4, 3, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 6, 0, 0, 0, 0, 0], 3), ([4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/42
theorem v5_7_22_13 : IsValue 22 13 7 (Vstar 22 13 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 13)
    (L := [([6, 5, 5, 3, 1, 1, 1], 1), ([6, 3, 3, 3, 3, 3, 1], 2), ([5, 5, 5, 4, 1, 1, 1], 2),
      ([5, 5, 5, 3, 2, 1, 1], 1)])
    (M := [([6, 6, 1, 0, 0, 0, 0], 1), ([6, 5, 2, 0, 0, 0, 0], 4), ([6, 4, 3, 0, 0, 0, 0], 1),
      ([6, 3, 2, 2, 0, 0, 0], 3), ([4, 4, 4, 1, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 5/14
theorem v2_7_22_14 : IsValue 22 14 7 (thm2Formula 22 14 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 14)
    (L := [([6, 5, 5, 3, 1, 1, 1], 2), ([5, 5, 5, 4, 1, 1, 1], 1), ([4, 3, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 6, 2, 0, 0, 0, 0], 1), ([6, 4, 4, 0, 0, 0, 0], 2), ([6, 4, 2, 2, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 46/147
theorem v5_7_22_15 : IsValue 22 15 7 (Vstar 22 15 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 15)
    (L := [([6, 5, 5, 3, 1, 1, 1], 9), ([5, 5, 5, 4, 1, 1, 1], 4), ([5, 3, 3, 3, 3, 3, 2], 3),
      ([4, 3, 3, 3, 3, 3, 3], 2)])
    (M := [([6, 5, 2, 2, 0, 0, 0], 1), ([6, 4, 4, 1, 0, 0, 0], 1), ([6, 4, 3, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/49
theorem v2_7_22_16 : IsValue 22 16 7 (thm2Formula 22 16 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 16)
    (L := [([6, 6, 3, 3, 2, 1, 1], 3), ([5, 5, 5, 4, 1, 1, 1], 4), ([5, 5, 5, 3, 2, 1, 1], 3),
      ([4, 3, 3, 3, 3, 3, 3], 2)])
    (M := [([6, 6, 2, 2, 0, 0, 0], 2), ([4, 4, 4, 4, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 65/294
theorem v5_7_22_17 : IsValue 22 17 7 (Vstar 22 17 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 17)
    (L := [([6, 5, 3, 3, 3, 1, 1], 3), ([5, 5, 5, 4, 1, 1, 1], 2), ([5, 5, 3, 3, 3, 2, 1], 1)])
    (M := [([6, 6, 2, 2, 1, 0, 0], 2), ([6, 5, 2, 2, 2, 0, 0], 1), ([6, 4, 4, 3, 0, 0, 0], 2),
      ([5, 4, 4, 4, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/98
theorem v2_7_22_18 : IsValue 22 18 7 (thm2Formula 22 18 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 18)
    (L := [([6, 5, 3, 3, 3, 1, 1], 1), ([6, 3, 3, 3, 3, 3, 1], 1), ([5, 5, 5, 4, 1, 1, 1], 2)])
    (M := [([6, 6, 4, 2, 0, 0, 0], 2), ([6, 6, 2, 2, 2, 0, 0], 1), ([4, 4, 4, 4, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/147
theorem v5_7_22_19 : IsValue 22 19 7 (Vstar 22 19 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 19)
    (L := [([6, 5, 3, 3, 3, 1, 1], 2), ([6, 3, 3, 3, 3, 3, 1], 1), ([5, 5, 5, 4, 1, 1, 1], 2),
      ([5, 5, 5, 3, 2, 1, 1], 1)])
    (M := [([6, 6, 6, 1, 0, 0, 0], 3), ([6, 5, 4, 4, 0, 0, 0], 5), ([6, 4, 4, 4, 1, 0, 0], 2),
      ([6, 3, 2, 2, 2, 2, 2], 4), ([4, 4, 4, 4, 3, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 4/49
theorem v2_7_22_20 : IsValue 22 20 7 (thm2Formula 22 20 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 20)
    (L := [([6, 5, 3, 3, 3, 1, 1], 4), ([5, 5, 5, 4, 1, 1, 1], 2), ([5, 5, 5, 3, 2, 1, 1], 1),
      ([5, 5, 3, 3, 3, 2, 1], 1)])
    (M := [([6, 6, 4, 4, 0, 0, 0], 2), ([6, 4, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/294
theorem v5_7_22_21 : IsValue 22 21 7 (Vstar 22 21 7) :=
  isValue_of_checkK (K := 7) (A := 22) (B := 21)
    (L := [([6, 6, 6, 1, 1, 1, 1], 29), ([6, 5, 4, 4, 3, 0, 0], 44), ([6, 5, 3, 2, 2, 2, 2], 32),
      ([6, 4, 4, 4, 4, 0, 0], 5), ([4, 4, 4, 4, 3, 3, 0], 10)])
    (M := [([6, 6, 6, 2, 1, 0, 0], 7), ([6, 6, 2, 2, 2, 2, 1], 1), ([6, 5, 2, 2, 2, 2, 2], 5),
      ([6, 4, 4, 4, 3, 0, 0], 8), ([5, 4, 4, 4, 4, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 36/49
theorem v2_7_23_6 : IsValue 23 6 7 (thm2Formula 23 6 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 6)
    (L := [([7, 7, 2, 2, 2, 2, 1], 1), ([7, 6, 2, 2, 2, 2, 2], 1), ([4, 4, 3, 3, 3, 3, 3], 5)])
    (M := [([6, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 34/49
theorem v5_7_23_7 : IsValue 23 7 7 (Vstar 23 7 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 7)
    (L := [([5, 5, 5, 4, 2, 1, 1], 1), ([4, 4, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 1, 0, 0, 0, 0, 0], 1), ([5, 2, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 95/147
theorem v2_7_23_8 : IsValue 23 8 7 (thm2Formula 23 8 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 8)
    (L := [([6, 5, 5, 4, 1, 1, 1], 2), ([4, 4, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 2, 0, 0, 0, 0, 0], 2), ([4, 4, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 89/147
theorem v5_7_23_9 : IsValue 23 9 7 (Vstar 23 9 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 9)
    (L := [([6, 6, 6, 2, 1, 1, 1], 1), ([5, 5, 5, 5, 1, 1, 1], 1), ([4, 4, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 3, 0, 0, 0, 0, 0], 2), ([6, 2, 1, 0, 0, 0, 0], 1), ([5, 4, 0, 0, 0, 0, 0], 1),
      ([5, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 82/147
theorem v2_7_23_10 : IsValue 23 10 7 (thm2Formula 23 10 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 10)
    (L := [([6, 6, 5, 2, 2, 1, 1], 13), ([6, 4, 4, 4, 3, 1, 1], 4), ([5, 5, 5, 5, 1, 1, 1], 6),
      ([4, 4, 3, 3, 3, 3, 3], 7)])
    (M := [([6, 4, 0, 0, 0, 0, 0], 3), ([6, 2, 2, 0, 0, 0, 0], 2), ([4, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 76/147
theorem v5_7_23_11 : IsValue 23 11 7 (Vstar 23 11 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 11)
    (L := [([6, 6, 5, 3, 1, 1, 1], 4), ([6, 6, 4, 2, 2, 2, 1], 3), ([6, 5, 5, 4, 1, 1, 1], 13),
      ([5, 3, 3, 3, 3, 3, 3], 6), ([4, 4, 3, 3, 3, 3, 3], 1)])
    (M := [([6, 4, 1, 0, 0, 0, 0], 1), ([6, 3, 2, 0, 0, 0, 0], 1), ([5, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/49
theorem v2_7_23_12 : IsValue 23 12 7 (thm2Formula 23 12 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 12)
    (L := [([6, 5, 5, 4, 1, 1, 1], 6), ([6, 5, 3, 3, 3, 2, 1], 5), ([6, 3, 3, 3, 3, 3, 2], 1)])
    (M := [([6, 6, 0, 0, 0, 0, 0], 2), ([4, 4, 4, 0, 0, 0, 0], 1), ([4, 2, 2, 2, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/7
theorem v5_7_23_13 : IsValue 23 13 7 (Vstar 23 13 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 13)
    (L := [([6, 5, 5, 4, 1, 1, 1], 3), ([6, 5, 3, 3, 3, 2, 1], 2), ([6, 4, 3, 3, 3, 3, 1], 1)])
    (M := [([6, 6, 1, 0, 0, 0, 0], 1), ([6, 5, 2, 0, 0, 0, 0], 1), ([6, 4, 3, 0, 0, 0, 0], 4),
      ([6, 2, 2, 2, 1, 0, 0], 3), ([5, 4, 4, 0, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 8/21
theorem v2_7_23_14 : IsValue 23 14 7 (thm2Formula 23 14 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 14)
    (L := [([6, 5, 5, 4, 1, 1, 1], 1), ([6, 5, 5, 2, 2, 2, 1], 6), ([6, 5, 4, 3, 3, 1, 1], 17)])
    (M := [([6, 6, 2, 0, 0, 0, 0], 1), ([6, 4, 4, 0, 0, 0, 0], 2), ([6, 4, 2, 2, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 50/147
theorem v5_7_23_15 : IsValue 23 15 7 (Vstar 23 15 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 15)
    (L := [([6, 5, 5, 4, 1, 1, 1], 2), ([6, 3, 3, 3, 3, 3, 2], 1)])
    (M := [([6, 5, 2, 2, 0, 0, 0], 1), ([6, 4, 4, 1, 0, 0, 0], 1), ([6, 4, 3, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 43/147
theorem v2_7_23_16 : IsValue 23 16 7 (thm2Formula 23 16 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 16)
    (L := [([6, 5, 5, 4, 1, 1, 1], 26), ([6, 5, 3, 3, 2, 2, 2], 5), ([6, 3, 3, 3, 3, 3, 2], 11)])
    (M := [([6, 6, 4, 0, 0, 0, 0], 8), ([6, 2, 2, 2, 2, 2, 0], 4), ([4, 4, 4, 4, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 37/147
theorem v5_7_23_17 : IsValue 23 17 7 (Vstar 23 17 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 17)
    (L := [([6, 6, 3, 3, 3, 1, 1], 1), ([6, 5, 4, 3, 3, 1, 1], 1), ([5, 5, 5, 4, 2, 1, 1], 1)])
    (M := [([6, 6, 5, 0, 0, 0, 0], 4), ([6, 5, 2, 2, 2, 0, 0], 1), ([6, 4, 4, 3, 0, 0, 0], 6),
      ([6, 4, 2, 2, 2, 1, 0], 6), ([5, 4, 4, 4, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 10/49
theorem v2_7_23_18 : IsValue 23 18 7 (thm2Formula 23 18 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 18)
    (L := [([7, 6, 6, 1, 1, 1, 1], 9), ([6, 6, 6, 2, 1, 1, 1], 8), ([5, 5, 5, 5, 1, 1, 1], 22),
      ([4, 4, 3, 3, 3, 3, 3], 21)])
    (M := [([6, 6, 2, 2, 2, 0, 0], 1), ([6, 4, 4, 4, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 8/49
theorem v5_7_23_19 : IsValue 23 19 7 (Vstar 23 19 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 19)
    (L := [([6, 6, 6, 2, 1, 1, 1], 2), ([6, 6, 3, 3, 3, 1, 1], 4), ([6, 5, 3, 3, 3, 2, 1], 4),
      ([5, 5, 5, 5, 1, 1, 1], 5), ([4, 4, 4, 4, 3, 3, 1], 3)])
    (M := [([6, 6, 3, 2, 2, 0, 0], 2), ([6, 5, 4, 4, 0, 0, 0], 2), ([6, 4, 4, 4, 1, 0, 0], 1),
      ([6, 4, 2, 2, 2, 2, 1], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/147
theorem v2_7_23_20 : IsValue 23 20 7 (thm2Formula 23 20 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 20)
    (L := [([7, 6, 6, 1, 1, 1, 1], 9), ([6, 6, 6, 2, 1, 1, 1], 8), ([5, 5, 5, 5, 1, 1, 1], 22),
      ([4, 4, 3, 3, 3, 3, 3], 21)])
    (M := [([6, 6, 4, 4, 0, 0, 0], 2), ([6, 4, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/147
theorem v5_7_23_21 : IsValue 23 21 7 (Vstar 23 21 7) :=
  isValue_of_checkK (K := 7) (A := 23) (B := 21)
    (L := [([6, 6, 6, 2, 1, 1, 1], 62), ([6, 5, 4, 4, 4, 0, 0], 8), ([6, 4, 4, 3, 2, 2, 2], 19),
      ([5, 5, 5, 4, 4, 0, 0], 28), ([4, 4, 3, 3, 3, 3, 3], 24)])
    (M := [([6, 6, 5, 2, 2, 0, 0], 2), ([6, 6, 4, 4, 1, 0, 0], 3), ([6, 6, 2, 2, 2, 2, 1], 1),
      ([6, 5, 2, 2, 2, 2, 2], 2), ([6, 4, 4, 4, 3, 0, 0], 4)])
    (by norm_num) (by decide +kernel)

-- value 73/98
theorem v2_7_24_6 : IsValue 24 6 7 (thm2Formula 24 6 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 6)
    (L := [([7, 7, 6, 1, 1, 1, 1], 3), ([7, 6, 3, 2, 2, 2, 2], 9), ([4, 4, 4, 3, 3, 3, 3], 16)])
    (M := [([6, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 104/147
theorem v5_7_24_7 : IsValue 24 7 7 (Vstar 24 7 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 7)
    (L := [([6, 5, 5, 5, 1, 1, 1], 1), ([5, 4, 4, 4, 4, 2, 1], 1), ([4, 4, 4, 3, 3, 3, 3], 7)])
    (M := [([6, 1, 0, 0, 0, 0, 0], 1), ([5, 2, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 97/147
theorem v2_7_24_8 : IsValue 24 8 7 (thm2Formula 24 8 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 8)
    (L := [([6, 6, 5, 4, 1, 1, 1], 2), ([4, 4, 4, 3, 3, 3, 3], 1)])
    (M := [([6, 2, 0, 0, 0, 0, 0], 2), ([4, 4, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 61/98
theorem v5_7_24_9 : IsValue 24 9 7 (Vstar 24 9 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 9)
    (L := [([6, 6, 5, 4, 1, 1, 1], 16), ([6, 6, 3, 3, 3, 2, 1], 24), ([6, 6, 3, 3, 2, 2, 2], 3),
      ([6, 5, 5, 5, 1, 1, 1], 13), ([4, 4, 4, 4, 4, 3, 1], 10)])
    (M := [([6, 3, 0, 0, 0, 0, 0], 2), ([6, 2, 1, 0, 0, 0, 0], 1), ([5, 4, 0, 0, 0, 0, 0], 1),
      ([5, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 169/294
theorem v2_7_24_10 : IsValue 24 10 7 (thm2Formula 24 10 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 10)
    (L := [([6, 6, 6, 3, 1, 1, 1], 7), ([6, 6, 5, 2, 2, 2, 1], 54), ([6, 5, 5, 5, 1, 1, 1], 3),
      ([6, 4, 4, 4, 4, 1, 1], 30), ([4, 4, 4, 3, 3, 3, 3], 14)])
    (M := [([6, 4, 0, 0, 0, 0, 0], 3), ([6, 2, 2, 0, 0, 0, 0], 2), ([4, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 79/147
theorem v5_7_24_11 : IsValue 24 11 7 (Vstar 24 11 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 11)
    (L := [([6, 6, 6, 3, 1, 1, 1], 16), ([6, 6, 6, 2, 2, 1, 1], 27), ([6, 5, 5, 5, 1, 1, 1], 30),
      ([6, 4, 4, 4, 4, 1, 1], 3), ([4, 4, 4, 3, 3, 3, 3], 32)])
    (M := [([6, 4, 1, 0, 0, 0, 0], 1), ([6, 3, 2, 0, 0, 0, 0], 1), ([5, 4, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 24/49
theorem v2_7_24_12 : IsValue 24 12 7 (thm2Formula 24 12 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 12)
    (L := [([7, 7, 6, 1, 1, 1, 1], 9), ([6, 5, 5, 5, 1, 1, 1], 38), ([6, 3, 3, 3, 3, 3, 3], 25)])
    (M := [([6, 6, 0, 0, 0, 0, 0], 2), ([4, 4, 4, 0, 0, 0, 0], 1), ([4, 2, 2, 2, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/42
theorem v5_7_24_13 : IsValue 24 13 7 (Vstar 24 13 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 13)
    (L := [([6, 6, 5, 4, 1, 1, 1], 3), ([6, 5, 5, 4, 2, 1, 1], 1), ([6, 4, 3, 3, 3, 3, 2], 2)])
    (M := [([6, 6, 1, 0, 0, 0, 0], 1), ([6, 5, 2, 0, 0, 0, 0], 4), ([6, 4, 3, 0, 0, 0, 0], 4),
      ([4, 4, 4, 1, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 1], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/42
theorem v2_7_24_14 : IsValue 24 14 7 (thm2Formula 24 14 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 14)
    (L := [([6, 6, 4, 3, 3, 1, 1], 3), ([6, 6, 3, 3, 3, 2, 1], 3), ([6, 5, 5, 4, 2, 1, 1], 5),
      ([6, 5, 5, 3, 3, 1, 1], 1)])
    (M := [([6, 6, 2, 0, 0, 0, 0], 1), ([6, 4, 4, 0, 0, 0, 0], 2), ([6, 4, 2, 2, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 18/49
theorem v5_7_24_15 : IsValue 24 15 7 (Vstar 24 15 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 15)
    (L := [([6, 6, 5, 4, 1, 1, 1], 17), ([6, 6, 3, 3, 2, 2, 2], 2), ([6, 4, 3, 3, 3, 3, 2], 7),
      ([5, 5, 5, 5, 2, 1, 1], 2), ([4, 4, 4, 3, 3, 3, 3], 2)])
    (M := [([6, 5, 4, 0, 0, 0, 0], 1), ([6, 4, 4, 1, 0, 0, 0], 1), ([6, 3, 2, 2, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 47/147
theorem v2_7_24_16 : IsValue 24 16 7 (thm2Formula 24 16 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 16)
    (L := [([7, 6, 4, 4, 1, 1, 1], 6), ([7, 3, 3, 3, 3, 3, 2], 12), ([6, 5, 5, 5, 1, 1, 1], 23),
      ([6, 5, 3, 3, 3, 3, 1], 7)])
    (M := [([6, 6, 4, 0, 0, 0, 0], 8), ([6, 2, 2, 2, 2, 2, 0], 4), ([4, 4, 4, 4, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 83/294
theorem v5_7_24_17 : IsValue 24 17 7 (Vstar 24 17 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 17)
    (L := [([6, 6, 5, 4, 1, 1, 1], 9), ([6, 5, 5, 5, 1, 1, 1], 2), ([6, 4, 4, 4, 2, 2, 2], 3),
      ([6, 3, 3, 3, 3, 3, 3], 4)])
    (M := [([6, 6, 3, 2, 0, 0, 0], 2), ([6, 6, 2, 2, 1, 0, 0], 1), ([6, 4, 2, 2, 2, 1, 0], 1),
      ([5, 4, 4, 4, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 23/98
theorem v2_7_24_18 : IsValue 24 18 7 (thm2Formula 24 18 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 18)
    (L := [([6, 6, 6, 2, 2, 1, 1], 29), ([6, 5, 5, 5, 1, 1, 1], 21), ([4, 4, 4, 3, 3, 3, 3], 22)])
    (M := [([6, 6, 2, 2, 2, 0, 0], 1), ([6, 4, 4, 4, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/147
theorem v5_7_24_19 : IsValue 24 19 7 (Vstar 24 19 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 19)
    (L := [([6, 6, 6, 3, 1, 1, 1], 92), ([6, 6, 4, 2, 2, 2, 2], 15), ([5, 5, 4, 4, 4, 1, 1], 43),
      ([5, 5, 3, 3, 3, 3, 2], 42), ([4, 4, 4, 4, 4, 3, 1], 12)])
    (M := [([6, 6, 3, 2, 2, 0, 0], 2), ([6, 5, 4, 4, 0, 0, 0], 1), ([6, 5, 2, 2, 2, 2, 0], 1),
      ([6, 4, 4, 4, 1, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 22/147
theorem v2_7_24_20 : IsValue 24 20 7 (thm2Formula 24 20 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 20)
    (L := [([6, 6, 6, 3, 1, 1, 1], 48), ([5, 5, 5, 5, 2, 1, 1], 14), ([4, 4, 4, 4, 4, 3, 1], 21),
      ([4, 4, 4, 3, 3, 3, 3], 13)])
    (M := [([6, 6, 4, 4, 0, 0, 0], 1), ([6, 6, 4, 2, 2, 0, 0], 1), ([6, 4, 4, 2, 2, 2, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/98
theorem v5_7_24_21 : IsValue 24 21 7 (Vstar 24 21 7) :=
  isValue_of_checkK (K := 7) (A := 24) (B := 21)
    (L := [([6, 6, 6, 3, 1, 1, 1], 3), ([6, 6, 6, 2, 2, 1, 1], 6), ([6, 5, 5, 5, 1, 1, 1], 1),
      ([5, 4, 4, 4, 4, 3, 0], 3), ([5, 4, 3, 3, 3, 3, 3], 2), ([4, 4, 4, 4, 4, 4, 0], 1)])
    (M := [([6, 6, 5, 4, 0, 0, 0], 1), ([6, 6, 4, 4, 1, 0, 0], 1), ([6, 6, 2, 2, 2, 2, 1], 1),
      ([6, 5, 2, 2, 2, 2, 2], 1), ([6, 4, 4, 4, 3, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

end R32

end Blotto
