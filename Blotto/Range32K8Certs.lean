import Blotto.Range32K7Check

/-!
# Theorem 32, `K = 8`: the certificates

For each of the 57 cases `(A, B)` of Theorem 5 of Dziubiński (2025) with `K = 8`, `A ≤ 22`,
optimal strategies of both players certifying the value `V*(A,B,8)`, and for each of the 70
cases of his Theorem 2, strategies certifying `thm2Formula A B 8`.  Each strategy is a list of
partitions of `A` (or `B`) into `8` parts with whole-number weights, played in random order.
The strategies were computed by `programs/lean_gen/bl6_export.py` (exact simplex of
`programs/parts/p07/blotto7.py`); `R32.isValue_of_checkK` turns the kernel-evaluated check into
`IsValue`.
-/

namespace Blotto

namespace R32

-- value 49/64
theorem v2_8_9_2 : IsValue 9 2 8 (thm2Formula 9 2 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 2)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 21/32
theorem v5_8_9_3 : IsValue 9 3 8 (Vstar 9 3 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 3)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/32
theorem v2_8_9_4 : IsValue 9 4 8 (thm2Formula 9 4 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 4)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 27/64
theorem v5_8_9_5 : IsValue 9 5 8 (Vstar 9 5 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 5)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/64
theorem v2_8_9_6 : IsValue 9 6 8 (thm2Formula 9 6 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 6)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/16
theorem v5_8_9_7 : IsValue 9 7 8 (Vstar 9 7 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 7)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/16
theorem v2_8_9_8 : IsValue 9 8 8 (thm2Formula 9 8 8) :=
  isValue_of_checkK (K := 8) (A := 9) (B := 8)
    (L := [([2, 1, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/32
theorem v2_8_10_2 : IsValue 10 2 8 (thm2Formula 10 2 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 2)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/16
theorem v5_8_10_3 : IsValue 10 3 8 (Vstar 10 3 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 3)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 9/16
theorem v2_8_10_4 : IsValue 10 4 8 (thm2Formula 10 4 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 4)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 15/32
theorem v5_8_10_5 : IsValue 10 5 8 (Vstar 10 5 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 5)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/32
theorem v2_8_10_6 : IsValue 10 6 8 (thm2Formula 10 6 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 6)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/4
theorem v5_8_10_7 : IsValue 10 7 8 (Vstar 10 7 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 7)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/8
theorem v2_8_10_8 : IsValue 10 8 8 (thm2Formula 10 8 8) :=
  isValue_of_checkK (K := 8) (A := 10) (B := 8)
    (L := [([2, 2, 1, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 51/64
theorem v2_8_11_2 : IsValue 11 2 8 (thm2Formula 11 2 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 2)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/32
theorem v5_8_11_3 : IsValue 11 3 8 (Vstar 11 3 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 3)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/32
theorem v2_8_11_4 : IsValue 11 4 8 (thm2Formula 11 4 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 4)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 33/64
theorem v5_8_11_5 : IsValue 11 5 8 (Vstar 11 5 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 5)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/64
theorem v2_8_11_6 : IsValue 11 6 8 (thm2Formula 11 6 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 6)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/16
theorem v5_8_11_7 : IsValue 11 7 8 (Vstar 11 7 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 7)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/16
theorem v2_8_11_8 : IsValue 11 8 8 (thm2Formula 11 8 8) :=
  isValue_of_checkK (K := 8) (A := 11) (B := 8)
    (L := [([2, 2, 2, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/16
theorem v2_8_12_2 : IsValue 12 2 8 (thm2Formula 12 2 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 2)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/4
theorem v5_8_12_3 : IsValue 12 3 8 (Vstar 12 3 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 3)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/8
theorem v2_8_12_4 : IsValue 12 4 8 (thm2Formula 12 4 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 4)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 9/16
theorem v5_8_12_5 : IsValue 12 5 8 (Vstar 12 5 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 5)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/16
theorem v2_8_12_6 : IsValue 12 6 8 (thm2Formula 12 6 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 6)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/8
theorem v5_8_12_7 : IsValue 12 7 8 (Vstar 12 7 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 7)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/4
theorem v2_8_12_8 : IsValue 12 8 8 (thm2Formula 12 8 8) :=
  isValue_of_checkK (K := 8) (A := 12) (B := 8)
    (L := [([2, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 53/64
theorem v2_8_13_2 : IsValue 13 2 8 (thm2Formula 13 2 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 2)
    (L := [([2, 2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 49/64
theorem v5_8_13_3 : IsValue 13 3 8 (Vstar 13 3 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 3)
    (L := [([3, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 21/32
theorem v2_8_13_4 : IsValue 13 4 8 (thm2Formula 13 4 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 4)
    (L := [([2, 2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/32
theorem v5_8_13_5 : IsValue 13 5 8 (Vstar 13 5 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 5)
    (L := [([3, 2, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/64
theorem v2_8_13_6 : IsValue 13 6 8 (thm2Formula 13 6 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 6)
    (L := [([2, 2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 27/64
theorem v5_8_13_7 : IsValue 13 7 8 (Vstar 13 7 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 7)
    (L := [([3, 3, 2, 1, 1, 1, 1, 1], 1), ([2, 2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/16
theorem v2_8_13_8 : IsValue 13 8 8 (thm2Formula 13 8 8) :=
  isValue_of_checkK (K := 8) (A := 13) (B := 8)
    (L := [([2, 2, 2, 2, 2, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 27/32
theorem v2_8_14_2 : IsValue 14 2 8 (thm2Formula 14 2 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 2)
    (L := [([2, 2, 2, 2, 2, 2, 1, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/32
theorem v5_8_14_3 : IsValue 14 3 8 (Vstar 14 3 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 3)
    (L := [([3, 3, 3, 1, 1, 1, 1, 1], 2), ([2, 2, 2, 2, 2, 2, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/16
theorem v2_8_14_4 : IsValue 14 4 8 (thm2Formula 14 4 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 4)
    (L := [([2, 2, 2, 2, 2, 2, 1, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/8
theorem v5_8_14_5 : IsValue 14 5 8 (Vstar 14 5 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 5)
    (L := [([3, 3, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0, 0], 1), ([2, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/32
theorem v2_8_14_6 : IsValue 14 6 8 (thm2Formula 14 6 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 6)
    (L := [([3, 3, 3, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 15/32
theorem v5_8_14_7 : IsValue 14 7 8 (Vstar 14 7 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 7)
    (L := [([3, 3, 2, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0, 0], 1), ([2, 2, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/8
theorem v2_8_14_8 : IsValue 14 8 8 (thm2Formula 14 8 8) :=
  isValue_of_checkK (K := 8) (A := 14) (B := 8)
    (L := [([3, 3, 3, 1, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 55/64
theorem v2_8_15_2 : IsValue 15 2 8 (thm2Formula 15 2 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 2)
    (L := [([2, 2, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([2, 0, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 51/64
theorem v5_8_15_3 : IsValue 15 3 8 (Vstar 15 3 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 3)
    (L := [([3, 3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 1, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/32
theorem v2_8_15_4 : IsValue 15 4 8 (thm2Formula 15 4 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 4)
    (L := [([2, 2, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 21/32
theorem v5_8_15_5 : IsValue 15 5 8 (Vstar 15 5 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 5)
    (L := [([3, 3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 37/64
theorem v2_8_15_6 : IsValue 15 6 8 (thm2Formula 15 6 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 6)
    (L := [([3, 3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 33/64
theorem v5_8_15_7 : IsValue 15 7 8 (Vstar 15 7 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 7)
    (L := [([3, 3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([3, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/16
theorem v2_8_15_8 : IsValue 15 8 8 (thm2Formula 15 8 8) :=
  isValue_of_checkK (K := 8) (A := 15) (B := 8)
    (L := [([3, 3, 3, 2, 1, 1, 1, 1], 1)])
    (M := [([2, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 73/96
theorem v2_8_17_4 : IsValue 17 4 8 (thm2Formula 17 4 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 4)
    (L := [([4, 2, 2, 2, 2, 2, 2, 1], 2), ([3, 2, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 45/64
theorem v5_8_17_5 : IsValue 17 5 8 (Vstar 17 5 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 5)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 41/64
theorem v2_8_17_6 : IsValue 17 6 8 (thm2Formula 17 6 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 6)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/12
theorem v5_8_17_7 : IsValue 17 7 8 (Vstar 17 7 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 7)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 3, 0, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/48
theorem v2_8_17_8 : IsValue 17 8 8 (thm2Formula 17 8 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 8)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 89/192
theorem v5_8_17_9 : IsValue 17 9 8 (Vstar 17 9 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 9)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 1, 0, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 77/192
theorem v2_8_17_10 : IsValue 17 10 8 (thm2Formula 17 10 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 10)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/32
theorem v5_8_17_11 : IsValue 17 11 8 (Vstar 17 11 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 11)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 2, 1, 0, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 9/32
theorem v2_8_17_12 : IsValue 17 12 8 (thm2Formula 17 12 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 12)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 2, 2, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 43/192
theorem v5_8_17_13 : IsValue 17 13 8 (Vstar 17 13 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 13)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 3, 2, 0, 0, 0, 0], 1), ([4, 3, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 31/192
theorem v2_8_17_14 : IsValue 17 14 8 (thm2Formula 17 14 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 14)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 5/48
theorem v5_8_17_15 : IsValue 17 15 8 (Vstar 17 15 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 15)
    (L := [([4, 3, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 3, 0, 0, 0, 0], 9), ([4, 4, 4, 2, 1, 0, 0, 0], 4), ([2, 2, 2, 2, 2, 2, 2, 1], 5)])
    (by norm_num) (by decide +kernel)

-- value 1/24
theorem v2_8_17_16 : IsValue 17 16 8 (thm2Formula 17 16 8) :=
  isValue_of_checkK (K := 8) (A := 17) (B := 16)
    (L := [([5, 4, 3, 1, 1, 1, 1, 1], 31), ([4, 4, 4, 1, 1, 1, 1, 1], 6), ([3, 3, 3, 3, 3, 1, 1, 0], 49),
      ([3, 2, 2, 2, 2, 2, 2, 2], 7)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 37/48
theorem v2_8_18_4 : IsValue 18 4 8 (thm2Formula 18 4 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 4)
    (L := [([5, 2, 2, 2, 2, 2, 2, 1], 1), ([4, 2, 2, 2, 2, 2, 2, 2], 2)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/32
theorem v5_8_18_5 : IsValue 18 5 8 (Vstar 18 5 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 5)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 1, 0, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 21/32
theorem v2_8_18_6 : IsValue 18 6 8 (thm2Formula 18 6 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 6)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/48
theorem v5_8_18_7 : IsValue 18 7 8 (Vstar 18 7 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 7)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 3, 0, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/24
theorem v2_8_18_8 : IsValue 18 8 8 (thm2Formula 18 8 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 8)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 47/96
theorem v5_8_18_9 : IsValue 18 9 8 (Vstar 18 9 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 9)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 4, 1, 0, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 41/96
theorem v2_8_18_10 : IsValue 18 10 8 (thm2Formula 18 10 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 10)
    (L := [([5, 5, 3, 1, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 1, 1, 1], 2)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/8
theorem v5_8_18_11 : IsValue 18 11 8 (Vstar 18 11 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 11)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 4, 2, 1, 0, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/16
theorem v2_8_18_12 : IsValue 18 12 8 (thm2Formula 18 12 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 12)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 0, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/96
theorem v5_8_18_13 : IsValue 18 13 8 (Vstar 18 13 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 13)
    (L := [([4, 4, 4, 2, 1, 1, 1, 1], 4), ([3, 3, 3, 3, 3, 1, 1, 1], 4), ([3, 3, 3, 3, 2, 2, 1, 1], 1)])
    (M := [([4, 4, 4, 1, 0, 0, 0, 0], 5), ([4, 3, 2, 2, 2, 0, 0, 0], 6), ([4, 2, 2, 2, 2, 1, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/96
theorem v2_8_18_14 : IsValue 18 14 8 (thm2Formula 18 14 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 14)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 3), ([4, 3, 3, 3, 2, 1, 1, 1], 2), ([3, 3, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 7/48
theorem v5_8_18_15 : IsValue 18 15 8 (Vstar 18 15 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 15)
    (L := [([4, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 3, 2, 1, 1, 1], 2)])
    (M := [([4, 4, 4, 3, 0, 0, 0, 0], 9), ([4, 4, 4, 2, 1, 0, 0, 0], 4), ([2, 2, 2, 2, 2, 2, 2, 1], 5)])
    (by norm_num) (by decide +kernel)

-- value 1/12
theorem v2_8_18_16 : IsValue 18 16 8 (thm2Formula 18 16 8) :=
  isValue_of_checkK (K := 8) (A := 18) (B := 16)
    (L := [([5, 5, 2, 2, 1, 1, 1, 1], 3), ([5, 4, 4, 1, 1, 1, 1, 1], 4), ([4, 3, 3, 3, 3, 2, 0, 0], 6),
      ([3, 3, 3, 3, 3, 2, 1, 0], 2)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 25/32
theorem v2_8_19_4 : IsValue 19 4 8 (thm2Formula 19 4 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 4)
    (L := [([4, 4, 2, 2, 2, 2, 2, 1], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 47/64
theorem v5_8_19_5 : IsValue 19 5 8 (Vstar 19 5 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 5)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 1, 0, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 43/64
theorem v2_8_19_6 : IsValue 19 6 8 (thm2Formula 19 6 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 6)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/8
theorem v5_8_19_7 : IsValue 19 7 8 (Vstar 19 7 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 7)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 3, 0, 0, 0, 0, 0, 0], 2), ([4, 2, 1, 0, 0, 0, 0, 0], 3), ([3, 2, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 9/16
theorem v2_8_19_8 : IsValue 19 8 8 (thm2Formula 19 8 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 8)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 33/64
theorem v5_8_19_9 : IsValue 19 9 8 (Vstar 19 9 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 9)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 1, 0, 0, 0, 0, 0], 3), ([4, 3, 2, 0, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 29/64
theorem v2_8_19_10 : IsValue 19 10 8 (thm2Formula 19 10 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 10)
    (L := [([5, 4, 3, 3, 1, 1, 1, 1], 1), ([4, 4, 4, 3, 1, 1, 1, 1], 3), ([3, 3, 3, 2, 2, 2, 2, 2], 2)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/32
theorem v5_8_19_11 : IsValue 19 11 8 (Vstar 19 11 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 11)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 3, 0, 0, 0, 0, 0], 2), ([4, 4, 2, 1, 0, 0, 0, 0], 1), ([2, 2, 2, 2, 2, 1, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/32
theorem v2_8_19_12 : IsValue 19 12 8 (thm2Formula 19 12 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 12)
    (L := [([4, 4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 2, 2, 2, 2, 1], 1)])
    (M := [([4, 4, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/64
theorem v5_8_19_13 : IsValue 19 13 8 (Vstar 19 13 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 13)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 1, 0, 0, 0, 0], 2), ([4, 4, 2, 2, 1, 0, 0, 0], 1), ([4, 3, 2, 2, 2, 0, 0, 0], 3)])
    (by norm_num) (by decide +kernel)

-- value 15/64
theorem v2_8_19_14 : IsValue 19 14 8 (thm2Formula 19 14 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 14)
    (L := [([4, 4, 4, 3, 1, 1, 1, 1], 1), ([4, 3, 3, 2, 2, 2, 2, 1], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 7), ([2, 2, 2, 2, 2, 2, 2, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 3/16
theorem v5_8_19_15 : IsValue 19 15 8 (Vstar 19 15 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 15)
    (L := [([4, 4, 3, 3, 2, 1, 1, 1], 1)])
    (M := [([4, 4, 4, 3, 0, 0, 0, 0], 9), ([4, 4, 4, 2, 1, 0, 0, 0], 4), ([2, 2, 2, 2, 2, 2, 2, 1], 5)])
    (by norm_num) (by decide +kernel)

-- value 1/8
theorem v2_8_19_16 : IsValue 19 16 8 (thm2Formula 19 16 8) :=
  isValue_of_checkK (K := 8) (A := 19) (B := 16)
    (L := [([5, 4, 4, 2, 1, 1, 1, 1], 3), ([3, 3, 3, 3, 3, 3, 1, 0], 2)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/24
theorem v2_8_20_4 : IsValue 20 4 8 (thm2Formula 20 4 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 4)
    (L := [([5, 4, 2, 2, 2, 2, 2, 1], 2), ([5, 3, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/4
theorem v5_8_20_5 : IsValue 20 5 8 (Vstar 20 5 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 5)
    (L := [([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 0, 0, 0, 0, 0, 0, 0], 1), ([4, 1, 0, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/16
theorem v2_8_20_6 : IsValue 20 6 8 (thm2Formula 20 6 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 6)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 2), ([4, 4, 3, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 31/48
theorem v5_8_20_7 : IsValue 20 7 8 (Vstar 20 7 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 7)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 8), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 2, 0, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/12
theorem v2_8_20_8 : IsValue 20 8 8 (thm2Formula 20 8 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 8)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 8), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 13/24
theorem v5_8_20_9 : IsValue 20 9 8 (Vstar 20 9 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 9)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 8), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/48
theorem v2_8_20_10 : IsValue 20 10 8 (thm2Formula 20 10 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 10)
    (L := [([5, 5, 5, 1, 1, 1, 1, 1], 1), ([4, 4, 3, 3, 3, 1, 1, 1], 5)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/16
theorem v5_8_20_11 : IsValue 20 11 8 (Vstar 20 11 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 11)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 8), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 2, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 3, 0, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 3/8
theorem v2_8_20_12 : IsValue 20 12 8 (thm2Formula 20 12 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 12)
    (L := [([4, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/3
theorem v5_8_20_13 : IsValue 20 13 8 (Vstar 20 13 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 13)
    (L := [([4, 4, 4, 3, 2, 1, 1, 1], 8), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 2, 2, 2, 2, 0, 0, 0], 1), ([4, 4, 4, 1, 0, 0, 0, 0], 1), ([4, 4, 3, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/48
theorem v2_8_20_14 : IsValue 20 14 8 (thm2Formula 20 14 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 14)
    (L := [([4, 4, 4, 4, 1, 1, 1, 1], 1), ([4, 4, 3, 2, 2, 2, 2, 1], 2)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 11/48
theorem v5_8_20_15 : IsValue 20 15 8 (Vstar 20 15 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 15)
    (L := [([4, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([5, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 4, 3, 0, 0, 0, 0], 1), ([4, 2, 2, 2, 2, 2, 1, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 1/6
theorem v2_8_20_16 : IsValue 20 16 8 (thm2Formula 20 16 8) :=
  isValue_of_checkK (K := 8) (A := 20) (B := 16)
    (L := [([4, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 77/96
theorem v2_8_21_4 : IsValue 21 4 8 (thm2Formula 21 4 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 4)
    (L := [([5, 5, 2, 2, 2, 2, 2, 1], 1), ([5, 4, 3, 2, 2, 2, 2, 1], 2)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 73/96
theorem v5_8_21_5 : IsValue 21 5 8 (Vstar 21 5 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 5)
    (L := [([5, 5, 3, 2, 2, 2, 1, 1], 1), ([3, 3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([5, 0, 0, 0, 0, 0, 0, 0], 1), ([4, 1, 0, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 45/64
theorem v2_8_21_6 : IsValue 21 6 8 (thm2Formula 21 6 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 6)
    (L := [([5, 4, 4, 3, 2, 1, 1, 1], 1), ([5, 4, 3, 3, 3, 1, 1, 1], 2)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 127/192
theorem v5_8_21_7 : IsValue 21 7 8 (Vstar 21 7 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 7)
    (L := [([5, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 2, 2, 2], 1)])
    (M := [([5, 2, 0, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 29/48
theorem v2_8_21_8 : IsValue 21 8 8 (thm2Formula 21 8 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 8)
    (L := [([5, 5, 5, 2, 1, 1, 1, 1], 1), ([4, 4, 4, 3, 3, 1, 1, 1], 8)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 9/16
theorem v5_8_21_9 : IsValue 21 9 8 (Vstar 21 9 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 9)
    (L := [([5, 5, 3, 2, 2, 2, 1, 1], 1), ([4, 4, 4, 3, 3, 1, 1, 1], 2)])
    (M := [([5, 2, 2, 0, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0, 0], 1), ([4, 3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 97/192
theorem v2_8_21_10 : IsValue 21 10 8 (thm2Formula 21 10 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 10)
    (L := [([5, 5, 4, 3, 1, 1, 1, 1], 3), ([5, 4, 4, 4, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 89/192
theorem v5_8_21_11 : IsValue 21 11 8 (Vstar 21 11 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 11)
    (L := [([5, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 2, 2, 2], 1)])
    (M := [([5, 4, 2, 0, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0, 0], 1), ([4, 3, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/32
theorem v2_8_21_12 : IsValue 21 12 8 (thm2Formula 21 12 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 12)
    (L := [([5, 5, 4, 3, 1, 1, 1, 1], 3), ([5, 4, 4, 4, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 2, 2, 2], 2)])
    (M := [([4, 4, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 35/96
theorem v5_8_21_13 : IsValue 21 13 8 (Vstar 21 13 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 13)
    (L := [([5, 5, 3, 2, 2, 2, 1, 1], 1), ([4, 4, 4, 3, 3, 1, 1, 1], 2)])
    (M := [([5, 2, 2, 2, 2, 0, 0, 0], 1), ([4, 4, 4, 1, 0, 0, 0, 0], 1), ([4, 4, 3, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 59/192
theorem v2_8_21_14 : IsValue 21 14 8 (thm2Formula 21 14 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 14)
    (L := [([5, 4, 4, 4, 1, 1, 1, 1], 2), ([5, 3, 3, 2, 2, 2, 2, 2], 9), ([4, 4, 4, 4, 2, 1, 1, 1], 13)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 17/64
theorem v5_8_21_15 : IsValue 21 15 8 (Vstar 21 15 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 15)
    (L := [([5, 4, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 2, 2, 2], 1)])
    (M := [([5, 4, 4, 2, 0, 0, 0, 0], 3), ([4, 4, 4, 3, 0, 0, 0, 0], 3), ([4, 4, 4, 2, 1, 0, 0, 0], 1),
      ([2, 2, 2, 2, 2, 2, 2, 1], 2)])
    (by norm_num) (by decide +kernel)

-- value 5/24
theorem v2_8_21_16 : IsValue 21 16 8 (thm2Formula 21 16 8) :=
  isValue_of_checkK (K := 8) (A := 21) (B := 16)
    (L := [([5, 4, 4, 4, 1, 1, 1, 1], 1), ([4, 4, 4, 3, 3, 1, 1, 1], 5)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

-- value 13/16
theorem v2_8_22_4 : IsValue 22 4 8 (thm2Formula 22 4 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 4)
    (L := [([5, 5, 2, 2, 2, 2, 2, 2], 1)])
    (M := [([4, 0, 0, 0, 0, 0, 0, 0], 2), ([2, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 37/48
theorem v5_8_22_5 : IsValue 22 5 8 (Vstar 22 5 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 5)
    (L := [([5, 5, 2, 2, 2, 2, 2, 2], 1), ([5, 3, 3, 3, 3, 3, 1, 1], 2)])
    (M := [([5, 0, 0, 0, 0, 0, 0, 0], 1), ([4, 1, 0, 0, 0, 0, 0, 0], 1), ([3, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 23/32
theorem v2_8_22_6 : IsValue 22 6 8 (thm2Formula 22 6 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 6)
    (L := [([5, 4, 4, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 2, 0, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 65/96
theorem v5_8_22_7 : IsValue 22 7 8 (Vstar 22 7 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 7)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([5, 2, 0, 0, 0, 0, 0, 0], 1), ([4, 3, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 1, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 5/8
theorem v2_8_22_8 : IsValue 22 8 8 (thm2Formula 22 8 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 8)
    (L := [([5, 5, 5, 3, 1, 1, 1, 1], 2), ([4, 4, 4, 4, 3, 1, 1, 1], 4), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([4, 4, 0, 0, 0, 0, 0, 0], 1), ([4, 2, 2, 0, 0, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 7/12
theorem v5_8_22_9 : IsValue 22 9 8 (Vstar 22 9 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 9)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([5, 2, 2, 0, 0, 0, 0, 0], 1), ([4, 4, 1, 0, 0, 0, 0, 0], 1), ([4, 3, 2, 0, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 17/32
theorem v2_8_22_10 : IsValue 22 10 8 (thm2Formula 22 10 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 10)
    (L := [([5, 5, 5, 3, 1, 1, 1, 1], 2), ([5, 4, 4, 3, 3, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([4, 4, 2, 0, 0, 0, 0, 0], 2), ([4, 2, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 47/96
theorem v5_8_22_11 : IsValue 22 11 8 (Vstar 22 11 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 11)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([5, 2, 2, 2, 0, 0, 0, 0], 1), ([4, 4, 3, 0, 0, 0, 0, 0], 1), ([4, 4, 2, 1, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 7/16
theorem v2_8_22_12 : IsValue 22 12 8 (thm2Formula 22 12 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 12)
    (L := [([5, 4, 4, 3, 3, 1, 1, 1], 1)])
    (M := [([4, 4, 2, 2, 0, 0, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 19/48
theorem v5_8_22_13 : IsValue 22 13 8 (Vstar 22 13 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 13)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([5, 4, 4, 0, 0, 0, 0, 0], 1), ([4, 4, 4, 1, 0, 0, 0, 0], 1), ([3, 2, 2, 2, 2, 2, 0, 0], 1)])
    (by norm_num) (by decide +kernel)

-- value 11/32
theorem v2_8_22_14 : IsValue 22 14 8 (thm2Formula 22 14 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 14)
    (L := [([5, 4, 4, 4, 2, 1, 1, 1], 2), ([5, 3, 3, 3, 2, 2, 2, 2], 1)])
    (M := [([4, 4, 4, 2, 0, 0, 0, 0], 1), ([4, 4, 2, 2, 2, 0, 0, 0], 2)])
    (by norm_num) (by decide +kernel)

-- value 29/96
theorem v5_8_22_15 : IsValue 22 15 8 (Vstar 22 15 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 15)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([5, 4, 4, 2, 0, 0, 0, 0], 3), ([4, 4, 4, 3, 0, 0, 0, 0], 3), ([4, 4, 4, 2, 1, 0, 0, 0], 1),
      ([2, 2, 2, 2, 2, 2, 2, 1], 2)])
    (by norm_num) (by decide +kernel)

-- value 1/4
theorem v2_8_22_16 : IsValue 22 16 8 (thm2Formula 22 16 8) :=
  isValue_of_checkK (K := 8) (A := 22) (B := 16)
    (L := [([5, 5, 4, 4, 1, 1, 1, 1], 2), ([3, 3, 3, 3, 3, 3, 2, 2], 1)])
    (M := [([4, 4, 4, 4, 0, 0, 0, 0], 2), ([2, 2, 2, 2, 2, 2, 2, 2], 1)])
    (by norm_num) (by decide +kernel)

end R32

end Blotto
