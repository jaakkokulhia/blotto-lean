import Blotto.Check3

/-!
# Item B1: finite certificates (Proposition 31, Theorem 34, the example of Section 16)

* Proposition 31: `v(4,3,3) = 2/9`, with A playing `(2,1,1)` and B playing `(2,1,0)`, each in a
  uniformly random order, whereas the printed formula (15) gives `5/18` at `(4,3,3)`, a case that
  satisfies the hypotheses of Theorem 5 of Dziubiński (2025).  So that theorem is false as printed.
* Theorem 34: the values of the six games with `K = 3` and `A ∈ {7, 13, 19}` excepted from that
  theorem, with the optimal strategies of Appendix A: `V*(A,B,3)` for `(7,5)`, `(13,9)`, `(19,13)`,
  and `43/288`, `47/225`, `367/3564`, each below `V*`, for `(13,11)`, `(19,15)`, `(19,17)`.
* Section 16: `v(12,4,3) = 7/9`, with the partitions `(5,5,2)` and `(4,0,0)`.

Each value is certified by `isValue_of_check`, whose checks the kernel evaluates (`decide +kernel`;
no `native_decide`).
-/

namespace Blotto

/-- The printed formula (15): with `m = ⌊A/K⌋` and `R = A - Km`,
`(A-B)/A - (B/A)·R(K-R)/((A-R)(A+K-R)) + max(R, K-R)/((A-R)(A+K-R))`. -/
def printed (A B K : ℕ) : ℚ :=
  let R : ℚ := (A % K : ℕ)
  ((A : ℚ) - B) / A - (B / A) * (R * (K - R)) / ((A - R) * (A + K - R)) +
    max R (K - R) / ((A - R) * (A + K - R))

/-- `V*`: the printed formula with `min(R, K-R)` in place of `max(R, K-R)`. -/
def Vstar (A B K : ℕ) : ℚ :=
  let R : ℚ := (A % K : ℕ)
  ((A : ℚ) - B) / A - (B / A) * (R * (K - R)) / ((A - R) * (A + K - R)) +
    min R (K - R) / ((A - R) * (A + K - R))

/-- The hypotheses of Theorem 5 of Dziubiński (2025): `K ≥ 2`, `A > K`, `K ∤ A`, `B` odd with
`2m < B ≤ Km` where `m = ⌊A/K⌋`, and not `K = 3` with `A ∈ {7, 13, 19}`. -/
def Thm5Hyp (A B K : ℕ) : Prop :=
  2 ≤ K ∧ K < A ∧ ¬ K ∣ A ∧ B % 2 = 1 ∧ 2 * (A / K) < B ∧ B ≤ K * (A / K) ∧
    ¬ (K = 3 ∧ (A = 7 ∨ A = 13 ∨ A = 19))

instance (A B K : ℕ) : Decidable (Thm5Hyp A B K) := by unfold Thm5Hyp; infer_instance

/-- Proposition 31: `v(4,3,3) = 2/9`; the printed formula gives `5/18` there, although `(4,3,3)`
satisfies the hypotheses of Theorem 5 of Dziubiński (2025); and `V*(4,3,3) = 2/9`. -/
theorem prop31 :
    IsValue 4 3 3 (2 / 9) ∧ Thm5Hyp 4 3 3 ∧ printed 4 3 3 = 5 / 18 ∧
      ¬ IsValue 4 3 3 (printed 4 3 3) ∧ Vstar 4 3 3 = 2 / 9 := by
  have hv : IsValue 4 3 3 (2 / 9) := by
    have := isValue_of_check (A := 4) (B := 3) (L := [([2, 1, 1], 1)]) (M := [([2, 1, 0], 1)])
      (p := 2) (q := 9) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    simpa using this
  have hp : printed 4 3 3 = 5 / 18 := by norm_num [printed]
  refine ⟨hv, by decide, hp, fun h => ?_, by norm_num [Vstar]⟩
  have := hv.unique h
  rw [hp] at this
  norm_num at this

-- (7,5): value 5/18, corrected 5/18, printed 8/27
def xi_7_5 : List (List ℕ × ℕ) :=
  [([3, 3, 1], 1), ([3, 2, 2], 1)]
def eta_7_5 : List (List ℕ × ℕ) :=
  [([4, 1, 0], 1), ([3, 2, 0], 1)]

-- (13,9): value 11/36, corrected 11/36, printed 14/45
def xi_13_9 : List (List ℕ × ℕ) :=
  [([7, 5, 1], 1), ([5, 5, 3], 1), ([5, 4, 4], 2)]
def eta_13_9 : List (List ℕ × ℕ) :=
  [([8, 1, 0], 1), ([7, 2, 0], 1), ([6, 3, 0], 1), ([5, 4, 0], 1)]

-- (13,11): value 43/288, corrected 3/20, printed 7/45
def xi_13_11 : List (List ℕ × ℕ) :=
  [([8, 4, 1], 24), ([8, 3, 2], 12), ([7, 5, 1], 23), ([7, 3, 3], 14), ([6, 6, 1], 14),
    ([5, 5, 3], 9)]
def eta_13_11 : List (List ℕ × ℕ) :=
  [([8, 3, 0], 7), ([8, 2, 1], 3), ([7, 4, 0], 7), ([7, 2, 2], 4), ([6, 5, 0], 8), ([5, 4, 2], 3)]

-- (19,13): value 17/54, corrected 17/54, printed 20/63
def xi_19_13 : List (List ℕ × ℕ) :=
  [([11, 7, 1], 1), ([11, 5, 3], 1), ([11, 4, 4], 1), ([9, 8, 2], 2), ([9, 5, 5], 1)]
def eta_19_13 : List (List ℕ × ℕ) :=
  [([12, 1, 0], 1), ([11, 2, 0], 1), ([10, 3, 0], 1), ([9, 4, 0], 1), ([8, 5, 0], 1),
    ([7, 6, 0], 1)]

-- (19,15): value 47/225, corrected 79/378, printed 40/189
def xi_19_15 : List (List ℕ × ℕ) :=
  [([12, 6, 1], 19), ([12, 5, 2], 7), ([12, 4, 3], 9), ([11, 7, 1], 13), ([11, 5, 3], 15),
    ([10, 8, 1], 24), ([10, 5, 4], 5), ([9, 7, 3], 25), ([9, 5, 5], 8)]
def eta_19_15 : List (List ℕ × ℕ) :=
  [([12, 3, 0], 3), ([12, 2, 1], 2), ([11, 4, 0], 4), ([11, 2, 2], 1), ([10, 5, 0], 4),
    ([9, 6, 0], 4), ([9, 4, 2], 2), ([8, 7, 0], 4), ([7, 6, 2], 1)]

-- (19,17): value 367/3564, corrected 13/126, printed 20/189
def xi_19_17 : List (List ℕ × ℕ) :=
  [([12, 6, 1], 63), ([12, 5, 2], 21), ([12, 4, 3], 27), ([11, 7, 1], 13), ([11, 5, 3], 75),
    ([10, 8, 1], 78), ([10, 5, 4], 15), ([9, 9, 1], 24), ([9, 7, 3], 55), ([7, 7, 5], 25)]
def eta_19_17 : List (List ℕ × ℕ) :=
  [([12, 5, 0], 61), ([12, 4, 1], 1), ([12, 3, 2], 31), ([11, 6, 0], 45), ([11, 4, 2], 46),
    ([10, 7, 0], 63), ([9, 8, 0], 35), ([9, 6, 2], 48), ([9, 4, 4], 38), ([8, 7, 2], 28)]


theorem value_7_5 : IsValue 7 5 3 (5 / 18) := by
  have := isValue_of_check (A := 7) (B := 5) (L := xi_7_5) (M := eta_7_5) (p := 5) (q := 18)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem value_13_9 : IsValue 13 9 3 (11 / 36) := by
  have := isValue_of_check (A := 13) (B := 9) (L := xi_13_9) (M := eta_13_9) (p := 11) (q := 36)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem value_13_11 : IsValue 13 11 3 (43 / 288) := by
  have := isValue_of_check (A := 13) (B := 11) (L := xi_13_11) (M := eta_13_11) (p := 43) (q := 288)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem value_19_13 : IsValue 19 13 3 (17 / 54) := by
  have := isValue_of_check (A := 19) (B := 13) (L := xi_19_13) (M := eta_19_13) (p := 17) (q := 54)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem value_19_15 : IsValue 19 15 3 (47 / 225) := by
  have := isValue_of_check (A := 19) (B := 15) (L := xi_19_15) (M := eta_19_15) (p := 47) (q := 225)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem value_19_17 : IsValue 19 17 3 (367 / 3564) := by
  have := isValue_of_check (A := 19) (B := 17) (L := xi_19_17) (M := eta_19_17)
    (p := 367) (q := 3564)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

/-- The six games excepted from Theorem 5 of Dziubiński (2025) are those with `K = 3`,
`A ∈ {7, 13, 19}`, `B` odd and `2m < B ≤ 3m`. -/
theorem six_cases (A B : ℕ) (hA : A = 7 ∨ A = 13 ∨ A = 19) :
    (B % 2 = 1 ∧ 2 * (A / 3) < B ∧ B ≤ 3 * (A / 3)) ↔
      (A, B) ∈ [(7, 5), (13, 9), (13, 11), (19, 13), (19, 15), (19, 17)] := by
  rcases hA with rfl | rfl | rfl <;>
  · constructor
    · rintro ⟨h1, h2, h3⟩
      have : B < 20 := by omega
      interval_cases B <;> simp_all
    · intro h; simp at h; omega

/-- Theorem 34: the values of the six excepted games.  For `(7,5)`, `(13,9)` and `(19,13)` the
value is `V*(A,B,3)`; for `(13,11)`, `(19,15)` and `(19,17)` it is `43/288`, `47/225` and
`367/3564`, each below `V*(A,B,3)`. -/
theorem theorem34 :
    IsValue 7 5 3 (Vstar 7 5 3) ∧ IsValue 13 9 3 (Vstar 13 9 3) ∧
      IsValue 19 13 3 (Vstar 19 13 3) ∧
      IsValue 13 11 3 (43 / 288) ∧ 43 / 288 < Vstar 13 11 3 ∧
      IsValue 19 15 3 (47 / 225) ∧ 47 / 225 < Vstar 19 15 3 ∧
      IsValue 19 17 3 (367 / 3564) ∧ 367 / 3564 < Vstar 19 17 3 := by
  have e1 : Vstar 7 5 3 = 5 / 18 := by norm_num [Vstar]
  have e2 : Vstar 13 9 3 = 11 / 36 := by norm_num [Vstar]
  have e3 : Vstar 19 13 3 = 17 / 54 := by norm_num [Vstar]
  rw [e1, e2, e3]
  refine ⟨value_7_5, value_13_9, value_19_13, value_13_11, by norm_num [Vstar], value_19_15,
    by norm_num [Vstar], value_19_17, by norm_num [Vstar]⟩

/-- Section 16: `v(12,4,3) = 7/9`, with A playing `(5,5,2)` and B playing `(4,0,0)`, each in a
uniformly random order. -/
theorem value_12_4 : IsValue 12 4 3 (7 / 9) := by
  have := isValue_of_check (A := 12) (B := 4) (L := [([5, 5, 2], 1)]) (M := [([4, 0, 0], 1)])
    (p := 7) (q := 9) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simpa using this

end Blotto
