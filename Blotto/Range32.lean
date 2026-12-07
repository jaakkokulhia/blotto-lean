import Blotto.Range32K3
import Blotto.Range32K4
import Blotto.Range32K5
import Blotto.Range32K6
import Blotto.Range32K7
import Blotto.Range32K8

/-!
# Theorem 32

The ranges of Theorem 32 are `K = 3, A ≤ 49`; `K = 4, A ≤ 37`; `K = 5, A ≤ 31`; `K = 6, A ≤ 27`;
`K = 7, A ≤ 24`; `K = 8, A ≤ 22` (`InRange32`). In every case of Theorem 5 of Dziubiński (2025)
in these ranges the value is `V*`, and in every case of his Theorem 2 his value formula holds.
The six pieces `thm32_K3`, …, `thm32_K8` are certified case by case by kernel evaluation.
There are 565 cases of Theorem 5 and 657 of Theorem 2 in these ranges, and the printed
formula (15) fails in the 500 cases of Theorem 5 with `2R ≠ K`.
-/

namespace Blotto

/-- The bound on `A` for `K` in Theorem 32. -/
def bound32 (K : ℕ) : ℕ :=
  if K = 3 then 49 else if K = 4 then 37 else if K = 5 then 31 else if K = 6 then 27
  else if K = 7 then 24 else if K = 8 then 22 else 0

/-- The ranges of Theorem 32. -/
def InRange32 (A K : ℕ) : Prop := 3 ≤ K ∧ K ≤ 8 ∧ A ≤ bound32 K

instance (A K : ℕ) : Decidable (InRange32 A K) := by unfold InRange32; infer_instance

/-- **Theorem 32**, values: in the ranges of Theorem 32 the value is `V*` in every case of
Dziubiński's Theorem 5 and is given by his Theorem 2 in every case of that theorem. -/
theorem theorem32 {A B K : ℕ} (h : InRange32 A K) :
    (Thm5Hyp A B K → IsValue A B K (Vstar A B K)) ∧
      (Thm2Hyp A B K → IsValue A B K (thm2Formula A B K)) := by
  obtain ⟨h3, h8, hA⟩ := h
  interval_cases K
  · exact thm32_K3 A B hA
  · exact thm32_K4 A B hA
  · exact thm32_K5 A B hA
  · exact thm32_K6 A B hA
  · exact thm32_K7 A B hA
  · exact thm32_K8 A B hA

/-- The cases of Theorem 5 in the ranges (`B < A` for every such case). -/
def cases32_5 : List (ℕ × ℕ × ℕ) :=
  ((List.range 9).flatMap fun K => (List.range 50).flatMap fun A => (List.range 50).map
    fun B => (A, B, K)).filter fun x => decide (InRange32 x.1 x.2.2 ∧ Thm5Hyp x.1 x.2.1 x.2.2)

/-- The cases of Theorem 2 in the ranges. -/
def cases32_2 : List (ℕ × ℕ × ℕ) :=
  ((List.range 9).flatMap fun K => (List.range 50).flatMap fun A => (List.range 50).map
    fun B => (A, B, K)).filter fun x => decide (InRange32 x.1 x.2.2 ∧ Thm2Hyp x.1 x.2.1 x.2.2)

/-- The numbers of cases: 565 of Theorem 5, of which 500 have `2R ≠ K`, and 657 of Theorem 2. -/
theorem theorem32_counts :
    cases32_5.length = 565 ∧ cases32_2.length = 657 ∧
      (cases32_5.filter fun x => 2 * (x.1 % x.2.2) ≠ x.2.2).length = 500 := by
  decide +kernel

/-- The lists contain every case of the ranges. -/
theorem mem_cases32 {A B K : ℕ} (h : InRange32 A K) :
    (Thm5Hyp A B K → (A, B, K) ∈ cases32_5) ∧ (Thm2Hyp A B K → (A, B, K) ∈ cases32_2) := by
  obtain ⟨h3, h8, hA⟩ := h
  have hK : K < 9 := by omega
  have hA' : A < 50 := by
    unfold bound32 at hA; split_ifs at hA <;> omega
  refine ⟨fun h5 => ?_, fun h2 => ?_⟩ <;>
  · have hB : B < 50 := by
      first
        | (obtain ⟨-, -, -, -, -, h6, -⟩ := h5
           have := Nat.mul_div_le A K; omega)
        | (obtain ⟨-, -, -, -, -, h6⟩ := h2
           have := Nat.mul_div_le A K; omega)
    simp only [cases32_5, cases32_2, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range, decide_eq_true_eq]
    exact ⟨⟨K, hK, A, hA', B, hB, rfl⟩, ⟨h3, h8, hA⟩, by assumption⟩

end Blotto
