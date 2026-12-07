import Blotto.Certificates

/-!
# Theorem 32: shared definitions

The hypotheses of Theorem 2 of Dziubiński (2025) and its value formula, the first two terms of
the printed formula (15).  The hypotheses of Theorem 5 (`Thm5Hyp`) and `V*` (`Vstar`) are in
`Certificates.lean`.
-/

namespace Blotto

/-- The hypotheses of Theorem 2 of Dziubiński (2025) as used in Theorem 32: `K ≥ 2`, `A > K`,
`K ∤ A`, `B` even with `2m ≤ B ≤ Km` where `m = ⌊A/K⌋`. -/
def Thm2Hyp (A B K : ℕ) : Prop :=
  2 ≤ K ∧ K < A ∧ ¬ K ∣ A ∧ B % 2 = 0 ∧ 2 * (A / K) ≤ B ∧ B ≤ K * (A / K)

instance (A B K : ℕ) : Decidable (Thm2Hyp A B K) := by unfold Thm2Hyp; infer_instance

/-- The value formula of Theorem 2 of Dziubiński (2025): with `m = ⌊A/K⌋` and `R = A - Km`,
`(A-B)/A - (B/A)·R(K-R)/((A-R)(A+K-R))`. -/
def thm2Formula (A B K : ℕ) : ℚ :=
  let R : ℚ := (A % K : ℕ)
  ((A : ℚ) - B) / A - (B / A) * (R * (K - R)) / ((A - R) * (A + K - R))

end Blotto
