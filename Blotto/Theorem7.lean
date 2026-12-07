import Blotto.LowerPlateau
import Blotto.LowerPrime

/-!
# Item B4: Theorem 7

For `K ≥ 2`, `ℓ = A - (K-1)(B+1) ≥ 1` and `B ≥ ℓ + 1`, write `B = j(ℓ+1) + s` with `0 ≤ s ≤ ℓ`.
Except for `K ≥ 3`, `ℓ = 1`, `B = 3`, the value is `1 - D/K²` with `D = 4j/(j+1)` if `s < ℓ` and
`D = 2j/(j+1) + 2(j+1)/(j+2)` if `s = ℓ`.
-/

namespace Blotto

/-- The number `D` of Theorem 7, with `j = ⌊B/(ℓ+1)⌋` and `s = B mod (ℓ+1)`. -/
def D7 (ℓ B : ℕ) : ℚ :=
  if B % (ℓ + 1) < ℓ then 4 * ((B / (ℓ + 1) : ℕ) : ℚ) / ((B / (ℓ + 1) : ℕ) + 1)
  else DT (B / (ℓ + 1))

/-- Theorem 7: `v(A, B, K) = 1 - D/K²`. -/
theorem theorem7 {A B K ℓ : ℕ} (hK : 2 ≤ K) (hℓ : (ℓ : ℤ) = ell A B K) (h1 : 1 ≤ ℓ)
    (hB : ℓ + 1 ≤ B) (hex : ¬ (3 ≤ K ∧ ℓ = 1 ∧ B = 3)) :
    IsValue A B K (1 - D7 ℓ B / (K : ℚ) ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s ≤ ℓ ∧ B = Bv ℓ j s :=
    ⟨B / (ℓ + 1), B % (ℓ + 1), Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), by
      unfold Bv; exact coord_eq B⟩
  have hA : A = Av n ℓ j s := by
    have := ell_Av n ℓ j s
    unfold ell at hℓ this
    exact_mod_cast (by linarith : (A : ℤ) = Av n ℓ j s)
  subst hA
  have hj : 1 ≤ j := by
    unfold Bv at hB; rcases Nat.eq_zero_or_pos j with rfl | h <;> simp_all <;> omega
  have hq := coord_div (j := j) (show s < ℓ + 1 by omega)
  have hBv : Bv ℓ j s = j * (ℓ + 1) + s := rfl
  unfold D7
  rw [hBv, hq.1, hq.2, ← hBv]
  rcases Nat.lt_or_ge s ℓ with hsl | hsl
  · rw [ite_T hsl]; exact_mod_cast plateau h1 hj hsl
  obtain rfl : s = ℓ := by omega
  rw [ite_F (lt_irrefl _)]
  rcases Nat.lt_or_ge 1 s with h2 | h2
  · exact_mod_cast triangle h2 hj
  obtain rfl : s = 1 := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact_mod_cast triangle_K2 hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by
    have : j ≠ 1 := fun h => hex ⟨by omega, rfl, by rw [hBv, h]⟩
    omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact_mod_cast triangle_prime m k

end Blotto
