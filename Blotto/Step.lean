import Mathlib

/-!
# Item B4, part 1: the step function of Section 6 (Lemma 10)

For `d ≥ 2` and integers `u`, `f(u) = 0` if `u < 0` and `f(u) = 2⌈u/d⌉ + [d ∣ u]` if `u ≥ 0`.
-/

namespace Blotto

/-- The step function `f`. -/
def fstep (d : ℕ) (u : ℤ) : ℤ :=
  if u < 0 then 0 else 2 * ⌈(u : ℚ) / d⌉ + if (d : ℤ) ∣ u then 1 else 0

/-- `f(αd + β) = 2α + 1 + [β > 0]` for `α ≥ 0` and `0 ≤ β ≤ d - 1`. -/
theorem fstep_coord {d : ℕ} (hd : 2 ≤ d) (α β : ℕ) (hβ : β < d) :
    fstep d ((α : ℤ) * d + β) = 2 * α + 1 + if 0 < β then 1 else 0 := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hceil : ⌈(((α : ℤ) * d + β : ℤ) : ℚ) / d⌉ = α + if 0 < β then 1 else 0 := by
    rw [Int.ceil_eq_iff]
    push_cast
    rw [add_div, mul_div_assoc, div_self hd0.ne', mul_one]
    have h1 : (β : ℚ) / d < 1 := by rw [div_lt_one hd0]; exact_mod_cast hβ
    have h2 : (0 : ℚ) ≤ β / d := by positivity
    split_ifs with h
    · have h3 : (0 : ℚ) < β / d := by
        have : (0 : ℚ) < β := by exact_mod_cast h
        positivity
      constructor <;> linarith
    · have : β = 0 := by omega
      subst this; simp
  have hdvd : ((d : ℤ) ∣ (α : ℤ) * d + β) ↔ β = 0 := by
    rw [Int.dvd_iff_emod_eq_zero, add_comm, Int.add_mul_emod_self_right]
    constructor
    · intro h
      have : ((β : ℤ) % d) = β := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hβ)
      omega
    · intro h; subst h; simp
  have hn : ¬ ((α : ℤ) * d + β < 0) := not_lt.2 (by positivity)
  unfold fstep
  simp only [hn, ↓reduceIte, hceil]
  by_cases h : β = 0
  · subst h; simp
  · simp only [show ¬ ((d : ℤ) ∣ (α : ℤ) * d + β) from fun h' => h (hdvd.1 h'),
      show 0 < β by omega, ↓reduceIte]
    ring

theorem fstep_neg {d : ℕ} {u : ℤ} (h : u < 0) : fstep d u = 0 := by simp [fstep, h]

/-- Every `u ≥ 0` is `αd + β` with `0 ≤ β ≤ d - 1`. -/
lemma coord_exists {d : ℕ} (hd : 2 ≤ d) {u : ℤ} (hu : 0 ≤ u) :
    ∃ α β : ℕ, β < d ∧ u = (α : ℤ) * d + β := by
  refine ⟨u.toNat / d, u.toNat % d, Nat.mod_lt _ (by omega), ?_⟩
  have := Nat.div_add_mod u.toNat d
  have e : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  rw [← e]; exact_mod_cast (by linarith : u.toNat = u.toNat / d * d + u.toNat % d)

/-- `f` is nondecreasing. -/
theorem fstep_mono {d : ℕ} (hd : 2 ≤ d) {u v : ℤ} (h : u ≤ v) : fstep d u ≤ fstep d v := by
  by_cases hu : u < 0
  · rw [fstep_neg hu]
    by_cases hv : v < 0
    · rw [fstep_neg hv]
    · obtain ⟨α, β, hβ, rfl⟩ := coord_exists hd (not_lt.1 hv)
      rw [fstep_coord hd α β hβ]; split_ifs <;> omega
  · obtain ⟨α, β, hβ, rfl⟩ := coord_exists hd (not_lt.1 hu)
    obtain ⟨α', β', hβ', rfl⟩ := coord_exists hd (by omega : 0 ≤ v)
    rw [fstep_coord hd α β hβ, fstep_coord hd α' β' hβ']
    -- `αd + β ≤ α'd + β'` forces `α ≤ α'`, and `β ≤ β'` if `α = α'`.
    have hα : α ≤ α' := by
      by_contra hc
      have : ((α' : ℤ) + 1) * d ≤ (α : ℤ) * d :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    rcases Nat.lt_or_eq_of_le hα with hα | hα
    · split_ifs <;> omega
    · subst hα
      split_ifs <;> omega

/-- Lemma 10(a): `f(u₁ + u₂ + 1) ≤ f(u₁) + f(u₂)` for `u₁, u₂ ≥ 0`, with equality exactly when
`β₁ = β₂ = 0`, or `{β₁, β₂} = {0, d-1}`, or `β₁, β₂ ≥ 1` and `β₁ + β₂ ≥ d`, where `βᵢ` is the
remainder of `uᵢ` modulo `d`. -/
theorem fstep_a {d : ℕ} (hd : 2 ≤ d) (α₁ β₁ α₂ β₂ : ℕ) (h₁ : β₁ < d) (h₂ : β₂ < d) :
    fstep d (((α₁ : ℤ) * d + β₁) + ((α₂ : ℤ) * d + β₂) + 1) ≤
        fstep d ((α₁ : ℤ) * d + β₁) + fstep d ((α₂ : ℤ) * d + β₂) ∧
      (fstep d (((α₁ : ℤ) * d + β₁) + ((α₂ : ℤ) * d + β₂) + 1) =
          fstep d ((α₁ : ℤ) * d + β₁) + fstep d ((α₂ : ℤ) * d + β₂) ↔
        (β₁ = 0 ∧ β₂ = 0) ∨ (β₁ = 0 ∧ β₂ = d - 1) ∨ (β₁ = d - 1 ∧ β₂ = 0) ∨
          (1 ≤ β₁ ∧ 1 ≤ β₂ ∧ d ≤ β₁ + β₂)) := by
  rw [fstep_coord hd α₁ β₁ h₁, fstep_coord hd α₂ β₂ h₂]
  by_cases hc : β₁ + β₂ + 1 < d
  · have e : ((α₁ : ℤ) * d + β₁) + ((α₂ : ℤ) * d + β₂) + 1 =
        ((α₁ + α₂ : ℕ) : ℤ) * d + ((β₁ + β₂ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, fstep_coord hd _ _ hc]
    push_cast
    constructor <;> [split_ifs <;> omega; (constructor <;> intro h <;> split_ifs at * <;> omega)]
  · have e : ((α₁ : ℤ) * d + β₁) + ((α₂ : ℤ) * d + β₂) + 1 =
        ((α₁ + α₂ + 1 : ℕ) : ℤ) * d + ((β₁ + β₂ + 1 - d : ℕ) : ℤ) := by
      push_cast [show d ≤ β₁ + β₂ + 1 by omega]; ring
    rw [e, fstep_coord hd _ _ (by omega)]
    push_cast
    constructor <;> [split_ifs <;> omega; (constructor <;> intro h <;> split_ifs at * <;> omega)]

/-- Lemma 10(a) for integers `u₁, u₂ ≥ 0`, with `βᵢ = uᵢ mod d`. -/
theorem fstep_a' {d : ℕ} (hd : 2 ≤ d) {u₁ u₂ : ℤ} (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    fstep d (u₁ + u₂ + 1) ≤ fstep d u₁ + fstep d u₂ ∧
      (fstep d (u₁ + u₂ + 1) = fstep d u₁ + fstep d u₂ ↔
        (u₁ % d = 0 ∧ u₂ % d = 0) ∨ (u₁ % d = 0 ∧ u₂ % d = d - 1) ∨
          (u₁ % d = d - 1 ∧ u₂ % d = 0) ∨ (1 ≤ u₁ % d ∧ 1 ≤ u₂ % d ∧ d ≤ u₁ % d + u₂ % d)) := by
  obtain ⟨α₁, β₁, hβ₁, rfl⟩ := coord_exists hd h₁
  obtain ⟨α₂, β₂, hβ₂, rfl⟩ := coord_exists hd h₂
  have e : ∀ α β : ℕ, β < d → ((α : ℤ) * d + β) % d = β := fun α β hβ => by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hβ)
  rw [e α₁ β₁ hβ₁, e α₂ β₂ hβ₂]
  obtain ⟨h1, h2⟩ := fstep_a hd α₁ β₁ α₂ β₂ hβ₁ hβ₂
  refine ⟨h1, h2.trans ?_⟩
  omega

/-- Lemma 10(b): `f(u₁) + f(u₂) ≤ f(u₁ + u₂ + d - 1)` for `u₁ ≥ 0` and `u₂ ≥ 1 - d`. -/
theorem fstep_b {d : ℕ} (hd : 2 ≤ d) {u₁ u₂ : ℤ} (h₁ : 0 ≤ u₁) (h₂ : 1 - d ≤ u₂) :
    fstep d u₁ + fstep d u₂ ≤ fstep d (u₁ + u₂ + d - 1) := by
  by_cases hu : u₂ < 0
  · rw [fstep_neg hu, add_zero]; exact fstep_mono hd (by omega)
  obtain ⟨α₁, β₁, hβ₁, rfl⟩ := coord_exists hd h₁
  obtain ⟨α₂, β₂, hβ₂, rfl⟩ := coord_exists hd (not_lt.1 hu)
  rw [fstep_coord hd α₁ β₁ hβ₁, fstep_coord hd α₂ β₂ hβ₂]
  by_cases h0 : β₁ = 0 ∧ β₂ = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have e : (α₁ : ℤ) * d + ((0 : ℕ) : ℤ) + ((α₂ : ℤ) * d + ((0 : ℕ) : ℤ)) + d - 1 =
        ((α₁ + α₂ : ℕ) : ℤ) * d + ((d - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ d by omega]; ring
    rw [e, fstep_coord hd _ _ (by omega)]
    push_cast; split_ifs <;> omega
  · by_cases hc : β₁ + β₂ - 1 < d
    · have e : (α₁ : ℤ) * d + β₁ + ((α₂ : ℤ) * d + β₂) + d - 1 =
          ((α₁ + α₂ + 1 : ℕ) : ℤ) * d + ((β₁ + β₂ - 1 : ℕ) : ℤ) := by
        push_cast [show 1 ≤ β₁ + β₂ by omega]; ring
      rw [e, fstep_coord hd _ _ hc]
      push_cast; split_ifs <;> omega
    · have e : (α₁ : ℤ) * d + β₁ + ((α₂ : ℤ) * d + β₂) + d - 1 =
          ((α₁ + α₂ + 2 : ℕ) : ℤ) * d + ((β₁ + β₂ - 1 - d : ℕ) : ℤ) := by
        push_cast [show d ≤ β₁ + β₂ - 1 by omega, show 1 ≤ β₁ + β₂ by omega]; ring
      rw [e, fstep_coord hd _ _ (by omega)]
      push_cast; split_ifs <;> omega

end Blotto
