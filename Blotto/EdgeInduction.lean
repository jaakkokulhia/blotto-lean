import Blotto.EdgeSeed
import Blotto.Assembly

/-!
# Item B5c, part 5: Theorem 30 and the full Theorem 11

Starting from the core (`N = 2w + 1`) and the configurations of Proposition 29(b)
(`2w + 2 ≤ N ≤ 5w`), the step `N ↦ N + 3w` reaches every `N ≥ 2w + 1`.  Along the way the pair
weights stay a nonnegative combination of indicators of good intervals (Lemma 25), so `Γ` is
superadditive.  With Proposition 22(b) this gives the lower bound of Theorem 11 in case (III)
with `C ≥ B + 6`, and with Propositions 12 and 21 the full Theorem 11.
-/

namespace Blotto

open Finset

lemma GoodList.append {N : ℕ} {L L' : List (ℚ × ℕ × ℕ)} (hL : GoodList N L) (hL' : GoodList N L') :
    GoodList N (L ++ L') := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact hL e h
  · exact hL' e h

/-- The invariant of the induction: a configuration for `N`, superadditive `Γ` once
`N ≥ 2w + 2`, and the shifted pair weights written with good intervals for `N + 3w`. -/
def EdgeInv (w N : ℕ) : Prop :=
  ∃ c : Config w N, (2 * w + 2 ≤ N → SupA (2 * N - 1) (Gam N c.β)) ∧
    ∃ L, GoodList (N + 3 * w) L ∧ ∀ j, shiftB w c.β j = combL L j

lemma edgeInv_core (w : ℕ) : EdgeInv w (2 * w + 1) := by
  refine ⟨coreConfig w, fun h => absurd h (by omega), [], fun _ h => by simp at h, fun j => ?_⟩
  show shiftB w (fun _ => 0) j = combL [] j
  unfold shiftB; split_ifs <;> simp [combL]

lemma edgeInv_seed {w N : ℕ} (hw : 2 ≤ w) (hN1 : 2 * w + 2 ≤ N) (hN2 : N ≤ 5 * w) :
    EdgeInv w N :=
  ⟨Seed.seedConfig w N hw hN1 hN2, fun _ => Seed.seed_sup hw hN1 hN2, Seed.seedL w N,
    Seed.seedL_good hw hN1 hN2, Seed.seed_shift hw hN1 hN2⟩

lemma edgeInv_step {w N : ℕ} (hw : 2 ≤ w) (hN : 2 * w + 1 ≤ N) (h : EdgeInv w N) :
    EdgeInv w (N + 3 * w) := by
  obtain ⟨c, _, L, hL, hs⟩ := h
  have hL2 : GoodList (N + 3 * w) (L ++ newL w N) := hL.append (newL_good hw hN)
  have hβ : (c.step (by omega) hN).β = combL (L ++ newL w N) := by
    rw [Config.step_β]; exact funext (stepBeta_combL hs)
  refine ⟨c.step (by omega) hN, fun _ => ?_, shL w (L ++ newL w N), hL2.shL, fun j => ?_⟩
  · rw [hβ]; exact sup_combL hL2
  · rw [hβ]; exact shiftB_combL (fun e he => (hL2 e he).2.1) j

lemma edgeInv_all {w : ℕ} (hw : 2 ≤ w) (r : ℕ) (hr : r < 3 * w) (t : ℕ) :
    EdgeInv w (2 * w + 1 + r + 3 * w * t) := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simpa using edgeInv_core w
    · simpa using edgeInv_seed hw (N := 2 * w + 1 + r) (by omega) (by omega)
  | succ t ih =>
    have := edgeInv_step hw (by nlinarith) ih
    rwa [show 2 * w + 1 + r + 3 * w * t + 3 * w = 2 * w + 1 + r + 3 * w * (t + 1) by ring]
      at this

/-- Theorem 30: for `w ≥ 2` and `N ≥ 2w + 2` there is a configuration whose `Γ` is
superadditive on `[1, 2N - 1]`. -/
theorem theorem30 {w N : ℕ} (hw : 2 ≤ w) (hN : 2 * w + 2 ≤ N) :
    ∃ c : Config w N, SupA (2 * N - 1) (Gam N c.β) := by
  have h := Nat.div_add_mod (N - 2 * w - 1) (3 * w)
  have hr := Nat.mod_lt (N - 2 * w - 1) (show 0 < 3 * w by omega)
  have hI := edgeInv_all hw _ hr ((N - 2 * w - 1) / (3 * w))
  rw [show 2 * w + 1 + (N - 2 * w - 1) % (3 * w) + 3 * w * ((N - 2 * w - 1) / (3 * w)) = N by
    omega] at hI
  obtain ⟨c, hc, _⟩ := hI
  exact ⟨c, hc hN⟩

/-- The lower bound of Theorem 11 in case (III) with `C ≥ B + 6`. -/
theorem lowerIII_big {A B K : ℕ} (h : InR A B K)
    (hex : B % 2 = 1 ∧ CC A B K % 2 = 1 ∧ 2 * CC A B K < 3 * ((B : ℤ) + 1) ∧
      (B : ℤ) + 6 ≤ CC A B K) :
    IsLower A B K (1 - D11 A B K / K ^ 2) := by
  obtain ⟨hK, _, _⟩ := h
  obtain ⟨hBo, hCo, hC3, hC6⟩ := hex
  obtain ⟨C, hCe⟩ : ∃ C : ℕ, CC A B K = C := ⟨(CC A B K).toNat, by omega⟩
  have hA : A = K * (B + 1) - C := by
    have h1 := hCe; unfold CC at h1
    have e : ((K * (B + 1) : ℕ) : ℤ) = K * ((B : ℤ) + 1) := by push_cast; ring
    omega
  unfold D11
  rw [hCe] at hCo hC3 hC6 ⊢
  rw [ite_F (by omega), ite_T ⟨hCo, hC3⟩, hA]
  push_cast
  obtain ⟨N, hB⟩ : ∃ N, B + 1 = 2 * N := ⟨(B + 1) / 2, by omega⟩
  obtain ⟨w, hC⟩ : ∃ w, C = B + 2 * w + 2 := ⟨(C - B - 2) / 2, by omega⟩
  have hw : 2 ≤ w := by omega
  have hN : 2 * w + 2 ≤ N := by omega
  obtain ⟨c, hc⟩ := theorem30 hw hN
  exact c.lower (by omega) hN hB hC hK hc

/-- Theorem 11: for `(A, B, K) ∈ 𝓡`, `v(A, B, K) = 1 - D/K²`. -/
theorem theorem11 {A B K : ℕ} (h : InR A B K) : IsValue A B K (1 - D11 A B K / K ^ 2) := by
  by_cases hex : B % 2 = 1 ∧ CC A B K % 2 = 1 ∧ 2 * CC A B K < 3 * ((B : ℤ) + 1) ∧
      (B : ℤ) + 6 ≤ CC A B K
  · exact isValue_of (lowerIII_big h hex) (prop12 h)
  · exact theorem11_partial h hex

end Blotto
