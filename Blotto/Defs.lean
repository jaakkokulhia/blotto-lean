import Mathlib

/-!
# The discrete Colonel Blotto game

The paper *The Non-Symmetric Discrete Colonel Blotto Game: the Value in the Unsolved Range and
Corrections to Published Formulas*, Section 4.  Player A places `A` units and player B places `B`
units on `K` battlefields: an allocation is a vector of `K` nonnegative integers with sum exactly
`A` (or `B`), zeros allowed.  A receives `(1/K) ∑ᵢ sgn(xᵢ - yᵢ)` from B, so a tie on a battlefield
counts 0.

A value claim is stated as a certificate (`IsValue A B K v`): finitely supported mixed strategies
`ξ` of A and `η` of B such that `ξ` obtains at least `v` against every allocation of B and `η`
concedes at most `v` against every allocation of A.  Such a `v` is the value of the game, and it
is unique (`IsValue.unique`); the minimax theorem is not needed.
-/

namespace Blotto

open Finset

/-- `∑ᵢ sgn(xᵢ - yᵢ)`: `K` times what A receives. -/
def S {K : ℕ} (x y : Fin K → ℕ) : ℤ := ∑ i, Int.sign ((x i : ℤ) - y i)

/-- What A receives from B when A plays `x` and B plays `y`. -/
def payoff {K : ℕ} (x y : Fin K → ℕ) : ℚ := (S x y : ℚ) / K

/-- `x` is an allocation of `A` units: its entries sum to `A`. -/
def IsAlloc {K : ℕ} (A : ℕ) (x : Fin K → ℕ) : Prop := ∑ i, x i = A

/-- A finitely supported mixed strategy over the allocations of `A` units to `K` battlefields: a
list of allocations with nonnegative weights summing to one (an allocation may be listed more than
once). -/
structure Mixed (K A : ℕ) where
  supp : List ((Fin K → ℕ) × ℚ)
  alloc : ∀ p ∈ supp, IsAlloc A p.1
  nonneg : ∀ p ∈ supp, 0 ≤ p.2
  total : (supp.map Prod.snd).sum = 1

/-- What the mixed strategy `ξ` of A obtains against the allocation `y` of B. -/
def Mixed.gain {K A : ℕ} (ξ : Mixed K A) (y : Fin K → ℕ) : ℚ :=
  (ξ.supp.map fun p => p.2 * payoff p.1 y).sum

/-- What the mixed strategy `η` of B concedes against the allocation `x` of A. -/
def Mixed.loss {K B : ℕ} (η : Mixed K B) (x : Fin K → ℕ) : ℚ :=
  (η.supp.map fun q => q.2 * payoff x q.1).sum

/-- `v` is the value of the game, with a certificate: a strategy of A that obtains at least `v`
against every allocation of B, and a strategy of B that concedes at most `v` against every
allocation of A. -/
def IsValue (A B K : ℕ) (v : ℚ) : Prop :=
  ∃ (ξ : Mixed K A) (η : Mixed K B),
    (∀ y : Fin K → ℕ, IsAlloc B y → v ≤ ξ.gain y) ∧
      (∀ x : Fin K → ℕ, IsAlloc A x → η.loss x ≤ v)

lemma le_wavg {α : Type*} (L : List (α × ℚ)) (hn : ∀ p ∈ L, 0 ≤ p.2)
    (h1 : (L.map Prod.snd).sum = 1) (c : ℚ) (f : α → ℚ) (h : ∀ p ∈ L, c ≤ f p.1) :
    c ≤ (L.map fun p => p.2 * f p.1).sum := by
  have e : c = (L.map fun p => p.2 * c).sum := by
    rw [List.sum_map_mul_right, h1, one_mul]
  rw [e]
  exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (hn p hp)

lemma wavg_le {α : Type*} (L : List (α × ℚ)) (hn : ∀ p ∈ L, 0 ≤ p.2)
    (h1 : (L.map Prod.snd).sum = 1) (c : ℚ) (f : α → ℚ) (h : ∀ p ∈ L, f p.1 ≤ c) :
    (L.map fun p => p.2 * f p.1).sum ≤ c := by
  have e : c = (L.map fun p => p.2 * c).sum := by
    rw [List.sum_map_mul_right, h1, one_mul]
  rw [e]
  exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (hn p hp)

lemma sum_swap {α β : Type*} (L : List (α × ℚ)) (M : List (β × ℚ)) (F : α → β → ℚ) :
    (L.map fun p => p.2 * (M.map fun q => q.2 * F p.1 q.1).sum).sum =
      (M.map fun q => q.2 * (L.map fun p => p.2 * F p.1 q.1).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add, ih]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    ext q
    ring_nf

/-- The value of a certificate is unique: it is the value of the game. -/
theorem IsValue.unique {A B K : ℕ} {v w : ℚ} (hv : IsValue A B K v) (hw : IsValue A B K w) :
    v = w := by
  have key : ∀ {v w : ℚ}, IsValue A B K v → IsValue A B K w → v ≤ w := by
    intro v w ⟨ξ, _, hξ, _⟩ ⟨_, η, _, hη⟩
    calc v ≤ (η.supp.map fun q => q.2 * ξ.gain q.1).sum :=
          le_wavg _ η.nonneg η.total _ _ fun q hq => hξ q.1 (η.alloc q hq)
      _ = (ξ.supp.map fun p => p.2 * η.loss p.1).sum := by
          unfold Mixed.gain Mixed.loss
          exact (sum_swap ξ.supp η.supp fun x y => payoff x y).symm
      _ ≤ w := wavg_le _ ξ.nonneg ξ.total _ _ fun p hp => hη p.1 (ξ.alloc p hp)
  exact le_antisymm (key hv hw) (key hw hv)

end Blotto
