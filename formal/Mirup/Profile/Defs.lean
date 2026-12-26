import Mathlib

/-!
# The profile problem

Coordinates `τ : Fin Q` stand for the budgets `τ + 1`, where `Q = (r - 1) L - 1`.
`Pi L r` is the profile implication `Π(L, r)`.
-/

open Finset

namespace Mirup.Profile

/-- **Profile implication.** The profile implication `Π(L, r)`. -/
def Pi (L r : ℕ) : Prop :=
  ∀ (N : ℕ) (v : Fin N → Fin ((r - 1) * L - 1) → ℕ) (y : Fin N → ℝ),
    (∀ j, Monotone (v j)) → (∀ j τ, v j τ ≤ L) → (∀ j, 0 < y j) → (∀ j, y j ≤ 1) →
    (r : ℝ) ≤ ∑ j, y j → (∀ τ, ∑ j, y j * (v j τ : ℝ) ≤ (τ : ℝ) + 1) →
    ∃ D : Finset (Fin N), D.card = r - 1 ∧ ∀ τ, ∑ j ∈ D, v j τ ≤ (τ : ℕ) + 1

/-- `Π(L, r)` on exactly `N` profiles. -/
def PiN (L r N : ℕ) : Prop :=
  ∀ (v : Fin N → Fin ((r - 1) * L - 1) → ℕ) (y : Fin N → ℝ),
    (∀ j, Monotone (v j)) → (∀ j τ, v j τ ≤ L) → (∀ j, 0 < y j) → (∀ j, y j ≤ 1) →
    (r : ℝ) ≤ ∑ j, y j → (∀ τ, ∑ j, y j * (v j τ : ℝ) ≤ (τ : ℝ) + 1) →
    ∃ D : Finset (Fin N), D.card = r - 1 ∧ ∀ τ, ∑ j ∈ D, v j τ ≤ (τ : ℕ) + 1

lemma Pi.toN {L r : ℕ} (h : Pi L r) (N : ℕ) : PiN L r N := h N

lemma pi_iff_forall_piN {L r : ℕ} : Pi L r ↔ ∀ N, PiN L r N := Iff.rfl

end Mirup.Profile
