import Mathlib

/-!
# Ordered charging

If the partial sums `∑_{j ≤ p} a j * μ j` stay below budgets `β`, where the costs `a` are positive
and nondecreasing, the total `∑ μ j` is at most `∑ (β (p + 1) - β p) / a p`. The proof is summation
by parts. The budgets need not be monotone, and the `μ j` need not be nonnegative.
-/

open Finset

namespace Mirup.Profile

/-- **Ordered charging.** Indices run from `0` to `s - 1`; `β 0 = 0` and `β (p + 1)` is the budget
of the first `p + 1` terms. -/
theorem ordered_charging {s : ℕ} (μ a β : ℕ → ℝ) (ha0 : ∀ p < s, 0 < a p)
    (ha : ∀ p, p + 1 < s → a p ≤ a (p + 1)) (hβ : β 0 = 0)
    (h : ∀ p < s, ∑ j ∈ range (p + 1), a j * μ j ≤ β (p + 1)) :
    ∑ j ∈ range s, μ j ≤ ∑ p ∈ range s, (β (p + 1) - β p) / a p := by
  -- `D p` is the unused budget after `p` terms
  set D : ℕ → ℝ := fun p => β p - ∑ j ∈ range p, a j * μ j with hD
  have hD0 : D 0 = 0 := by simp [hD, hβ]
  have key : ∀ n, n + 1 ≤ s →
      ∑ j ∈ range (n + 1), μ j + D (n + 1) / a n
        ≤ ∑ p ∈ range (n + 1), (β (p + 1) - β p) / a p := by
    intro n
    have step : ∀ p < s, μ p + D (p + 1) / a p = (β (p + 1) - β p) / a p + D p / a p := by
      intro p hp
      have := (ha0 p hp).ne'
      simp only [hD, Finset.sum_range_succ]
      field_simp
      ring
    induction n with
    | zero =>
      intro hs
      have := step 0 (by omega)
      rw [hD0, zero_div, add_zero] at this
      simpa using this.le
    | succ n ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := step (n + 1) (by omega)
      have h3 : 0 ≤ D (n + 1) := sub_nonneg.2 (h n (by omega))
      have h4 : D (n + 1) / a (n + 1) ≤ D (n + 1) / a n :=
        div_le_div_of_nonneg_left h3 (ha0 n (by omega)) (ha n (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1)]
      linarith
  rcases s with _ | s
  · simp
  · have h1 := key s le_rfl
    have h2 : 0 ≤ D (s + 1) / a s :=
      div_nonneg (sub_nonneg.2 (h s (by omega))) (ha0 s (by omega)).le
    linarith

end Mirup.Profile
