import Mirup.Profile.Compress

/-!
# Light vectors in `Π(L, 4)` 

Assume `Π(L, 3)`. In an instance of `Π(L, 4)`, a vector `v` of weight `1`, or with
`4 v ≤ e` in every coordinate (`e τ = τ + 1`), can be discarded together with two others.
Reweight the rest by `3/(4 - y_v)`, compress to budgets `e - v`, and apply `Π(L, 3)`.
-/

open Finset

namespace Mirup.Profile

theorem pi_four_of_light {L M : ℕ} (h3 : Pi L 3) (v : Fin (M + 1) → Fin ((4 - 1) * L - 1) → ℕ)
    (y : Fin (M + 1) → ℝ) (hmono : ∀ j, Monotone (v j)) (hL : ∀ j τ, v j τ ≤ L)
    (hy0 : ∀ j, 0 < y j) (hy1 : ∀ j, y j ≤ 1) (hmass : (4 : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ, ∑ j, y j * (v j τ : ℝ) ≤ (τ : ℝ) + 1) (j0 : Fin (M + 1))
    (hj0 : y j0 = 1 ∨ ∀ τ, 4 * v j0 τ ≤ (τ : ℕ) + 1) :
    ∃ D : Finset (Fin (M + 1)), D.card = 4 - 1 ∧ ∀ τ, ∑ j ∈ D, v j τ ≤ (τ : ℕ) + 1 := by
  classical
  set lam := 3 / (4 - y j0) with hlam
  have hden : 0 < 4 - y j0 := by linarith [hy1 j0]
  have hlam0 : 0 < lam := div_pos (by norm_num) hden
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hden]; linarith [hy1 j0]
  -- the vector is at most the budget in every coordinate
  have hvle : ∀ τ, v j0 τ ≤ (τ : ℕ) + 1 := by
    rcases hj0 with h1 | h4
    · intro τ
      have hb := hbud τ
      rw [Fin.sum_univ_succAbove _ j0, h1, one_mul] at hb
      have : 0 ≤ ∑ i : Fin M, y (j0.succAbove i) * (v (j0.succAbove i) τ : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hy0 _).le (Nat.cast_nonneg _)
      exact_mod_cast (show (v j0 τ : ℝ) ≤ (τ : ℝ) + 1 by linarith)
    · intro τ; have := h4 τ; omega
  -- the other vectors, reweighted
  let B : Fin ((4 - 1) * L - 1) → Fin M → ℕ := fun τ i => v (j0.succAbove i) τ
  let y' : Fin M → ℝ := fun i => lam * y (j0.succAbove i)
  let E : Fin ((4 - 1) * L - 1) → ℕ := fun τ => (τ : ℕ) + 1 - v j0 τ
  have hmass' : (3 : ℝ) ≤ ∑ i, y' i := by
    have hm := hmass
    rw [Fin.sum_univ_succAbove _ j0] at hm
    have : ∑ i, y' i = lam * ∑ i : Fin M, y (j0.succAbove i) := by rw [Finset.mul_sum]
    rw [this, hlam, div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  have hE : ∀ τ, ∑ i, y' i * (B τ i : ℝ) ≤ E τ := by
    intro τ
    have hb := hbud τ
    rw [Fin.sum_univ_succAbove _ j0] at hb
    set S := ∑ i : Fin M, y (j0.succAbove i) * (v (j0.succAbove i) τ : ℝ) with hS
    have hsum : ∑ i, y' i * (B τ i : ℝ) = lam * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hEτ : (E τ : ℝ) = (τ : ℝ) + 1 - v j0 τ := by
      simp only [E]; rw [Nat.cast_sub (hvle τ)]; push_cast; ring
    rw [hsum, hEτ]
    have hS' : S ≤ (τ : ℝ) + 1 - y j0 * v j0 τ := by linarith
    have hvτ : (0 : ℝ) ≤ v j0 τ := Nat.cast_nonneg _
    -- `(1 - y)(e - 4v) ≥ 0`
    have key : 0 ≤ (1 - y j0) * (((τ : ℝ) + 1) - 4 * v j0 τ) := by
      rcases hj0 with h1 | h4
      · rw [h1]; simp
      · have : (4 * v j0 τ : ℝ) ≤ (τ : ℝ) + 1 := by exact_mod_cast h4 τ
        exact mul_nonneg (by linarith [hy1 j0]) (by linarith)
    calc lam * S ≤ lam * ((τ : ℝ) + 1 - y j0 * v j0 τ) := mul_le_mul_of_nonneg_left hS' hlam0.le
      _ = 3 * ((τ : ℝ) + 1 - y j0 * v j0 τ) / (4 - y j0) := by rw [hlam]; ring
      _ ≤ (τ : ℝ) + 1 - v j0 τ := by
          rw [div_le_iff₀ hden]; nlinarith
  obtain ⟨D, hDc, hD⟩ := compress h3 B (fun i a b hab => hmono _ hab) (fun τ i => hL _ _) y'
    (fun i => mul_pos hlam0 (hy0 _)) (fun i => (mul_le_of_le_one_left (hy0 _).le hlam1).trans (hy1 _))
    (by exact_mod_cast hmass') E hE
  refine ⟨insert j0 (D.map ⟨j0.succAbove, Fin.succAbove_right_injective⟩), ?_, fun τ => ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_map, hDc]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    exact fun i _ => Fin.succAbove_ne j0 i
  · rw [Finset.sum_insert, Finset.sum_map]
    · have := hD τ
      simp only [Function.Embedding.coeFn_mk]
      have hle := hvle τ
      simp only [E, B] at this
      omega
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun i _ => Fin.succAbove_ne j0 i

end Mirup.Profile
