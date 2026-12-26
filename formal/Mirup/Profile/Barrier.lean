import Mirup.Profile.Compress

/-!
# `Π(9, 3)` fails

The thirteen compressed profiles of the height-nine instance, with weights `y`.
-/

open Finset

namespace Mirup.Profile

def barrierTable : List (List ℕ) :=
  [[0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 9, 9, 9, 9, 9],
   [0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7],
   [0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9],
   [0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 9, 9, 9, 9, 9],
   [0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 9],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
   [0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 9, 9, 9, 9, 9],
   [0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]]

/-- Weights scaled by `17640`. -/
def barrierWeights : List ℕ :=
  [369, 7056, 2940, 3528, 5544, 1960, 2205, 5040, 8820, 2940, 2520, 5634, 4410]

def bv (j : Fin 13) (τ : Fin 17) : ℕ := (barrierTable.getD j []).getD τ 0
def bw (j : Fin 13) : ℕ := barrierWeights.getD j 0

lemma bv_mono : ∀ j : Fin 13, ∀ a b : Fin 17, a ≤ b → bv j a ≤ bv j b := by decide
lemma bv_le : ∀ j τ, bv j τ ≤ 9 := by decide
lemma bw_pos : ∀ j, 0 < bw j := by decide
lemma bw_le : ∀ j, bw j ≤ 17640 := by decide
lemma bw_mass : 3 * 17640 ≤ ∑ j, bw j := by decide
lemma bw_budget : ∀ τ : Fin 17, ∑ j, bw j * bv j τ ≤ ((τ : ℕ) + 1) * 17640 := by decide
lemma bv_pairs : ∀ j j' : Fin 13, j ≠ j' → ∃ τ : Fin 17, (τ : ℕ) + 1 < bv j τ + bv j' τ := by
  decide

/-- The barrier profiles: `Π(9,3)` fails on thirteen profiles. -/
theorem not_piN_nine_three : ¬ PiN 9 3 13 := by
  intro h
  obtain ⟨D, hD, hfit⟩ := h bv (fun j => (bw j : ℝ) / 17640)
    (fun j a b hab => bv_mono j a b hab) (fun j τ => bv_le j τ)
    (fun j => by have := bw_pos j; positivity)
    (fun j => by rw [div_le_one (by norm_num)]; exact_mod_cast bw_le j)
    (by
      rw [← Finset.sum_div, le_div_iff₀ (by norm_num)]
      have := bw_mass; push_cast; exact_mod_cast this)
    (fun τ => by
      have := bw_budget τ
      have e : ∑ j, (bw j : ℝ) / 17640 * (bv j τ : ℝ) = (∑ j, bw j * bv j τ : ℕ) / 17640 := by
        push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, div_le_iff₀ (by norm_num)]
      exact_mod_cast this)
  obtain ⟨j, j', hjj, rfl⟩ := Finset.card_eq_two.mp hD
  obtain ⟨τ, hτ⟩ := bv_pairs j j' hjj
  have := hfit τ
  rw [Finset.sum_pair hjj] at this
  omega

/-- **Two discards (negative half).** `Π(9, 3)` fails. -/
theorem not_pi_nine_three : ¬ Pi 9 3 := fun h => not_piN_nine_three (h.toN 13)

/-- `Π(L, 3)` fails for every `L ≥ 9`. -/
theorem not_pi_three_of_ge {L : ℕ} (hL : 9 ≤ L) (h : Pi L 3) : False :=
  not_pi_nine_three (pi_anti hL h)

end Mirup.Profile
