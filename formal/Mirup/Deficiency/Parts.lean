import Mirup.Deficiency.Cases

/-!
# Sequential light parts

From a set `R` of labels of total weight at most `B`, with `#R ≥ (r - 1) ℓ + N` and
`ℓ B ≤ N`, one can take `r` disjoint parts of `ℓ` labels, each of weight at most `1`,
by repeatedly taking the `ℓ` lightest remaining labels.
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

theorem parts (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) {ℓ N : ℕ} {B : ℝ} (hℓN : ℓ ≤ N) (hN : 0 < N)
    (hB : (ℓ : ℝ) * B ≤ N) :
    ∀ (r : ℕ) (R : Finset (Fin n)), ∑ x ∈ R, w x ≤ B → r * ℓ + N ≤ #R + ℓ →
      ∃ g : Fin n → ℕ, (∀ x ∈ R, g x ≤ r) ∧
        ∀ i < r, #(R.filter fun x => g x = i) = ℓ ∧ ∑ x ∈ R.filter (fun x => g x = i), w x ≤ 1 := by
  classical
  intro r
  induction r with
  | zero =>
    intro R _ _
    exact ⟨fun _ => 0, fun _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro R hRB hRc
    have hℓR : ℓ ≤ #R := by nlinarith
    obtain ⟨S, hSR, hSc, hSl⟩ := exists_lightest w R hℓR
    have hRpos : 0 < #R := by omega
    have havg := avg_lightest w R S hSR hSl
    rw [hSc] at havg
    have hSw : ∑ x ∈ S, w x ≤ 1 := by
      have h1 : (ℓ : ℝ) * ∑ x ∈ R, w x ≤ ℓ * B :=
        mul_le_mul_of_nonneg_left hRB (Nat.cast_nonneg _)
      have h2 : (N : ℝ) ≤ #R := by
        exact_mod_cast (show N ≤ #R by nlinarith)
      have hR' : (0 : ℝ) < #R := by exact_mod_cast hRpos
      have : (#R : ℝ) * ∑ x ∈ S, w x ≤ #R * 1 := by nlinarith
      exact le_of_mul_le_mul_left this hR'
    have hRS : #(R \ S) + ℓ = #R := by
      rw [Finset.card_sdiff_of_subset hSR, hSc]; omega
    obtain ⟨g', hg'r, hg'⟩ := ih (R \ S)
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hw0 x).trans hRB)
      (by nlinarith)
    refine ⟨fun x => if x ∈ S then r else if g' x = r then r + 1 else g' x, fun x hx => ?_,
      fun i hi => ?_⟩
    · show (if x ∈ S then r else if g' x = r then r + 1 else g' x) ≤ r + 1
      split_ifs with h1 h2
      · omega
      · omega
      · have := hg'r x (Finset.mem_sdiff.mpr ⟨hx, h1⟩); omega
    · by_cases hir : i = r
      · subst hir
        have : R.filter (fun x => (if x ∈ S then i else if g' x = i then i + 1 else g' x) = i) =
            S := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hgx⟩
            by_contra hxS
            simp only [if_neg hxS] at hgx
            split_ifs at hgx with h2 <;> omega
          · intro hxS; exact ⟨hSR hxS, by simp [hxS]⟩
        rw [this]; exact ⟨hSc, hSw⟩
      · have hir' : i < r := by omega
        have : R.filter (fun x => (if x ∈ S then r else if g' x = r then r + 1 else g' x) = i) =
            (R \ S).filter fun x => g' x = i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hx, hgx⟩
            by_cases hxS : x ∈ S
            · simp only [if_pos hxS] at hgx; omega
            · simp only [if_neg hxS] at hgx
              split_ifs at hgx with h2
              · omega
              · exact ⟨⟨hx, hxS⟩, hgx⟩
          · rintro ⟨⟨hx, hxS⟩, hgx⟩
            refine ⟨hx, ?_⟩
            simp only [if_neg hxS]
            rw [if_neg (by omega)]; exact hgx
        rw [this]; exact hg' i hir'

end Mirup.Deficiency
