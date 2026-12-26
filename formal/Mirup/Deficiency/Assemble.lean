import Mirup.Deficiency.Context

/-!
# Assembling bins for the deficiency theorem

Ordinary bins by cyclic balancing, full bins by clipped savings, and the final gluing.
-/

open Finset

namespace Mirup.Deficiency

variable {n k : ℕ} {s : Sizes n}

/-- Ordinary bins: `m (k-2)` items of weight in `[0, c]` with `W + (m-1) c ≤ 2m` fill `m` bins. -/
lemma ordinary (hk : 2 ≤ k) (O : Finset (Fin n)) {m : ℕ} (hm : 0 < m) (hO : #O = m * (k - 2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i ∈ O, wt k s i ≤ c) (h0 : ∀ i ∈ O, 0 ≤ wt k s i)
    (hW : ∑ i ∈ O, wt k s i + (m - 1) * c ≤ 2 * m) : ∃ g, Groups s O m g := by
  classical
  obtain ⟨g, hg, hgb⟩ := deal (m := m) (ℓ := k - 2) (c := c) O (wt k s) hm hO hc0 hc h0
  refine ⟨g, hg, fun b hb => ?_⟩
  obtain ⟨hcard, hup, -⟩ := hgb b hb
  rw [fits_iff k (by omega), hcard]
  push_cast [hk]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * ∑ i ∈ O.filter (fun a => g a = b), wt k s i ≤ m * 2 := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
    linarith
  have := le_of_mul_le_mul_left this hm'
  linarith

/-- Full bins: `t` groups of `k - 1` labels, each of weight at most `1`. -/
lemma full_groups (hk : 2 ≤ k) (S : Finset (Fin n)) {t : ℕ} (g : Fin n → ℕ)
    (hg : ∀ a ∈ S, g a < t)
    (hgb : ∀ b < t, #(S.filter fun a => g a = b) = k - 1 ∧
      ∑ a ∈ S.filter (fun a => g a = b), wt k s a ≤ 1) : Groups s S t g := by
  refine ⟨hg, fun b hb => ?_⟩
  rw [fits_iff k (by omega), (hgb b hb).1]
  push_cast [show 1 ≤ k by omega]
  linarith [(hgb b hb).2]

/-- Glue three groupings into a packing into `k + 1` bins. -/
lemma assemble (hs0 : ∀ i, 0 ≤ s i) {A B : Finset (Fin n)} (hAB : Disjoint A B) {r t m : ℕ}
    {gA gB gO : Fin n → ℕ} (hA : Groups s A r gA) (hB : Groups s B t gB)
    (hO : Groups s (univ \ (A ∪ B)) m gO) (hrtm : r + t + m ≤ k + 1) : Packs s (k + 1) := by
  classical
  have h1 := groups_union s hAB hA hB
  have h2 := groups_union s (Finset.disjoint_sdiff : Disjoint (A ∪ B) (univ \ (A ∪ B))) h1 hO
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at h2
  exact packs_of_groups s (groups_mono_r s h2 hrtm hs0)

end Mirup.Deficiency
