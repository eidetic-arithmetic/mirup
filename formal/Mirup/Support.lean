import Mathlib

/-!
# Reducing the support of a fractional solution

A nonnegative combination `∑ x j • A j` can be rewritten with the same value, no larger total
weight, and linearly independent columns on its support. Consequently the support has at most
`d` columns (the dimension), as for a basic solution.
-/

open Finset

namespace Mirup

variable {d m : ℕ}

/-- The support of `x`. -/
noncomputable def supp (x : Fin m → ℝ) : Finset (Fin m) := univ.filter fun j => x j ≠ 0

theorem reduce_support (A : Fin m → Fin d → ℝ) :
    ∀ (k : ℕ) (x : Fin m → ℝ), #(supp x) = k → (∀ j, 0 ≤ x j) →
    ∃ x' : Fin m → ℝ, (∀ j, 0 ≤ x' j) ∧ (∑ j, x' j • A j = ∑ j, x j • A j) ∧
      (∑ j, x' j ≤ ∑ j, x j) ∧ supp x' ⊆ supp x ∧
      LinearIndependent ℝ (fun j : supp x' => A j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk hx
  by_cases hli : LinearIndependent ℝ (fun j : supp x => A j)
  · exact ⟨x, hx, rfl, le_rfl, subset_rfl, hli⟩
  -- a dependence among the support columns
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, j0, hj0⟩ := hli
  -- extend `g` by zero and choose its sign so that the total weight does not increase
  let z0 : Fin m → ℝ := fun j => if h : j ∈ supp x then g ⟨j, h⟩ else 0
  have hz0 : ∑ j, z0 j • A j = 0 := by
    rw [← hg]
    rw [← Finset.sum_subset (Finset.subset_univ (supp x)) (fun j _ hj => by simp [z0, hj])]
    rw [← Finset.sum_coe_sort (supp x)]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [z0, hj]
  have hz0ne : z0 j0 ≠ 0 := by simp [z0, j0.2, hj0]
  have hz0supp : ∀ j, j ∉ supp x → z0 j = 0 := fun j hj => by simp [z0, hj]
  let z : Fin m → ℝ := if ∑ j, z0 j ≤ 0 then z0 else fun j => - z0 j
  have hz : ∑ j, z j • A j = 0 := by
    simp only [z]; split_ifs
    · exact hz0
    · simp [neg_smul, Finset.sum_neg_distrib, hz0]
  have hzsum : ∑ j, z j ≤ 0 := by
    simp only [z]; split_ifs with h
    · exact h
    · simp only [Finset.sum_neg_distrib]; push Not at h; linarith
  have hzsupp : ∀ j, j ∉ supp x → z j = 0 := fun j hj => by
    simp only [z]; split_ifs <;> simp [hz0supp j hj]
  -- some coordinate of `z` is negative
  have hneg : ∃ j, z j < 0 := by
    by_contra hno; push Not at hno
    have hall : ∀ j ∈ univ, z j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hno j)).1
        (le_antisymm hzsum (Finset.sum_nonneg fun j _ => hno j))
      exact this
    have : z j0 = 0 := hall j0 (mem_univ _)
    simp only [z] at this; split_ifs at this <;> simp_all
  -- the ratio test
  let N := univ.filter fun j => z j < 0
  have hN : N.Nonempty := by obtain ⟨j, hj⟩ := hneg; exact ⟨j, by simp [N, hj]⟩
  obtain ⟨j1, hj1N, hmin⟩ := N.exists_min_image (fun j => x j / (- z j)) hN
  have hj1 : z j1 < 0 := (Finset.mem_filter.mp hj1N).2
  set θ := x j1 / (- z j1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (hx j1) (by linarith)
  let x' : Fin m → ℝ := fun j => x j + θ * z j
  have hx' : ∀ j, 0 ≤ x' j := by
    intro j
    by_cases hj : z j < 0
    · have := hmin j (by simp [N, hj])
      simp only [x']
      have hzj : 0 < -z j := by linarith
      rw [le_div_iff₀ hzj] at this
      linarith
    · push Not at hj; simp only [x']; nlinarith [hx j]
  have hsum' : ∑ j, x' j • A j = ∑ j, x j • A j := by
    simp only [x', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hz, smul_zero,
      add_zero]
  have hw' : ∑ j, x' j ≤ ∑ j, x j := by
    simp only [x', Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hsub : supp x' ⊆ supp x := by
    intro j hj
    simp only [supp, mem_filter, mem_univ, true_and] at hj ⊢
    intro h0; apply hj
    have : z j = 0 := hzsupp j (by simp [supp, h0])
    simp [x', h0, this]
  have hj1x : j1 ∈ supp x := by
    by_contra h; exact absurd (hzsupp j1 h) (ne_of_lt hj1)
  have hj1x' : j1 ∉ supp x' := by
    simp only [supp, mem_filter, mem_univ, true_and, not_not, x']
    have hz1 : z j1 ≠ 0 := ne_of_lt hj1
    rw [hθ, div_neg, neg_mul, div_mul_cancel₀ _ hz1]; ring
  have hlt : #(supp x') < k := hk ▸ Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hj1x' (he ▸ hj1x)⟩)
  obtain ⟨x'', h1, h2, h3, h4, h5⟩ := ih _ hlt x' rfl hx'
  exact ⟨x'', h1, h2.trans hsum', h3.trans hw', h4.trans hsub, h5⟩

/-- A reduced support has at most `d` columns. -/
theorem card_supp_le {A : Fin m → Fin d → ℝ} {x : Fin m → ℝ}
    (h : LinearIndependent ℝ (fun j : supp x => A j)) : #(supp x) ≤ d := by
  have := h.fintype_card_le_finrank
  simpa using this

end Mirup
