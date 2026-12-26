import Mirup.TypeLP

/-!
# Normal form of an LP solution

From a fractional cover of cost at most `c` we obtain one that covers every label exactly once,
with the same cost and fitting patterns: thin out one label at a time, keeping a fraction of
each pattern and removing the label from the rest.
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

/-- Keep a fraction `1 - θ` of every pattern and remove label `i` from the rest. -/
noncomputable def thin (i : Fin n) (θ : ℝ) (L : List (Multiset (Fin n) × ℝ)) :
    List (Multiset (Fin n) × ℝ) :=
  L.flatMap fun p => [(p.1, (1 - θ) * p.2), (p.1.filter (· ≠ i), θ * p.2)]

lemma sum_thin (i : Fin n) (θ : ℝ) (L : List (Multiset (Fin n) × ℝ))
    (g : Multiset (Fin n) × ℝ → ℝ) :
    ((thin i θ L).map g).sum =
      (L.map fun p => g (p.1, (1 - θ) * p.2) + g (p.1.filter (· ≠ i), θ * p.2)).sum := by
  unfold thin
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp

lemma cost_thin (i : Fin n) (θ : ℝ) (L : List (Multiset (Fin n) × ℝ)) :
    cost (thin i θ L) = cost L := by
  unfold cost
  rw [sum_thin]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

lemma cov_thin (i : Fin n) (θ : ℝ) (L : List (Multiset (Fin n) × ℝ)) (l : Fin n) :
    cov (thin i θ L) l = if l = i then (1 - θ) * cov L l else cov L l := by
  unfold cov
  rw [sum_thin]
  split_ifs with h
  · subst h
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [Multiset.count_filter]
    ring
  · congr 1
    apply List.map_congr_left
    intro p _
    simp only [Multiset.count_filter, if_pos h]
    ring

lemma load_le_of_le {s : Sizes n} (hs : ∀ i, 0 ≤ s i) {P Q : Multiset (Fin n)} (h : P ≤ Q) :
    load s P ≤ load s Q := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  unfold load
  rw [Multiset.map_add, Multiset.sum_add]
  have : 0 ≤ (R.map s).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact hs j
  linarith

/-- **Normal form.** -/
theorem exact_cover {s : Sizes n} (hs : ∀ i, 0 ≤ s i) (L : List (Multiset (Fin n) × ℝ))
    (h0 : ∀ p ∈ L, 0 ≤ p.2) (hfit : ∀ p ∈ L, Fits s p.1) (hcov : ∀ l, 1 ≤ cov L l) :
    ∃ L' : List (Multiset (Fin n) × ℝ), (∀ p ∈ L', 0 ≤ p.2) ∧ (∀ p ∈ L', Fits s p.1) ∧
      cost L' = cost L ∧ (∀ l, cov L' l = 1) ∧
      ∀ p ∈ L', ∃ q ∈ L, p.1 ≤ q.1 := by
  suffices key : ∀ ls : List (Fin n), ∃ L' : List (Multiset (Fin n) × ℝ),
      (∀ p ∈ L', 0 ≤ p.2) ∧ (∀ p ∈ L', Fits s p.1) ∧ cost L' = cost L ∧
      (∀ l, 1 ≤ cov L' l) ∧ (∀ l ∈ ls, cov L' l = 1) ∧ ∀ p ∈ L', ∃ q ∈ L, p.1 ≤ q.1 by
    obtain ⟨L', a, b, c, -, e, f⟩ := key (List.finRange n)
    exact ⟨L', a, b, c, fun l => e l (List.mem_finRange l), f⟩
  intro ls
  induction ls with
  | nil => exact ⟨L, h0, hfit, rfl, hcov, by simp, fun p hp => ⟨p, hp, le_rfl⟩⟩
  | cons i ls ih =>
    obtain ⟨L1, a1, b1, c1, d1, e1, f1⟩ := ih
    have hpos : 0 < cov L1 i := lt_of_lt_of_le one_pos (d1 i)
    set θ := 1 - 1 / cov L1 i with hθ
    have hθ0 : 0 ≤ θ := by
      rw [hθ, sub_nonneg, div_le_one hpos]; exact d1 i
    have hθ1 : 0 ≤ 1 - θ := by rw [hθ]; simp; positivity
    refine ⟨thin i θ L1, ?_, ?_, by rw [cost_thin, c1], fun l => ?_, fun l hl => ?_, ?_⟩
    · intro p hp
      simp only [thin, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨q, hq, rfl | rfl⟩ := hp
      · exact mul_nonneg hθ1 (a1 q hq)
      · exact mul_nonneg hθ0 (a1 q hq)
    · intro p hp
      simp only [thin, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨q, hq, rfl | rfl⟩ := hp
      · exact b1 q hq
      · exact (load_le_of_le hs (Multiset.filter_le _ _)).trans (b1 q hq)
    · rw [cov_thin]
      split_ifs with h
      · subst h; rw [hθ]; field_simp; linarith
      · exact d1 l
    · rw [cov_thin]
      split_ifs with h
      · subst h; rw [hθ]; field_simp; ring
      · exact e1 l (by simpa [h] using hl)
    · intro p hp
      simp only [thin, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨q, hq, rfl | rfl⟩ := hp
      · exact f1 q hq
      · obtain ⟨r, hr, hqr⟩ := f1 q hq
        exact ⟨r, hr, (Multiset.filter_le _ _).trans hqr⟩

end Mirup.Deficiency
