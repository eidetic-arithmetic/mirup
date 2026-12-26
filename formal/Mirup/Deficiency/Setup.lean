import Mirup.Deficiency.Normal
import Mirup.Deficiency.Clipped

/-!
# Tools for the deficiency theorem

Groupings of item sets into bins, gluing them into a packing, lightest subsets and averaging,
the deficiency inequality, and the mass of full patterns.
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

/-! ## Groupings -/

/-- `g` splits `A` into `r` bins, each fitting. -/
def Groups (s : Sizes n) (A : Finset (Fin n)) (r : ℕ) (g : Fin n → ℕ) : Prop :=
  (∀ i ∈ A, g i < r) ∧ ∀ b < r, ∑ i ∈ A.filter (fun i => g i = b), s i ≤ 1

lemma groups_single (s : Sizes n) (A : Finset (Fin n)) (h : ∑ i ∈ A, s i ≤ 1) :
    Groups s A 1 (fun _ => 0) :=
  ⟨fun _ _ => one_pos, fun b hb => by
    have : b = 0 := by omega
    subst this; simpa using h⟩

/-- Glue groupings of disjoint sets. -/
lemma groups_union (s : Sizes n) {A B : Finset (Fin n)} (hAB : Disjoint A B) {r t : ℕ}
    {gA gB : Fin n → ℕ} (hA : Groups s A r gA) (hB : Groups s B t gB) :
    Groups s (A ∪ B) (r + t) (fun i => if i ∈ A then gA i else r + gB i) := by
  classical
  refine ⟨fun i hi => ?_, fun b hb => ?_⟩
  · rcases Finset.mem_union.mp hi with h | h
    · simp only [if_pos h]; have := hA.1 i h; omega
    · have hnA : i ∉ A := Finset.disjoint_right.mp hAB h
      simp only [if_neg hnA]; have := hB.1 i h; omega
  · by_cases hbr : b < r
    · have : (A ∪ B).filter (fun i => (if i ∈ A then gA i else r + gB i) = b) =
          A.filter fun i => gA i = b := by
        ext i
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · simp only [if_pos h1] at h2; exact ⟨h1, h2⟩
          · by_cases h3 : i ∈ A
            · simp only [if_pos h3] at h2; exact ⟨h3, h2⟩
            · simp only [if_neg h3] at h2; omega
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, by simp [h1, h2]⟩
      rw [this]; exact hA.2 b hbr
    · have : (A ∪ B).filter (fun i => (if i ∈ A then gA i else r + gB i) = b) =
          B.filter fun i => gB i = b - r := by
        ext i
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · simp only [if_pos h1] at h2; have := hA.1 i h1; omega
          · have hnA : i ∉ A := Finset.disjoint_right.mp hAB h1
            simp only [if_neg hnA] at h2; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          have hnA : i ∉ A := Finset.disjoint_right.mp hAB h1
          exact ⟨Or.inr h1, by simp only [if_neg hnA]; omega⟩
      rw [this]; exact hB.2 (b - r) (by omega)

lemma groups_mono_r (s : Sizes n) {A : Finset (Fin n)} {r r' : ℕ} {g : Fin n → ℕ}
    (h : Groups s A r g) (hr : r ≤ r') (hs : ∀ i, 0 ≤ s i) : Groups s A r' g := by
  refine ⟨fun i hi => lt_of_lt_of_le (h.1 i hi) hr, fun b hb => ?_⟩
  by_cases hb' : b < r
  · exact h.2 b hb'
  · have : A.filter (fun i => g i = b) = ∅ := by
      ext i; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi hgi; have := h.1 i hi; omega
    rw [this]; simp

theorem packs_of_groups (s : Sizes n) {H : ℕ} {g : Fin n → ℕ} (h : Groups s univ H g) :
    Packs s H := by
  refine ⟨fun i => ⟨g i, h.1 i (mem_univ _)⟩, fun b => ?_⟩
  have := h.2 b b.2
  convert this using 2
  ext i; simp [Fin.ext_iff]

/-! ## Weights -/

/-- Weight `k s - 1` of an item. -/
noncomputable def wt (k : ℕ) (s : Sizes n) (i : Fin n) : ℝ := k * s i - 1

lemma sum_s_eq (k : ℕ) (hk : 0 < k) (s : Sizes n) (G : Finset (Fin n)) :
    ∑ i ∈ G, s i = (∑ i ∈ G, wt k s i + #G) / k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hk', Finset.sum_mul]
  simp only [wt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (k : ℝ) (s i)]
  ring

/-- A set of items fits iff its weight is at most `k` minus its size. -/
lemma fits_iff (k : ℕ) (hk : 0 < k) (s : Sizes n) (G : Finset (Fin n)) :
    ∑ i ∈ G, s i ≤ 1 ↔ ∑ i ∈ G, wt k s i ≤ k - #G := by
  rw [sum_s_eq k hk, div_le_one (by positivity)]
  constructor <;> intro h <;> linarith

lemma load_wt (k : ℕ) (s : Sizes n) (P : Multiset (Fin n)) :
    load (wt k s) P = k * load s P - P.card := by
  unfold load wt
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; push_cast; ring

/-! ## Lightest subsets and averaging -/

/-- Every set has a lightest subset of each size up to its own. -/
lemma exists_lightest (w : Fin n → ℝ) (U : Finset (Fin n)) {j : ℕ} (hj : j ≤ #U) :
    ∃ S ⊆ U, #S = j ∧ ∀ i ∈ S, ∀ x ∈ U, x ∉ S → w i ≤ w x := by
  classical
  induction j with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨S, hSU, hSc, hS⟩ := ih (by omega)
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSU]; omega
    obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image (U \ S) w hne
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    refine ⟨insert y S, Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hSU,
      by rw [Finset.card_insert_of_notMem hyS, hSc], fun i hi x hx hxS => ?_⟩
    have hxS' : x ∉ S := fun h => hxS (Finset.mem_insert_of_mem h)
    have hxy : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hx, hxS'⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hymin x hxy
    · exact hS i hi x hx hxS'

/-- The lightest `j` of `N` elements weigh at most `j/N` of the total. -/
lemma avg_lightest (w : Fin n → ℝ) (U S : Finset (Fin n)) (hSU : S ⊆ U)
    (hS : ∀ i ∈ S, ∀ x ∈ U, x ∉ S → w i ≤ w x) :
    (#U : ℝ) * ∑ i ∈ S, w i ≤ #S * ∑ i ∈ U, w i := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S w hne
  have h1 : ∑ i ∈ S, w i ≤ #S * w m := by
    calc ∑ i ∈ S, w i ≤ ∑ i ∈ S, w m := Finset.sum_le_sum fun i hi => hmax i hi
      _ = #S * w m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (#(U \ S) : ℝ) * w m ≤ ∑ i ∈ U \ S, w i := by
    calc (#(U \ S) : ℝ) * w m = ∑ i ∈ U \ S, w m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ U \ S, w i := Finset.sum_le_sum fun x hx =>
          hS m hm x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  have hU : ∑ i ∈ U, w i = ∑ i ∈ S, w i + ∑ i ∈ U \ S, w i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSU]
  have hc : (#U : ℝ) = #S + #(U \ S) := by
    rw [Finset.card_sdiff_of_subset hSU]; push_cast [Finset.card_le_card hSU]; ring
  rw [hU, hc]
  have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have : (#(U \ S) : ℝ) * ∑ i ∈ S, w i ≤ #S * ∑ i ∈ U \ S, w i := by
    calc (#(U \ S) : ℝ) * ∑ i ∈ S, w i ≤ #(U \ S) * (#S * w m) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = #S * (#(U \ S) * w m) := by ring
      _ ≤ #S * ∑ i ∈ U \ S, w i := mul_le_mul_of_nonneg_left h2 hS0
  nlinarith

/-! ## Lists of patterns -/

lemma cost_append (L M : List (Multiset (Fin n) × ℝ)) : cost (L ++ M) = cost L + cost M := by
  simp [cost]

lemma cov_append (L M : List (Multiset (Fin n) × ℝ)) (i : Fin n) :
    cov (L ++ M) i = cov L i + cov M i := by
  simp [cov]

lemma cov_nonneg {L : List (Multiset (Fin n) × ℝ)} (h0 : ∀ p ∈ L, 0 ≤ p.2) (i : Fin n) :
    0 ≤ cov L i :=
  List.sum_nonneg fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (h0 p hp) (Nat.cast_nonneg _)

lemma cov_filter_le {L : List (Multiset (Fin n) × ℝ)} (h0 : ∀ p ∈ L, 0 ≤ p.2)
    (f : Multiset (Fin n) × ℝ → Bool) (i : Fin n) : cov (L.filter f) i ≤ cov L i := by
  induction L with
  | nil => simp [cov]
  | cons p L ih =>
    have ih := ih fun q hq => h0 q (by simp [hq])
    have hp : 0 ≤ p.2 * (p.1.count i : ℝ) := mul_nonneg (h0 p (by simp)) (Nat.cast_nonneg _)
    by_cases hf : f p
    · simp only [List.filter_cons_of_pos hf]
      simp only [cov, List.map_cons, List.sum_cons] at ih ⊢; linarith
    · simp only [List.filter_cons_of_neg hf]
      simp only [cov, List.map_cons, List.sum_cons] at ih ⊢; linarith

/-- Sum of pattern sizes against coverage. -/
lemma sum_cov (L : List (Multiset (Fin n) × ℝ)) :
    ∑ i, cov L i = (L.map fun p => p.2 * (p.1.card : ℝ)).sum := by
  have := sum_cov_mul L (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  congr 1
  apply List.map_congr_left
  intro p _
  unfold load
  simp

/-- Deleting a set `D` of labels destroys mass at most `∑_{d ∈ D} cov d`. -/
lemma cost_avoid {L : List (Multiset (Fin n) × ℝ)} (h0 : ∀ p ∈ L, 0 ≤ p.2) (D : Finset (Fin n)) :
    cost L ≤ cost (L.filter fun p => decide (∀ d ∈ D, d ∉ p.1)) + ∑ d ∈ D, cov L d := by
  classical
  induction L with
  | nil => simp [cost, cov]
  | cons p L ih =>
    have ih := ih fun q hq => h0 q (by simp [hq])
    have hp0 := h0 p (by simp)
    have hsplit : ∑ d ∈ D, cov (p :: L) d = ∑ d ∈ D, p.2 * (p.1.count d : ℝ) + ∑ d ∈ D, cov L d := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsplit]
    by_cases hf : ∀ d ∈ D, d ∉ p.1
    · rw [List.filter_cons_of_pos (by simpa using hf)]
      simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
      have : 0 ≤ ∑ d ∈ D, p.2 * (p.1.count d : ℝ) :=
        Finset.sum_nonneg fun d _ => mul_nonneg hp0 (Nat.cast_nonneg _)
      linarith
    · rw [List.filter_cons_of_neg (by simpa using hf)]
      push Not at hf
      obtain ⟨d, hd, hdp⟩ := hf
      have : p.2 ≤ ∑ d ∈ D, p.2 * (p.1.count d : ℝ) := by
        calc p.2 = p.2 * (1 : ℕ) := by simp
          _ ≤ p.2 * (p.1.count d : ℝ) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast Multiset.one_le_count_iff_mem.mpr hdp) hp0
          _ ≤ ∑ d ∈ D, p.2 * (p.1.count d : ℝ) :=
              Finset.single_le_sum (f := fun d => p.2 * (p.1.count d : ℝ))
                (fun d _ => mul_nonneg hp0 (Nat.cast_nonneg _)) hd
      simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
      linarith

end Mirup.Deficiency
