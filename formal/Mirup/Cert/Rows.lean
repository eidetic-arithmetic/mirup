import Mirup.Cert.Sem

namespace Mirup.Cert

open List

lemma dot_range_map : ∀ (V : ℕ) (f : ℕ → ℤ) (v : ℕ → ℝ),
    dot ((List.range V).map f) v = ∑ i ∈ Finset.range V, (f i : ℝ) * v i
  | 0, f, v => by simp [dot]
  | V + 1, f, v => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, dot, Finset.sum_range_succ']
      rw [show f ∘ Nat.succ = fun i => f (i + 1) from rfl, dot_range_map V (fun i => f (i + 1))]
      ring

lemma sum_count (V : ℕ) (v : ℕ → ℝ) : ∀ (l : List ℕ), (∀ x ∈ l, x < V) →
    ∑ i ∈ Finset.range V, (l.count i : ℝ) * v i = lsum v l
  | [], _ => by simp
  | a :: l, h => by
      have ha : a < V := h a (by simp)
      rw [lsum_cons, ← sum_count V v l (fun x hx => h x (by simp [hx]))]
      simp only [List.count_cons, beq_iff_eq]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq (Finset.range V) a v]
      simp [Finset.mem_range.mpr ha]; ring

lemma dot_denseOf (V : ℕ) (pos neg : List ℕ) (v : ℕ → ℝ) (hp : ∀ x ∈ pos, x < V)
    (hn : ∀ x ∈ neg, x < V) : dot (denseOf V pos neg) v = lsum v pos - lsum v neg := by
  unfold denseOf
  rw [dot_range_map, ← sum_count V v pos hp, ← sum_count V v neg hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

lemma holds_mkRow {V : ℕ} {pos neg : List ℕ} {rhs : ℤ} {st : Bool} {v : ℕ → ℝ}
    (hp : ∀ x ∈ pos, x < V) (hn : ∀ x ∈ neg, x < V)
    (h : if st then lsum v pos - lsum v neg < rhs else lsum v pos - lsum v neg ≤ rhs) :
    (mkRow V pos neg rhs st).Holds v := by
  unfold Row.Holds mkRow; simp only; rw [dot_denseOf V pos neg v hp hn]; exact h

lemma lsum_flatten_replicate (v : ℕ → ℝ) (l : List ℕ) :
    ∀ m : ℕ, lsum v (List.replicate m l).flatten = m * lsum v l
  | 0 => by simp
  | m + 1 => by rw [List.replicate_succ, List.flatten_cons, lsum_append,
      lsum_flatten_replicate v l m]; push_cast; ring

/-- Every row built by `linRows` holds, given the abstract facts it encodes. -/
theorem rows_hold (k n : ℕ) (b F G : List (List ℕ)) (last : Bool) (dummy : ℕ) (v : ℕ → ℝ)
    (hord : ∀ i < n, v (i + 1) ≤ v i)
    (hF : ∀ f ∈ F, lsum v f ≤ 1) (hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n)
    (hG : ∀ g ∈ G, 1 < lsum v g) (hGl : ∀ g ∈ G, ∀ x ∈ g, x ≤ n)
    (hsmall : 1 < k * v n)
    (hbl : ∀ a ∈ b, ∀ x ∈ a, x ≤ n)
    (hRn : (b.map List.length).sum ≤ n)
    (hbin : ∀ j < b.length, lsum v (b.getD j []) ≤ v (n + 1 + j))
    (hrej : ∀ j < k + 1, 1 < v (b.map List.length).sum + v (n + 1 + j))
    (hvol : if 0 < dummy then
        (k : ℝ) * lsum v (List.range' (b.map List.length).sum
          (n + (k + 1) + 1 - (b.map List.length).sum)) < (k : ℝ) * k - dummy
      else (k : ℝ) * lsum v (List.range' (b.map List.length).sum
          (n + (k + 1) + 1 - (b.map List.length).sum)) ≤ (k : ℝ) * k)
    (hlast : last = true → ∀ a ∈ b, 1 < lsum v (a ++ [(b.map List.length).sum])) :
    ∀ r ∈ linRows k n b F G last dummy, r.Holds v := by
  intro r hr
  set R := (b.map List.length).sum with hR
  simp only [linRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_singleton] at hr
  rcases hr with (((((⟨i, hi, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨g, hg, rfl⟩) | rfl) | ⟨j, hj, hr⟩) | rfl) | hr
  · refine holds_mkRow (by simp; omega) (by simp; omega) ?_
    simp; linarith [hord i hi]
  · refine holds_mkRow (fun x hx => by have := hFl f hf x hx; omega) (by simp) ?_
    simp; exact_mod_cast hF f hf
  · refine holds_mkRow (by simp) (fun x hx => by have := hGl g hg x hx; omega) ?_
    simp; have := hG g hg; push_cast; linarith
  · refine holds_mkRow (by simp) (by simp [List.mem_replicate]; omega) ?_
    simp [lsum_replicate]; linarith
  · rcases hr with hr | hr
    · split_ifs at hr with hjb
      · simp at hr; subst hr
        refine holds_mkRow (fun x hx => ?_) (by simp; omega) ?_
        · have hmem : b.getD j [] ∈ b := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb]; simp
          have := hbl _ hmem x hx; omega
        · simp only [Bool.false_eq_true, ite_false, lsum_cons, lsum_nil]; push_cast
          have h := hbin j hjb; rw [List.getD_eq_getElem?_getD] at h; linarith
      · cases hr
    · subst hr
      refine holds_mkRow (by simp) (by simp; omega) ?_
      simp; have := hrej j hj; push_cast; linarith
  · refine holds_mkRow (fun x hx => ?_) (by simp) ?_
    · simp [List.mem_flatten, List.mem_replicate, List.mem_range'] at hx; omega
    · simp only [lsum_flatten_replicate, lsum_nil, sub_zero]
      by_cases hd : 0 < dummy
      · simp only [hd, decide_true, ite_true] at hvol ⊢
        push_cast; linarith
      · simp only [hd, decide_false, ite_false, Bool.false_eq_true] at hvol ⊢
        have : dummy = 0 := by omega
        subst this; push_cast; linarith
  · split_ifs at hr with hl
    · simp only [List.mem_map] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine holds_mkRow (by simp) (fun x hx => ?_) ?_
      · simp at hx; rcases hx with hx | rfl
        · have := hbl a ha x hx; omega
        · omega
      · simp; have := hlast hl a ha; simp at this; push_cast; linarith
    · cases hr

end Mirup.Cert
