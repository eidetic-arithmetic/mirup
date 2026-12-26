import Mirup.Seven.Walk

/-!
# Strict volume by rescaling

Shrinking every size by a common factor `c < 1` close enough to one keeps every item above `1/k`,
keeps every non-fitting pattern of at most `k - 1` items non-fitting, cannot increase the LP, and
makes the total volume strictly smaller than `k`. A packing of the shrunken instance is then a
packing of the original one.
-/

namespace Mirup.Seven

open Mirup.Cert

variable {k N : ℕ} {s : ℕ → ℝ}

lemma exists_scale (S : Finset ℝ) (hS : ∀ x ∈ S, 1 < x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ S, 1 < c * x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  · set m := S.min' hne
    have hm : 1 < m := hS m (S.min'_mem hne)
    refine ⟨(1 + 1 / m) / 2, by positivity, ?_, fun x hx => ?_⟩
    · have : 1 / m < 1 := by rw [div_lt_one (by linarith)]; exact hm
      linarith
    · have hxm : m ≤ x := S.min'_le x hx
      have h1 : 1 / m * m = 1 := by field_simp
      have : 1 / m < (1 + 1 / m) / 2 := by
        have : 1 / m < 1 := by rw [div_lt_one (by linarith)]; exact hm
        linarith
      have hpos : 0 < m := by linarith
      calc (1 : ℝ) = 1 / m * m := h1.symm
        _ < (1 + 1 / m) / 2 * m := by gcongr
        _ ≤ (1 + 1 / m) / 2 * x := by gcongr

/-- Value of a padded pattern. -/
noncomputable def pval (s : ℕ → ℝ) {L N : ℕ} (f : Fin L → Option (Fin N)) : ℝ :=
  ∑ t, (match f t with | none => 0 | some i => s i)

lemma sum_range_dite (s : ℕ → ℝ) : ∀ (l : List ℕ) (L : ℕ), l.length ≤ L →
    ∑ t ∈ Finset.range L, (if h : t < l.length then s l[t] else 0) = lsum s l
  | [], L, _ => by simp
  | x :: l, L, hL => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hL; omega⟩
    rw [Finset.sum_range_succ', lsum_cons, ← sum_range_dite s l L' (by simp at hL; omega)]
    have : ∀ t ∈ Finset.range L', (if h : t + 1 < (x :: l).length then s (x :: l)[t + 1] else 0) =
        (if h : t < l.length then s l[t] else 0) := by
      intro t _; by_cases h : t < l.length
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl this]; simp; ring

lemma pval_list (s : ℕ → ℝ) {L N : ℕ} (l : List ℕ) (hl : l.length ≤ L) (hN : ∀ x ∈ l, x < N) :
    ∃ f : Fin L → Option (Fin N), pval s f = lsum s l := by
  refine ⟨fun t => if h : t.val < l.length then some ⟨l[t.val], hN _ (List.getElem_mem h)⟩
    else none, ?_⟩
  unfold pval
  have hpt : ∀ t : Fin L, (match (if h : t.val < l.length then
      some (⟨l[t.val], hN _ (List.getElem_mem h)⟩ : Fin N) else none) with
      | none => 0 | some i => s i) = (fun t : ℕ => if h : t < l.length then s l[t] else 0) t.val := by
    intro t; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hpt t), Fin.sum_univ_eq_sum_range
    (fun t : ℕ => if h : t < l.length then s l[t] else 0) L]
  exact sum_range_dite s l L hl

lemma LPle_mono {m : ℕ} {s t : Fin m → ℝ} (h : ∀ P, Fits s P → Fits t P) {c : ℝ} (hlp : LPle s c) :
    LPle t c := by
  obtain ⟨r, P, x, hx, hP, hc, hcov⟩ := hlp
  exact ⟨r, P, x, hx, fun j => h _ (hP j), hc, hcov⟩

theorem packed_of_strict (H : Hyp k N s)
    (solve : ∀ s' : ℕ → ℝ, Hyp k N s' → lsum s' (List.range N) < k → Packed k N s') :
    Packed k N s := by
  classical
  have hk := kpos H
  let V : Finset ℝ := ((Finset.univ : Finset (Fin (k - 1) → Option (Fin N))).filter
      (fun f => 1 < pval s f)).image (pval s) ∪
    (Finset.univ : Finset (Fin N)).image (fun i : Fin N => (k : ℝ) * s i.val)
  obtain ⟨c, hc0, hc1, hcV⟩ := exists_scale V (by
    intro x hx
    simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨f, hf, rfl⟩ | ⟨i, rfl⟩
    · exact hf
    · exact k_mul_big H i.2)
  let s' : ℕ → ℝ := fun i => c * s i
  have hfits : ∀ (m : ℕ) (P : Multiset (Fin m)), Fits (fun i : Fin m => s i) P →
      Fits (fun i : Fin m => s' i) P := by
    intro m P hP
    unfold Fits load at *
    have : (P.map fun i : Fin m => s' i).sum = c * (P.map fun i : Fin m => s i).sum := by
      simp only [s']; rw [Multiset.sum_map_mul_left]
    rw [this]
    have h0 : 0 ≤ (P.map fun i : Fin m => s i).sum :=
      Multiset.sum_nonneg (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact H.nonneg i)
    nlinarith
  have lsum_s' : ∀ l, lsum s' l = c * lsum s l := by
    intro l; unfold lsum; simp only [s']; rw [List.sum_map_mul_left]
  have H' : Hyp k N s' :=
    { hk := H.hk
      nonneg := fun i => mul_nonneg hc0.le (H.nonneg i)
      big := fun i hi => by
        have := hcV (k * s i) (by
          simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr ⟨⟨i, hi⟩, rfl⟩)
        rw [one_div, inv_lt_iff_one_lt_mul₀ hk]; simp only [s']; nlinarith
      le1 := fun i hi => by
        have := H.le1 i hi; have := H.nonneg i; simp only [s']; nlinarith
      anti := fun i j hij hj => by
        have := H.anti i j hij hj; simp only [s']; nlinarith
      vol := by
        rw [lsum_s']; have := H.vol; have := lsum_nonneg H.nonneg (List.range N); nlinarith
      lp := fun m hm => LPle_mono (hfits m) (H.lp m hm)
      card := H.card }
  have hstrict : lsum s' (List.range N) < k := by
    rw [lsum_s']; have := H.vol; have := lsum_nonneg H.nonneg (List.range N); nlinarith
  obtain ⟨b, hp, hf, hl⟩ := solve s' H' hstrict
  refine ⟨b, hp, fun a ha => ?_, hl⟩
  have hlab : ∀ x ∈ a, x < N := fun x hx => mem_labels hp ha hx
  have hlen : a.length ≤ k - 1 := by
    by_contra hc
    exact absurd (hf a ha) (not_le.mpr (one_lt_lsum H' hlab (by omega)))
  by_contra hnf
  push Not at hnf
  obtain ⟨f, hfv⟩ := pval_list s (L := k - 1) a hlen hlab
  have := hcV (lsum s a) (by
    simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl ⟨f, by rw [hfv]; exact hnf, hfv⟩)
  have := hf a ha; rw [lsum_s'] at this; linarith

end Mirup.Seven
