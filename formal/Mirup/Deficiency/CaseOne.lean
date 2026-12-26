import Mirup.Deficiency.Cases

/-!
# Case (i): a trial `t ≥ 1` succeeds

The special bin holds the heavy items and a set `J` of `k - q - t - a` light labels, and weighs
at most `q + t`. Every set of `#J + 1` light labels together with the heavy items weighs more
than `q + t - 1` (trial `t - 1` failed). Then `t` full bins by clipped savings and `k - t`
ordinary bins complete a packing into `k + 1` bins.
-/

open Finset

namespace Mirup.Deficiency

variable {n k q : ℕ} {s : Sizes n} {Lf : List (Multiset (Fin n) × ℝ)}

theorem case_one (H : Hyp k q s Lf) {t : ℕ} (ht : 1 ≤ t) (hta : t ≤ #(Hv k s) + 1)
    (J : Finset (Fin n)) (hJ : J ⊆ Lt k s) (hJc : #J + q + t + #(Hv k s) = k)
    (hfit : ∑ i ∈ Hv k s, wt k s i + ∑ i ∈ J, wt k s i ≤ q + t)
    (hfail : ∀ J' ⊆ Lt k s, #J' = #J + 1 →
      (q : ℝ) + t - 1 < ∑ i ∈ Hv k s, wt k s i + ∑ i ∈ J', wt k s i) :
    Packs s (k + 1) := by
  classical
  have hk := H.hk
  have hn := H.hn
  have hq := H.hq
  set a := #(Hv k s) with ha
  set w := wt k s with hw
  have haq : a ≤ q := card_Hv_le H
  have hLtc : #(Lt k s) + a = n := card_Lt
  -- the special bin
  set T := Hv k s ∪ J with hT
  have hdisjHJ : Disjoint (Hv k s) J := Finset.disjoint_of_subset_right hJ disj_Hv_Lt
  have hTc : #T = a + #J := Finset.card_union_of_disjoint hdisjHJ
  have hTfit : Groups s T 1 (fun _ => 0) := by
    refine groups_single s T ?_
    rw [fits_iff k (by omega), Finset.sum_union hdisjHJ, hTc]
    have : ((a + #J : ℕ) : ℝ) + q + t = k := by exact_mod_cast (by omega : a + #J + q + t = k)
    push_cast at this ⊢
    linarith
  -- the remaining light labels
  set U := Lt k s \ J with hU
  have hUc : #U + #J = #(Lt k s) := by
    rw [hU, Finset.card_sdiff_of_subset hJ]; have := Finset.card_le_card hJ; omega
  -- full patterns avoiding `J`
  set L' := Lf.filter fun p => decide (∀ d ∈ J, d ∉ p.1) with hL'
  have hL'sub : ∀ p ∈ L', p ∈ Lf := fun p hp => List.mem_of_mem_filter hp
  have hL'U : ∀ p ∈ L', ∀ i ∈ p.1, i ∈ U := by
    intro p hp i hi
    have hpf := hL'sub p hp
    have hav : ∀ d ∈ J, d ∉ p.1 := by simpa using (List.mem_filter.mp hp).2
    exact Finset.mem_sdiff.mpr ⟨mem_Lt.mpr (H.hLl p hpf i hi), fun hiJ => hav i hiJ hi⟩
  have hcostL' : (2 * t : ℝ) - 1 ≤ cost L' := by
    have h1 : cost Lf ≤ cost L' + ∑ d ∈ J, cov Lf d := cost_avoid H.hL0 J
    have h2 : ∑ d ∈ J, cov Lf d ≤ #J := by
      calc ∑ d ∈ J, cov Lf d ≤ ∑ _d ∈ J, (1 : ℝ) := Finset.sum_le_sum fun d _ => H.hLcov d
        _ = #J := by simp
    have h3 := H.hLF
    have : ((#J : ℕ) : ℝ) + q + t + a = k := by exact_mod_cast (by omega : #J + q + t + a = k)
    have : (t : ℝ) ≤ a + 1 := by exact_mod_cast hta
    linarith
  -- the lightest `t (k - 1)` labels of `U`
  have hUbig : t * (k - 1) ≤ #U := by
    have e1 : #U + #J + a = n := by omega
    have e2 : n + q = k * (k - 1) := hn
    have htk : t ≤ k := by omega
    have h1 : t * (k - 1) + (k - t) * (k - 1) = k * (k - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' htk]
    have h2 : k - t ≤ (k - t) * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    generalize t * (k - 1) = A at h1 ⊢
    generalize (k - t) * (k - 1) = B at h1 h2
    generalize k * (k - 1) = C at h1 e2
    omega
  obtain ⟨S, hSU, hSc, hSl⟩ := exists_lightest w U hUbig
  have hSc' : #S = t * (k - 1) := hSc
  obtain ⟨gS, hgS, hgSb⟩ := clipped (ℓ := k - 1) (t := t) (by omega) (by omega) w U S L'
    (fun p hp => H.hL0 p (hL'sub p hp)) (fun p hp => H.hLc p (hL'sub p hp))
    (fun p hp => H.hLw p (hL'sub p hp)) hL'U
    (fun i => (cov_filter_le H.hL0 _ i).trans (H.hLcov i)) hcostL' hSU hSc'
    (fun i hi j hj hjS => hSl i hi j hj hjS)
  have hSgroups : Groups s S t gS := full_groups (by omega) S gS hgS hgSb
  -- the lightest label `y` of `U` lies in `S`
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hSc']; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S w hSne
  have hyU := hSU hyS
  have hyJ : y ∉ J := (Finset.mem_sdiff.mp hyU).2
  have hyLt : y ∈ Lt k s := (Finset.mem_sdiff.mp hyU).1
  have hfail' := hfail (insert y J) (Finset.insert_subset hyLt hJ)
    (Finset.card_insert_of_notMem hyJ)
  rw [Finset.sum_insert hyJ] at hfail'
  have hwS : w y ≤ ∑ i ∈ S, w i :=
    Finset.single_le_sum (fun i _ => (H.hw0 i).le) hyS
  -- the ordinary items
  have hTS : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro i hiT hiS
    have hiU := hSU hiS
    rcases Finset.mem_union.mp hiT with h | h
    · exact Finset.disjoint_left.mp disj_Hv_Lt h (Finset.mem_sdiff.mp hiU).1
    · exact (Finset.mem_sdiff.mp hiU).2 h
  set O := univ \ (T ∪ S) with hO
  have hOc : #O + #T + #S = n := by
    rw [hO, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_union_of_disjoint hTS]
    have := Finset.card_le_univ (T ∪ S)
    rw [Finset.card_union_of_disjoint hTS] at this; simp at this; omega
  have hOk : #O = (k - t) * (k - 2) := by
    have htk : t ≤ k := by omega
    zify [htk, (by omega : 2 ≤ k), (by omega : 1 ≤ k)] at hOc hTc hSc' hJc hLtc hn ⊢
    nlinarith
  have hOLt : ∀ i ∈ O, i ∈ Lt k s := by
    intro i hi
    rw [hO, Finset.mem_sdiff, Finset.mem_union, not_or] at hi
    rw [Lt_eq, Finset.mem_sdiff]
    exact ⟨mem_univ _, fun h => hi.2.1 (Finset.mem_union_left _ h)⟩
  have hWO : ∑ i, w i = ∑ i ∈ T, w i + ∑ i ∈ S, w i + ∑ i ∈ O, w i := by
    rw [← Finset.sum_union hTS, ← Finset.sum_union (Finset.disjoint_sdiff :
      Disjoint (T ∪ S) (univ \ (T ∪ S))), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [Finset.sum_union hdisjHJ] at hWO
  obtain ⟨gO, hgO⟩ := ordinary (s := s) (by omega) O (m := k - t) (by omega) hOk zero_le_one
    (fun i hi => mem_Lt.mp (hOLt i hi)) (fun i _ => (H.hw0 i).le) (by
      have hW := H.hW
      have htk : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
      push_cast [(by omega : t ≤ k), (by omega : 1 ≤ k - t)]
      linarith)
  exact assemble H.hs0 hTS hTfit hSgroups hgO (by omega)

end Mirup.Deficiency
