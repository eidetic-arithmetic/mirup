import Mirup.Deficiency.Cases

/-!
# Case (ii): trial `0` succeeds

The heavy items and `k - q - a` light labels fit in one special bin of weight at most `q`.
Raise its weight towards `q - 1` by exchanges; if that stalls, all remaining items are light
enough for `k` ordinary bins anyway.
-/

open Finset

namespace Mirup.Deficiency

variable {n k q : ℕ} {s : Sizes n} {Lf : List (Multiset (Fin n) × ℝ)}

lemma groups_empty (s : Sizes n) : Groups s ∅ 0 (fun _ => 0) :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun b hb => absurd hb (Nat.not_lt_zero _)⟩

/-- `(k - 1)(q - 1) ≤ (k - q)²` when `3q ≤ k + 1`. -/
lemma key_ineq {k q : ℝ} (hq : 3 * q ≤ k + 1) (hq0 : 1 ≤ q) :
    (k - 1) * (q - 1) ≤ (k - q) ^ 2 := by
  nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ k - 3 * q + 1 by linarith)]

theorem case_two (H : Hyp k q s Lf) (J0 : Finset (Fin n)) (hJ0 : J0 ⊆ Lt k s)
    (hJ0c : #J0 + q + #(Hv k s) = k)
    (hfit0 : ∑ i ∈ Hv k s, wt k s i + ∑ i ∈ J0, wt k s i ≤ q) : Packs s (k + 1) := by
  classical
  have hk := H.hk
  have hn := H.hn
  have hq := H.hq
  set a := #(Hv k s) with ha
  set w := wt k s with hw
  set h := ∑ i ∈ Hv k s, w i with hh
  have haq : a ≤ q := card_Hv_le H
  have hLtc : #(Lt k s) + a = n := card_Lt
  have hha : (a : ℝ) ≤ h := heavy_ge H
  -- choose a heaviest admissible set
  set C := (Lt k s).powerset.filter fun J => #J = #J0 ∧ h + ∑ i ∈ J, w i ≤ q with hC
  have hC0 : J0 ∈ C := by simp [hC, hJ0, hfit0]
  obtain ⟨J, hJC, hJmax⟩ := Finset.exists_max_image C (fun J => ∑ i ∈ J, w i) ⟨J0, hC0⟩
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at hJC
  obtain ⟨hJ, hJc, hJfit⟩ := hJC
  have hdisjHJ : Disjoint (Hv k s) J := Finset.disjoint_of_subset_right hJ disj_Hv_Lt
  set T := Hv k s ∪ J with hT
  have hTc : #T = a + #J := Finset.card_union_of_disjoint hdisjHJ
  have hTfit : Groups s T 1 (fun _ => 0) := by
    refine groups_single s T ?_
    rw [fits_iff k (by omega), Finset.sum_union hdisjHJ, hTc]
    have : ((a + #J : ℕ) : ℝ) + q = k := by exact_mod_cast (by omega : a + #J + q = k)
    push_cast at this ⊢
    linarith
  set O := univ \ (T ∪ ∅) with hO
  have hOT : O = Lt k s \ J := by
    ext i
    simp only [hO, hT, Finset.union_empty, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, not_or, Lt_eq]
  have hOc : #O = k * (k - 2) := by
    rw [hOT, Finset.card_sdiff_of_subset hJ]
    have : #J ≤ #(Lt k s) := Finset.card_le_card hJ
    zify [this, (by omega : 2 ≤ k), (by omega : 1 ≤ k)] at hn hLtc hJc hJ0c ⊢
    nlinarith
  have hOLt : ∀ i ∈ O, wt k s i ≤ 1 := fun i hi => by
    rw [hOT] at hi; exact mem_Lt.mp (Finset.mem_sdiff.mp hi).1
  have hWsplit : ∑ i, w i = h + ∑ i ∈ J, w i + ∑ i ∈ O, w i := by
    rw [hh, ← Finset.sum_union hdisjHJ, ← hT, hO, Finset.union_empty,
      ← Finset.sum_union (Finset.disjoint_sdiff : Disjoint T (univ \ T)),
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hW := H.hW
  have hwJ0 : 0 ≤ ∑ i ∈ J, w i := Finset.sum_nonneg fun i _ => (H.hw0 i).le
  by_cases hbig : (q : ℝ) - 1 ≤ h + ∑ i ∈ J, w i
  · obtain ⟨gO, hgO⟩ := ordinary (s := s) (by omega) O (m := k) (by omega) hOc zero_le_one
      hOLt (fun i _ => (H.hw0 i).le) (by linarith)
    exact assemble H.hs0 (Finset.disjoint_empty_right T) hTfit (groups_empty s) hgO (by omega)
  push Not at hbig
  have hq1 : (1 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ h := le_trans (Nat.cast_nonneg _) hha
    have : (1 : ℝ) < q := by linarith
    linarith
  -- maximality: every unused light label is at most every label of `J`
  have hexch : ∀ y ∈ O, ∀ x ∈ J, w y ≤ w x := by
    intro y hy x hx
    by_contra hlt
    push Not at hlt
    rw [hOT] at hy
    have hyJ : y ∉ J := (Finset.mem_sdiff.mp hy).2
    have hyLt := (Finset.mem_sdiff.mp hy).1
    set J' := insert y (J.erase x) with hJ'
    have hyJ' : y ∉ J.erase x := fun h' => hyJ (Finset.mem_of_mem_erase h')
    have hsum' : ∑ i ∈ J', w i = ∑ i ∈ J, w i - w x + w y := by
      rw [hJ', Finset.sum_insert hyJ', Finset.sum_erase_eq_sub hx]; ring
    have hJ'C : J' ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hyLt ((Finset.erase_subset _ _).trans hJ), ?_, ?_⟩
      · rw [hJ', Finset.card_insert_of_notMem hyJ', Finset.card_erase_of_mem hx, ← hJc]
        have : 0 < #J := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      · rw [hsum']
        have := mem_Lt.mp hyLt
        have := H.hw0 x
        linarith
    have := hJmax J' hJ'C
    rw [hsum'] at this
    linarith
  -- `J` is nonempty
  have hJpos : 0 < #J := by
    by_contra h0
    have : #J = 0 := by omega
    omega
  have hkq : (0 : ℝ) < k - q := by
    have : q < k := by omega
    have : (q : ℝ) < k := by exact_mod_cast this
    linarith
  set c := ((q : ℝ) - 1) / (k - q) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hkq.le
  have hyc : ∀ y ∈ O, w y ≤ c := by
    intro y hy
    have h1 : (#J : ℝ) * w y ≤ ∑ i ∈ J, w i := by
      calc (#J : ℝ) * w y = ∑ _i ∈ J, w y := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun x hx => hexch y hy x hx
    have h2 : w y ≤ 1 := hOLt y hy
    have hJk : (#J : ℝ) + a = k - q := by
      have : ((#J + q + a : ℕ) : ℝ) = k := by exact_mod_cast (by omega : #J + q + a = k)
      push_cast at this; linarith
    rw [hc, le_div_iff₀ hkq, ← hJk]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    nlinarith
  have hkey := key_ineq (k := (k : ℝ)) (q := (q : ℝ)) (by exact_mod_cast hq) hq1
  have hcbound : (k - 1) * c ≤ k - q := by
    rw [hc, mul_div_assoc', div_le_iff₀ hkq]; nlinarith
  obtain ⟨gO, hgO⟩ := ordinary (s := s) (by omega) O (m := k) (by omega) hOc hc0
    hyc (fun i _ => (H.hw0 i).le) (by
      have : (0 : ℝ) ≤ h := le_trans (Nat.cast_nonneg _) hha
      push_cast [(by omega : 1 ≤ k)]
      linarith)
  exact assemble H.hs0 (Finset.disjoint_empty_right T) hTfit (groups_empty s) hgO (by omega)

end Mirup.Deficiency
