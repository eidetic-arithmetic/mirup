import Mirup.Deficiency.Parts

/-!
# Case (iv): the exceptional boundary `k = 3q - 1`, `a = q`, `h > 2q - 1`

Two full bins by clipped savings; `q` special bins, each one heavy item and `k - 4` light
labels; `k - q - 1` ordinary bins. Among admissible special parts take one of greatest weight.
-/

open Finset

namespace Mirup.Deficiency

variable {n k q : ℕ} {s : Sizes n} {Lf : List (Multiset (Fin n) × ℝ)}

/-- Admissible special parts: `q` disjoint sets of `ℓ` labels of `R`, the `i`-th fitting with
heavy item `e i`. -/
def Adm (w : Fin n → ℝ) (R : Finset (Fin n)) (ℓ : ℕ) (e : Fin q → Fin n)
    (φ : Fin q → Finset (Fin n)) : Prop :=
  (∀ i, φ i ⊆ R) ∧ (∀ i, #(φ i) = ℓ) ∧ (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧
    ∀ i, w (e i) + ∑ x ∈ φ i, w x ≤ 3

theorem case_four (H : Hyp k q s Lf) (hkq : k + 1 = 3 * q) (ha : #(Hv k s) = q)
    (hh : (2 * q : ℝ) - 1 < ∑ i ∈ Hv k s, wt k s i) : Packs s (k + 1) := by
  classical
  have hk := H.hk
  have hn := H.hn
  have hq3 : 3 ≤ q := by omega
  obtain ⟨p, hqp⟩ : ∃ p, q = p + 3 := ⟨q - 3, by omega⟩
  have hkp : k = 3 * p + 8 := by omega
  set w := wt k s with hw
  set h := ∑ i ∈ Hv k s, w i with hhdef
  set ℓ := k - 4 with hℓ
  have hLtc : #(Lt k s) + q = n := ha ▸ card_Lt
  have hw2 : ∀ i ∈ Hv k s, w i ≤ 2 := fun i hi => heavy_le_two H ha hi
  -- two full bins
  have hS2big : 2 * (k - 1) ≤ #(Lt k s) := by
    have hLtc' := hLtc
    subst hqp hkp
    have : 3 * p + 8 - 1 = 3 * p + 7 := by omega
    rw [this] at hn ⊢
    nlinarith
  obtain ⟨S2, hS2L, hS2c, hS2l⟩ := exists_lightest w (Lt k s) hS2big
  have hcostLf : (2 * 2 : ℝ) - 1 ≤ cost Lf := by
    have := H.hLF
    have : (q : ℝ) + 3 ≤ k := by exact_mod_cast (by omega : q + 3 ≤ k)
    linarith
  obtain ⟨g2, hg2, hg2b⟩ := clipped (ℓ := k - 1) (t := 2) (by omega) (by omega) w (Lt k s) S2 Lf
    H.hL0 H.hLc H.hLw (fun p hp i hi => mem_Lt.mpr (H.hLl p hp i hi)) H.hLcov hcostLf hS2L
    hS2c hS2l
  have hS2groups : Groups s S2 2 g2 := full_groups (by omega) S2 g2 hg2 hg2b
  -- the rest of the light labels
  set R := Lt k s \ S2 with hR
  have hRc : #R + 2 * (k - 1) = #(Lt k s) := by
    rw [hR, Finset.card_sdiff_of_subset hS2L]; omega
  have hW := H.hW
  have hsplitW := sum_split (k := k) (s := s) w
  have hS2w0 : 0 ≤ ∑ i ∈ S2, w i := Finset.sum_nonneg fun i _ => (H.hw0 i).le
  have hLtR : ∑ i ∈ Lt k s, w i = ∑ i ∈ S2, w i + ∑ i ∈ R, w i := by
    rw [hR, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS2L]
  have hRw : ∑ i ∈ R, w i ≤ (k - q + 1 : ℕ) := by
    push_cast [(by omega : q ≤ k)]
    linarith
  -- heavy items enumerated
  let eH : Fin q ≃ Hv k s := ((Hv k s).equivFin.trans (finCongr ha)).symm
  let e : Fin q → Fin n := fun i => (eH i).1
  have heHv : ∀ i, e i ∈ Hv k s := fun i => (eH i).2
  have he_inj : Function.Injective e := fun i j hij => eH.injective (Subtype.ext hij)
  have he_surj : ∀ x ∈ Hv k s, ∃ i, e i = x := fun x hx => ⟨eH.symm ⟨x, hx⟩, by simp [e]⟩
  have hhsum : h = ∑ i, w (e i) := by
    rw [hhdef]
    have : Hv k s = univ.map ⟨e, he_inj⟩ := by
      ext x; simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun hx => he_surj x hx, fun ⟨i, hi⟩ => hi ▸ heHv i⟩
    rw [this, Finset.sum_map]; rfl
  -- an initial admissible choice
  have hRcard : (q - 1) * ℓ + ℓ * (k - q + 1) ≤ #R := by
    have hRc' := hRc
    have hLtc' := hLtc
    rw [hℓ]
    subst hqp hkp
    have e1 : 3 * p + 8 - 1 = 3 * p + 7 := by omega
    have e2 : p + 3 - 1 = p + 2 := by omega
    have e3 : 3 * p + 8 - (p + 3) + 1 = 2 * p + 6 := by omega
    have e4 : 3 * p + 8 - 4 = 3 * p + 4 := by omega
    rw [e1] at hRc' hn
    rw [e2, e3, e4]
    nlinarith
  obtain ⟨g0, hg0r, hg0⟩ := parts w (fun x => (H.hw0 x).le) (ℓ := ℓ) (N := ℓ * (k - q + 1))
    (B := ((k - q + 1 : ℕ) : ℝ)) (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.mul_pos (by omega) (by omega)) (by push_cast; exact le_rfl) q R hRw (by
      have : q * ℓ = (q - 1) * ℓ + ℓ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega)
  let φ0 : Fin q → Finset (Fin n) := fun i => R.filter fun x => g0 x = i
  have hφ0 : Adm w R ℓ e φ0 := by
    refine ⟨fun i => Finset.filter_subset _ _, fun i => (hg0 i i.2).1, fun i j hij => ?_,
      fun i => ?_⟩
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact hij (Fin.ext (h1.symm.trans h2))
    · have := hw2 (e i) (heHv i)
      have := (hg0 i i.2).2
      linarith
  -- a heaviest admissible choice
  obtain ⟨φ, hφA, hφmax⟩ := Finset.exists_max_image
    (univ.filter fun φ : Fin q → Finset (Fin n) => Adm w R ℓ e φ)
    (fun φ => ∑ i, ∑ x ∈ φ i, w x) ⟨φ0, by simp [hφ0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφA
  obtain ⟨hφR, hφc, hφd, hφfit⟩ := hφA
  set U := univ.biUnion φ with hU
  have hUR : U ⊆ R := Finset.biUnion_subset.mpr fun i _ => hφR i
  have hUc : #U = q * ℓ := by
    rw [hU, Finset.card_biUnion fun i _ j _ hij => hφd i j hij]
    simp [hφc]
  have hUw : ∑ x ∈ U, w x = ∑ i, ∑ x ∈ φ i, w x :=
    Finset.sum_biUnion fun i _ j _ hij => hφd i j hij
  -- the special part `A` and its grouping
  set A := Hv k s ∪ U with hA
  have hHvU : Disjoint (Hv k s) U :=
    Finset.disjoint_of_subset_right (hUR.trans (Finset.sdiff_subset)) disj_Hv_Lt
  let idx : Fin n → ℕ := fun x =>
    if hx : x ∈ Hv k s then (eH.symm ⟨x, hx⟩ : ℕ)
    else if hx' : ∃ i, x ∈ φ i then (hx'.choose : ℕ) else 0
  have hidx_e : ∀ i, idx (e i) = i := fun i => by simp [idx, heHv i, e]
  have hidx_φ : ∀ i, ∀ x ∈ φ i, idx x = i := by
    intro i x hx
    have hxHv : x ∉ Hv k s := fun h' =>
      Finset.disjoint_left.mp hHvU h' (Finset.mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)
    have hex : ∃ j, x ∈ φ j := ⟨i, hx⟩
    simp only [idx, dif_neg hxHv, dif_pos hex]
    by_contra hne
    exact Finset.disjoint_left.mp (hφd _ _ (fun h' => hne (congrArg Fin.val h'))) hex.choose_spec hx
  have hAfib : ∀ i : Fin q, A.filter (fun x => idx x = i) = insert (e i) (φ i) := by
    intro i
    ext x
    simp only [Finset.mem_filter, hA, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨hx | hx, hxi⟩
      · obtain ⟨j, rfl⟩ := he_surj x hx
        rw [hidx_e] at hxi; left; rw [Fin.ext hxi]
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
        rw [hidx_φ j x hj] at hxi; right; rw [← Fin.ext hxi]; exact hj
    · rintro (rfl | hx)
      · exact ⟨Or.inl (heHv i), hidx_e i⟩
      · exact ⟨Or.inr (Finset.mem_biUnion.mpr ⟨i, mem_univ _, hx⟩), hidx_φ i x hx⟩
  have heφ : ∀ i, e i ∉ φ i := fun i h' =>
    Finset.disjoint_left.mp hHvU (heHv i) (Finset.mem_biUnion.mpr ⟨i, mem_univ _, h'⟩)
  have hAgroups : Groups s A q idx := by
    refine ⟨fun x hx => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_union.mp hx with h1 | h1
      · obtain ⟨j, rfl⟩ := he_surj x h1; rw [hidx_e]; exact j.2
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h1; rw [hidx_φ j x hj]; exact j.2
    · have := hAfib ⟨b, hb⟩
      simp only at this
      rw [this, fits_iff k (by omega), Finset.card_insert_of_notMem (heφ _),
        Finset.sum_insert (heφ _), hφc]
      have := hφfit ⟨b, hb⟩
      have e4 : ((ℓ + 1 : ℕ) : ℝ) = k - 3 := by
        rw [show ℓ + 1 = k - 3 by omega]; push_cast [(by omega : 3 ≤ k)]; ring
      rw [e4]
      linarith
  -- the ordinary items
  have hAS2 : Disjoint A S2 := by
    rw [Finset.disjoint_left]
    intro x hxA hxS
    rcases Finset.mem_union.mp hxA with h1 | h1
    · exact Finset.disjoint_left.mp disj_Hv_Lt h1 (hS2L hxS)
    · exact (Finset.mem_sdiff.mp (hUR h1)).2 hxS
  set O := univ \ (A ∪ S2) with hO
  have hOR : O = R \ U := by
    ext x
    simp only [hO, hR, hA, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      not_or, Lt_eq]
    tauto
  have hOc : #O = (k - q - 1) * (k - 2) := by
    rw [hOR, Finset.card_sdiff_of_subset hUR, hUc]
    have hqU : q * ℓ ≤ #R := by
      have := Finset.card_le_card hUR; rw [hUc] at this; exact this
    have hRc' := hRc
    have hLtc' := hLtc
    rw [hℓ] at hqU ⊢
    subst hqp hkp
    have e1 : 3 * p + 8 - 1 = 3 * p + 7 := by omega
    have e3 : 3 * p + 8 - (p + 3) - 1 = 2 * p + 4 := by omega
    have e5 : 3 * p + 8 - 2 = 3 * p + 6 := by omega
    have e4 : 3 * p + 8 - 4 = 3 * p + 4 := by omega
    rw [e1] at hRc' hn
    rw [e3, e5]
    rw [e4] at hqU ⊢
    have : #R = 9 * p ^ 2 + 37 * p + 36 := by nlinarith
    rw [this]
    have : (p + 3) * (3 * p + 4) ≤ 9 * p ^ 2 + 37 * p + 36 := by nlinarith
    zify [this]
    ring
  have hOLt : ∀ x ∈ O, w x ≤ 1 := fun x hx => by
    rw [hOR] at hx; exact mem_Lt.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hRsplit : ∑ x ∈ R, w x = ∑ x ∈ U, w x + ∑ x ∈ O, w x := by
    rw [hOR, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUR]
  have hm : 0 < k - q - 1 := by omega
  by_cases hbig : (2 * q : ℝ) ≤ h + ∑ i, ∑ x ∈ φ i, w x
  · obtain ⟨gO, hgO⟩ := ordinary (s := s) (by omega) O hm hOc zero_le_one hOLt
      (fun x _ => (H.hw0 x).le) (by
        push_cast [(by omega : q ≤ k), (by omega : 1 ≤ k - q), (by omega : 1 ≤ k - q - 1)]
        have : (k : ℝ) + 1 = 3 * q := by exact_mod_cast hkq
        linarith)
    exact assemble H.hs0 hAS2 hAgroups hS2groups hgO (by omega)
  push Not at hbig
  -- some special bin weighs less than `2`
  obtain ⟨i, hi⟩ : ∃ i, w (e i) + ∑ x ∈ φ i, w x < 2 := by
    by_contra hcon
    push Not at hcon
    have : ∑ _i : Fin q, (2 : ℝ) ≤ ∑ i, (w (e i) + ∑ x ∈ φ i, w x) :=
      Finset.sum_le_sum fun i _ => hcon i
    rw [Finset.sum_add_distrib, ← hhsum] at this
    simp at this
    linarith
  have hei := mem_Hv.mp (heHv i)
  -- maximality: unused labels are at most every label of `φ i`
  have hexch : ∀ y ∈ O, ∀ x ∈ φ i, w y ≤ w x := by
    intro y hy x hx
    by_contra hlt
    push Not at hlt
    rw [hOR] at hy
    obtain ⟨hyR, hyU⟩ := Finset.mem_sdiff.mp hy
    have hyφ : ∀ j, y ∉ φ j := fun j h' => hyU (Finset.mem_biUnion.mpr ⟨j, mem_univ _, h'⟩)
    have hyφx : y ∉ (φ i).erase x := fun h' => hyφ i (Finset.mem_of_mem_erase h')
    set φ' := Function.update φ i (insert y ((φ i).erase x)) with hφ'
    have hsumi : ∑ z ∈ φ' i, w z = ∑ z ∈ φ i, w z - w x + w y := by
      rw [hφ', Function.update_self, Finset.sum_insert hyφx, Finset.sum_erase_eq_sub hx]; ring
    have hφ'A : Adm w R ℓ e φ' := by
      refine ⟨fun j => ?_, fun j => ?_, fun j j' hjj' => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [hφ', Function.update_self]
          exact Finset.insert_subset hyR ((Finset.erase_subset _ _).trans (hφR _))
        · rw [hφ', Function.update_of_ne hj]; exact hφR j
      · by_cases hj : j = i
        · subst hj; rw [hφ', Function.update_self, Finset.card_insert_of_notMem hyφx,
            Finset.card_erase_of_mem hx, hφc]
          have : 0 < #(φ j) := Finset.card_pos.mpr ⟨x, hx⟩
          rw [hφc] at this; omega
        · rw [hφ', Function.update_of_ne hj]; exact hφc j
      · have key : ∀ j j', j ≠ j' → j = i → Disjoint (φ' j) (φ' j') := by
          intro j j' hjj' hj
          subst hj
          rw [hφ', Function.update_self, Function.update_of_ne (Ne.symm hjj')]
          rw [Finset.disjoint_insert_left]
          exact ⟨hyφ j', Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (hφd _ _ hjj')⟩
        by_cases hj : j = i
        · exact key j j' hjj' hj
        · by_cases hj' : j' = i
          · exact (key j' j (Ne.symm hjj') hj').symm
          · rw [hφ', Function.update_of_ne hj, Function.update_of_ne hj']; exact hφd j j' hjj'
      · by_cases hj : j = i
        · subst hj; rw [hsumi]
          have := hOLt y (by rw [hOR]; exact Finset.mem_sdiff.mpr ⟨hyR, hyU⟩)
          have := H.hw0 x
          linarith
        · rw [hφ', Function.update_of_ne hj]; exact hφfit j
    have hmax := hφmax φ' (by simp [hφ'A])
    have : ∑ j, ∑ z ∈ φ' j, w z = ∑ j, ∑ z ∈ φ j, w z - w x + w y := by
      rw [← Finset.add_sum_erase univ (fun j => ∑ z ∈ φ' j, w z) (mem_univ i),
        ← Finset.add_sum_erase univ (fun j => ∑ z ∈ φ j, w z) (mem_univ i), hsumi]
      have : ∑ j ∈ univ.erase i, ∑ z ∈ φ' j, w z = ∑ j ∈ univ.erase i, ∑ z ∈ φ j, w z :=
        Finset.sum_congr rfl fun j hj => by
          rw [hφ', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this]; ring
    rw [this] at hmax
    linarith
  -- so all ordinary items weigh less than `1/ℓ`
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hyc : ∀ y ∈ O, w y ≤ 1 / ℓ := by
    intro y hy
    have h1 : (ℓ : ℝ) * w y ≤ ∑ x ∈ φ i, w x := by
      calc (ℓ : ℝ) * w y = ∑ _x ∈ φ i, w y := by rw [Finset.sum_const, hφc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun x hx => hexch y hy x hx
    rw [le_div_iff₀ hℓpos]
    linarith
  obtain ⟨gO, hgO⟩ := ordinary (s := s) (by omega) O hm hOc (by positivity) hyc
    (fun x _ => (H.hw0 x).le) (by
      have hU0 : 0 ≤ ∑ x ∈ U, w x := Finset.sum_nonneg fun x _ => (H.hw0 x).le
      have hk' : (k : ℝ) + 1 = 3 * q := by exact_mod_cast hkq
      have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hℓq : (ℓ : ℝ) = 3 * q - 5 := by
        have h5 : ℓ + 5 = 3 * q := by omega
        have : (ℓ : ℝ) + 5 = 3 * q := by exact_mod_cast h5
        linarith only [this]
      have hmR : ((k - q - 1 : ℕ) : ℝ) = (k : ℝ) - q - 1 := by
        have e : k - q - 1 + q + 1 = k := by omega
        have : ((k - q - 1 : ℕ) : ℝ) + q + 1 = k := by exact_mod_cast e
        linarith only [this]
      rw [hmR]
      have hfrac : ((k : ℝ) - q - 1 - 1) * (1 / ℓ) ≤ 1 := by
        rw [mul_one_div, div_le_one hℓpos]; linarith only [hℓq, hk', hq3']
      linarith only [hfrac, hRsplit, hLtR, hsplitW, hW, hh, hU0, hS2w0, hk', hq3'])
  exact assemble H.hs0 hAS2 hAgroups hS2groups hgO (by omega)

end Mirup.Deficiency
