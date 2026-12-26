import Mathlib
import Mirup.Boxes.Check
import Mirup.Pair.Sound

/-!
# Soundness of the checker for `Π(L, r)`
-/

open Finset

namespace Mirup.Boxes

open Mirup.Pair (Dom Mem vle vleI vle_iff vleI_iff vle_refl vle_trans raise length_raise getD_raise
  escapes forbid bound minimize minimize_sound bound_sound dot low sum_zipWith_mul foldl_min_le
  foldl_inv sum_map_le_of_index natsub_ge)

/-- A vector of the bad list. -/
def Good (L Q : ℕ) (v : List ℕ) : Prop :=
  v.length = Q ∧ (∀ a b, a ≤ b → b < Q → v.getD a 0 ≤ v.getD b 0) ∧ ∀ i, v.getD i 0 ≤ L

variable {L Q r : ℕ}

lemma raise_le {m v : List ℕ} (hv : Good L Q v) (hm : vle m v = true) {c val : ℕ}
    (hval : val ≤ v.getD c 0) : vle (raise m c val) v = true := by
  rw [vle_iff] at hm ⊢
  refine ⟨by rw [length_raise]; exact hm.1, fun τ hτ => ?_⟩
  rw [length_raise] at hτ
  rw [getD_raise m c val τ hτ]
  split_ifs with h
  · exact max_le (hm.2 τ hτ) (hval.trans (hv.2.1 c τ h (by rw [← hv.1, ← hm.1]; exact hτ)))
  · exact hm.2 τ hτ

lemma escapes_sound {U m v : List ℕ} {lim : List ℤ} (hv : Good L Q v) (hvU : vle v U = true)
    (hlim : lim.length = Q) (hvl : vleI v lim = false) (hm : vle m v = true) :
    ∃ m' ∈ escapes U lim m, vle m' v = true := by
  unfold escapes
  split_ifs with hml
  · have hvl' : ¬ (v.length = lim.length ∧
        ∀ i < v.length, ((v.getD i 0 : ℕ) : ℤ) ≤ lim.getD i 0) := by
      rw [← vleI_iff]; simp [hvl]
    have hlen : v.length = lim.length := by rw [hv.1, hlim]
    push Not at hvl'
    obtain ⟨c, hc, hcv⟩ := hvl' hlen
    rw [vleI_iff] at hml
    rw [vle_iff] at hm hvU
    have hmc : ((m.getD c 0 : ℕ) : ℤ) ≤ lim.getD c 0 := hml.2 c (by rw [hm.1]; exact hc)
    have hlim0 : 0 ≤ lim.getD c 0 := le_trans (by positivity) hmc
    have hU : lim.getD c 0 < (U.getD c 0 : ℤ) :=
      lt_of_lt_of_le hcv (by exact_mod_cast hvU.2 c hc)
    refine ⟨raise m c ((lim.getD c 0).toNat + 1), ?_, ?_⟩
    · rw [List.mem_filterMap]
      exact ⟨c, by rw [List.mem_range]; omega, by rw [ite_eq_left hU]⟩
    · apply raise_le hv ((vle_iff m v).2 hm)
      have : ((lim.getD c 0).toNat : ℤ) = lim.getD c 0 := Int.toNat_of_nonneg hlim0
      omega
  · exact ⟨m, List.mem_singleton_self _, hm⟩

/-- A good member of a domain outside the downset of `lim` survives its removal. -/
lemma forbid_sound {d : Dom} {v : List ℕ} {lim : List ℤ} (hv : Good L Q v) (hd : Mem d v)
    (hlim : lim.length = Q) (hvl : vleI v lim = false) : Mem (forbid d lim) v := by
  obtain ⟨hvU, m, hm, hmv⟩ := hd
  refine ⟨hvU, ?_⟩
  obtain ⟨m', hm', hm'v⟩ := escapes_sound hv hvU hlim hvl hmv
  have : m' ∈ (d.M.flatMap (escapes d.U lim)).mergeSort Pair.lexLe := by
    rw [List.mem_mergeSort, List.mem_flatMap]; exact ⟨m, hm, hm'⟩
  obtain ⟨a, ha, hav⟩ := minimize_sound _ m' this
  exact ⟨a, ha, vle_trans hav hm'v⟩

lemma forbidIf_sound {d : Dom} {v : List ℕ} {lim : List ℤ} (hv : Good L Q v) (hd : Mem d v)
    (hlim : lim.length = Q) (hvl : vleI v lim = false) : Mem (forbidIf d lim) v := by
  unfold forbidIf; split_ifs
  · exact forbid_sound hv hd hlim hvl
  · exact hd

/-! ## The invariant -/

variable {N : ℕ} (V : Fin N → List ℕ)

/-- Hypotheses on a bad list: good vectors, no `r - 1` of which fit together. -/
structure Bad (L Q r : ℕ) : Prop where
  good : ∀ j, Good L Q (V j)
  nofit : ∀ D : Finset (Fin N), #D = r - 1 → ∃ τ < Q, τ + 1 < ∑ j ∈ D, (V j).getD τ 0

/-- The assertion of a node. -/
def Inv (st : Dom × List Dom) (gs : List (Fin N)) : Prop :=
  gs.Nodup ∧ st.2.length = gs.length ∧
  (∀ i (h1 : i < st.2.length) (h2 : i < gs.length), Mem st.2[i] (V gs[i])) ∧
  ∀ j, j ∉ gs → Mem st.1 (V j)

variable {V}

lemma nodupB_iff : ∀ l : List ℕ, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | x :: xs => by simp [nodupB, nodupB_iff xs]

lemma length_left (rs : List Dom) (g : List ℕ) : (left Q rs g).length = Q := by simp [left]

/-- A member outside a reserved group cannot lie below the budget the group leaves. -/
lemma vleI_left_false (hB : Bad V L Q r) {st : Dom × List Dom} {gs : List (Fin N)}
    (hI : Inv V st gs) {g : List ℕ} (hgl : g.length + 2 = r) (hgn : g.Nodup)
    (hgs : ∀ i ∈ g, i < st.2.length) {j : Fin N} (hj : ∀ i ∈ g, gs[i]? ≠ some j) :
    vleI (V j) (left Q st.2 g) = false := by
  classical
  obtain ⟨hnd, hlen, hres, -⟩ := hI
  by_contra hc
  rw [Bool.not_eq_false, vleI_iff] at hc
  let G : ℕ → Fin N := fun i => gs.getD i j
  have hG : ∀ i ∈ g, ∃ h : i < gs.length, G i = gs[i] := fun i hi => by
    have h : i < gs.length := hlen ▸ hgs i hi
    exact ⟨h, by simp [G, List.getD_eq_getElem?_getD, h]⟩
  have hnd2 : (j :: g.map G).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
      obtain ⟨h, hGi⟩ := hG i hi
      exact hj i hi (by rw [List.getElem?_eq_getElem h, ← hGi, he])
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) hgn
      obtain ⟨h1, e1⟩ := hG a ha
      obtain ⟨h2, e2⟩ := hG b hb
      rw [e1, e2] at hab
      exact (hnd.getElem_inj_iff).1 hab
  obtain ⟨τ, hτ, hlt⟩ := hB.nofit (j :: g.map G).toFinset
    (by rw [List.toFinset_card_of_nodup hnd2]; simp; omega)
  rw [List.sum_toFinset _ hnd2] at hlt
  simp only [List.map_cons, List.sum_cons, List.map_map] at hlt
  have h1 := hc.2 τ (by rw [(hB.good j).1]; exact hτ)
  have h2 : (left Q st.2 g).getD τ 0 = ((τ + 1 : ℕ) : ℤ) -
      ((g.map fun i => ((st.2[i]?.map Dom.U).getD []).getD τ 0).sum : ℕ) := by
    simp [left, List.getD_eq_getElem?_getD, hτ]
  rw [h2] at h1
  have h3 : (g.map ((fun j => (V j).getD τ 0) ∘ G)).sum ≤
      (g.map fun i => ((st.2[i]?.map Dom.U).getD []).getD τ 0).sum := by
    apply List.sum_le_sum
    intro i hi
    obtain ⟨h, hGi⟩ := hG i hi
    have hi' := hgs i hi
    have := ((vle_iff _ _).1 (hres i hi' h).1).2 τ (by rw [(hB.good _).1]; exact hτ)
    simpa [hGi, List.getElem?_eq_getElem hi'] using this
  generalize (g.map fun i => ((st.2[i]?.map Dom.U).getD []).getD τ 0).sum = S at h1 h3
  omega

lemma pruneStep_inv (hB : Bad V L Q r) {st : Dom × List Dom} {gs : List (Fin N)}
    (h : Inv V st gs) (g : List ℕ) : Inv V (pruneStep Q r st g) gs := by
  unfold pruneStep
  split
  swap
  · exact h
  rename_i h1
  dsimp only
  split
  · exact h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, nodupB_iff] at h1
    obtain ⟨⟨hgl, hgn⟩, hgs⟩ := h1
    have key : ∀ j, (∀ i ∈ g, gs[i]? ≠ some j) → vleI (V j) (left Q st.2 g) = false :=
      fun j hj => vleI_left_false hB h hgl hgn hgs hj
    obtain ⟨hnd, hlen, hres, hfree⟩ := h
    refine ⟨hnd, by simp [hlen], fun b h3 h4 => ?_, fun j hj => ?_⟩
    · simp only [List.getElem_mapIdx]
      split_ifs with hb
      · exact hres b (by simpa using h3) h4
      · refine forbidIf_sound (hB.good _) (hres b (by simpa using h3) h4) (length_left _ _)
          (key _ fun i hi he => hb ?_)
        obtain ⟨hil, he⟩ := List.getElem?_eq_some_iff.mp he
        have := (hnd.getElem_inj_iff).1 he
        subst this; simpa using hi
    · exact forbidIf_sound (hB.good _) (hfree j hj) (length_left _ _)
        (key _ fun i hi he => hj (List.mem_of_getElem? he))

lemma prune_inv (hB : Bad V L Q r) {st : Dom × List Dom} {gs : List (Fin N)} (h : Inv V st gs) :
    Inv V (prune Q r st) gs :=
  foldl_inv (fun s => Inv V s gs) (pruneStep Q r) (fun s i hs => pruneStep_inv hB hs i) _ _ h

/-! ## Price leaves -/

lemma dot_eq {p m : List ℕ} (hp : p.length = Q) (hm : m.length = Q) :
    dot p m = ∑ τ ∈ range Q, p.getD τ 0 * m.getD τ 0 := by
  unfold dot; rw [sum_zipWith_mul p m (by rw [hp, hm]), hp]

lemma dot_mono {p m v : List ℕ} (hp : p.length = Q) (hv : v.length = Q)
    (hmv : vle m v = true) : dot p m ≤ dot p v := by
  rw [vle_iff] at hmv
  rw [dot_eq hp (hmv.1.trans hv), dot_eq hp hv]
  apply Finset.sum_le_sum; intro τ hτ
  exact Nat.mul_le_mul_left _ (hmv.2 τ (by rw [hmv.1, hv]; simpa using hτ))

lemma low_le {p : List ℕ} {d : Dom} {v : List ℕ} (hp : p.length = Q) (hv : Good L Q v)
    (h : Mem d v) : low p d ≤ dot p v := by
  obtain ⟨-, m, hm, hmv⟩ := h
  exact ((foldl_min_le (dot p) d.M _).2 m hm).trans (dot_mono hp hv.1 hmv)

theorem leaf_sound (hB : Bad V L Q r) (y : Fin N → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hmass : (r : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ < Q, ∑ j, y j * ((V j).getD τ 0 : ℝ) ≤ (τ : ℝ) + 1)
    {st : Dom × List Dom} {gs : List (Fin N)} (hI : Inv V st gs) {h : ℕ} {p : List ℕ}
    (hp : p.length = Q) (hleaf : leafOK Q r st h p = true) : False := by
  classical
  obtain ⟨hnd, hlen, hres, hfree⟩ := hI
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  obtain ⟨hh, hcost⟩ := hleaf
  set D : Fin N → ℝ := fun j => (dot p (V j) : ℝ) with hD
  -- (1) the budgets bound the total price
  have h1 : ∑ j, y j * D j ≤ (dot p (budget Q) : ℝ) := by
    have hb : (budget Q).length = Q := by simp [budget]
    have hbudget : ∀ τ ∈ range Q, (budget Q).getD τ 0 = τ + 1 := by
      intro τ hτ; simp [budget, List.getD_eq_getElem?_getD, Finset.mem_range.mp hτ]
    calc ∑ j, y j * D j
        = ∑ τ ∈ range Q, (p.getD τ 0 : ℝ) * ∑ j, y j * ((V j).getD τ 0 : ℝ) := by
          simp only [hD, dot_eq hp (hB.good _).1]
          push_cast
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ τ ∈ range Q, (p.getD τ 0 : ℝ) * ((τ : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro τ hτ
          exact mul_le_mul_of_nonneg_left (hbud τ (Finset.mem_range.mp hτ)) (Nat.cast_nonneg _)
      _ = (dot p (budget Q) : ℝ) := by
          rw [dot_eq hp hb]; push_cast
          exact Finset.sum_congr rfl fun τ hτ => by rw [hbudget τ hτ]; push_cast; ring
  -- (2) free members cost at least `h`
  have h2 : ∀ j, j ∉ gs → (h : ℝ) ≤ D j := fun j hj => by
    have := low_le hp (hB.good j) (hfree j hj)
    simp only [hD]; exact_mod_cast hh.trans this
  -- (3) reserved members
  have h3 : ∀ i (h1 : i < st.2.length) (h2 : i < gs.length),
      y gs[i] * ((h : ℝ) - D gs[i]) ≤ ((h - low p st.2[i] : ℕ) : ℝ) := by
    intro i hi1 hi2
    have hl := low_le hp (hB.good _) (hres i hi1 hi2)
    have hc := natsub_ge h (low p st.2[i])
    have hc0 : (0 : ℝ) ≤ ((h - low p st.2[i] : ℕ) : ℝ) := Nat.cast_nonneg _
    have hDl : ((low p st.2[i] : ℕ) : ℝ) ≤ D gs[i] := by simp only [hD]; exact_mod_cast hl
    rcases le_total ((h : ℝ) - D gs[i]) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonneg_of_nonpos (hy0 _) hneg).trans hc0
    · calc y gs[i] * ((h : ℝ) - D gs[i]) ≤ 1 * ((h : ℝ) - D gs[i]) :=
            mul_le_mul_of_nonneg_right (hy1 _) hpos
        _ ≤ ((h - low p st.2[i] : ℕ) : ℝ) := by linarith
  -- (4) assemble
  have hsplit : ∑ j, y j * ((h : ℝ) - D j) ≤
      ((st.2.map fun d => h - low p d).sum : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ gs.toFinset)]
    have hfreeSum : ∑ j ∈ univ \ gs.toFinset, y j * ((h : ℝ) - D j) ≤ 0 := by
      apply Finset.sum_nonpos; intro j hj
      have hj' : j ∉ gs := by simpa using hj
      exact mul_nonpos_of_nonneg_of_nonpos (hy0 j) (by linarith [h2 j hj'])
    have hres' : ∑ j ∈ gs.toFinset, y j * ((h : ℝ) - D j) ≤
        ((st.2.map fun d => h - low p d).sum : ℝ) := by
      rw [List.sum_toFinset _ hnd]
      push_cast
      rw [List.map_map]
      exact sum_map_le_of_index _ _ st.2 gs hlen (fun i hi1 hi2 => by simpa using h3 i hi1 hi2)
    linarith
  have htot : (h : ℝ) * ∑ j, y j ≤ (dot p (budget Q) : ℝ) + ((st.2.map fun d => h - low p d).sum : ℝ) := by
    have : (h : ℝ) * ∑ j, y j = ∑ j, y j * D j + ∑ j, y j * ((h : ℝ) - D j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hcostR : (dot p (budget Q) : ℝ) + ((st.2.map fun d => h - low p d).sum : ℝ) < r * (h : ℝ) := by
    exact_mod_cast hcost
  have hpos : (0 : ℝ) < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hcost; simp at hcost
    · exact_mod_cast h0
  have := mul_le_mul_of_nonneg_left hmass hpos.le
  linarith [mul_comm (r : ℝ) h]

/-! ## Splits and the whole tree -/

theorem check_sound (hB : Bad V L Q r) (y : Fin N → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hmass : (r : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ < Q, ∑ j, y j * ((V j).getD τ 0 : ℝ) ≤ (τ : ℝ) + 1) :
    ∀ (t : BT) (st : Dom × List Dom) (gs : List (Fin N)), Inv V st gs → check Q r st t = true → False := by
  intro t
  induction t with
  | L h p =>
    intro st gs hI hc
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    exact leaf_sound hB y hy0 hy1 hmass hbud (prune_inv hB hI) hc.1 hc.2
  | S k a yes no ihy ihn =>
    intro st gs hI hc
    have hI' := prune_inv hB hI
    obtain ⟨hnd, hlen, hres, hfree⟩ := hI'
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨ha, hbr⟩ := hc
    have hlim : (a.map Int.ofNat).length = Q := by simp [ha]
    set s := prune Q r st
    split_ifs at hbr with hk0
    · rw [Bool.and_eq_true] at hbr
      by_cases hex : ∃ j, j ∉ gs ∧ vle (V j) a = true
      · obtain ⟨j, hjg, hja⟩ := hex
        apply ihy _ (gs ++ [j]) _ hbr.1
        refine ⟨List.nodup_append.2 ⟨hnd, by simp, fun x hx y hy => by simp at hy; subst hy; exact fun h => hjg (h ▸ hx)⟩, by simp [hlen],
          fun i h1 h2 => ?_, fun j' hj' => hfree j' (fun h => hj' (List.mem_append_left _ h))⟩
        by_cases hi : i < s.2.length
        · rw [List.getElem_append_left hi, List.getElem_append_left (hlen ▸ hi)]
          exact hres i hi (hlen ▸ hi)
        · have hi1 : i = s.2.length := by simp at h1; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [hi1, hlen, Nat.sub_self, List.getElem_cons_zero]
          exact bound_sound (hfree j hjg) hja
      · push Not at hex
        apply ihn _ gs _ hbr.2
        refine ⟨hnd, hlen, hres, fun j hj => ?_⟩
        have := forbid_sound (hB.good j) (hfree j hj) hlim
          (by rw [Pair.vleI_ofNat]; simpa using hex j hj)
        exact this
    · have hk1 : k - 1 < s.2.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hbr; simp at hbr
      rw [List.getElem?_eq_getElem hk1] at hbr
      simp only [Bool.and_eq_true] at hbr
      have hkg : k - 1 < gs.length := hlen ▸ hk1
      have hmem := hres (k - 1) hk1 hkg
      by_cases hva : vle (V gs[k - 1]) a = true
      · apply ihy _ gs _ hbr.1
        refine ⟨hnd, by simp [hlen], fun i h1 h2 => ?_, hfree⟩
        rw [List.getElem_set]
        split_ifs with he
        · subst he; exact bound_sound hmem hva
        · exact hres i (by simpa using h1) h2
      · apply ihn _ gs _ hbr.2
        refine ⟨hnd, by simp [hlen], fun i h1 h2 => ?_, hfree⟩
        rw [List.getElem_set]
        split_ifs with he
        · subst he
          exact forbid_sound (hB.good _) hmem hlim (by rw [Pair.vleI_ofNat]; simpa using hva)
        · exact hres i (by simpa using h1) h2

end Mirup.Boxes
