import Mirup.Ceiling5
import Mirup.Reinsert

/-!
# Modified integer round-up from an accepted comparison tree

For any finite multiset of real item sizes in `(0, 1]` (any number of distinct sizes),
`LP ≤ 5` implies a packing into six bins.
-/

namespace Mirup

open Finset Cert

lemma lsum_range_eq (s : ℕ → ℝ) (m : ℕ) : lsum s (List.range m) = ∑ i ∈ Finset.range m, s i := by
  induction m with
  | zero => simp
  | succ m ih => rw [lsum_range_succ, ih, Finset.sum_range_succ]

/-- Patterns of items larger than `1/k` have fewer than `k` items. -/
lemma card_lt_of_fits {m k : ℕ} (hk : 0 < k) (t : Fin m → ℝ) (ht : ∀ i, 1 / (k : ℝ) < t i)
    (P : Multiset (Fin m)) (hP : Fits t P) : P.card ≤ k - 1 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ Q : Multiset (Fin m), Q ≠ 0 → (Q.card : ℝ) / k < (Q.map t).sum := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => intro h; exact absurd rfl h
    | cons a Q ih =>
      intro _
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      rcases eq_or_ne Q 0 with rfl | hQ
      · simpa using ht a
      · have := ih hQ; push_cast; rw [add_div]; linarith [ht a]
  by_contra hc
  have hne : P ≠ 0 := by rintro rfl; simp at hc
  have h1 := key P hne
  have h2 : (1 : ℝ) ≤ (P.card : ℝ) / k := by
    rw [le_div_iff₀ hkr, one_mul]; exact_mod_cast (by omega : k ≤ P.card)
  exact absurd hP (not_le.mpr (by unfold load; linarith))

/-- Bins given as lists become an assignment function. -/
lemma packed_to_fun {k N : ℕ} {s : ℕ → ℝ} (h : Packed k N s) :
    ∃ g : ℕ → Fin (k + 1), ∀ β, ∑ i ∈ (Finset.range N).filter (fun i => g i = β), s i ≤ 1 := by
  classical
  obtain ⟨b, hp, hfit, hlen⟩ := h
  have hnd : b.flatten.Nodup := hp.nodup_iff.mpr (List.nodup_range)
  obtain ⟨hnd1, hdisj⟩ := List.nodup_flatten.mp hnd
  let idx : ℕ → ℕ := fun i => b.findIdx (fun a => decide (i ∈ a))
  let g : ℕ → Fin (k + 1) := fun i => ⟨min (idx i) k, by omega⟩
  -- membership determines the bin
  have hbin : ∀ i β (hβ : β < b.length), i ∈ b[β] → idx i = β := by
    intro i β hβ hi
    have hex : idx i < b.length :=
      List.findIdx_lt_length_of_exists ⟨b[β], List.getElem_mem hβ, by simpa using hi⟩
    have hmem : i ∈ b[idx i] := by simpa using List.findIdx_getElem (w := hex)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj _ _ hex hβ hlt) hmem hi
    · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj _ _ hβ hex hlt) hi hmem
  refine ⟨g, fun β => ?_⟩
  by_cases hβ : β.val < b.length
  · have hset : (Finset.range N).filter (fun i => g i = β) = (b[β.val]).toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hiN, hgi⟩
        have hin : i ∈ b.flatten := hp.symm.subset (by simpa using hiN)
        obtain ⟨a, ha, hia⟩ := List.mem_flatten.mp hin
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        have := hbin i j hj hia
        have hj' : j = β.val := by
          have := congrArg Fin.val hgi; simp [g] at this; omega
        subst hj'; exact hia
      · intro hi
        refine ⟨?_, ?_⟩
        · have : i ∈ b.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hβ, hi⟩
          simpa using hp.subset this
        · apply Fin.ext; simp [g, hbin i β hβ hi]; omega
    rw [hset, List.sum_toFinset _ (hnd1 _ (List.getElem_mem hβ))]
    exact hfit _ (List.getElem_mem hβ)
  · have hempty : (Finset.range N).filter (fun i => g i = β) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hiN hgi
      have hin : i ∈ b.flatten := hp.symm.subset (by simpa using hiN)
      obtain ⟨a, ha, hia⟩ := List.mem_flatten.mp hin
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have := hbin i j hj hia
      have := congrArg Fin.val hgi; simp [g] at this; omega
    rw [hempty]; simp

/-- **From a solver for sorted large instances to MIRUP at ceiling `k`**, for real sizes and any
number of distinct sizes. -/
theorem mirup_of_sorted {k : ℕ} (hk : 2 ≤ k)
    (solve : ∀ (N : ℕ) (s : ℕ → ℝ), Hyp k N s → Packed k N s) {n : ℕ}
    (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s k) : Packs s (k + 1) := by
  classical
  let S := univ.filter (fun i => 1 / (k : ℝ) < s i)
  refine packs_of_large hpos (by omega) hlp S (fun i => by simp [S]) ?_
  -- sort the large items by nonincreasing size
  let cmp : Fin n → Fin n → Bool := fun a b => decide (s b ≤ s a)
  let l := S.toList.mergeSort cmp
  have hl_perm : l.Perm S.toList := List.mergeSort_perm _ _
  have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList S)
  have hl_sorted : List.Pairwise (fun a b => cmp a b = true) l := List.pairwise_mergeSort (le := cmp)
    (fun a b c hab hbc => by simp only [cmp, decide_eq_true_eq] at *; linarith)
    (fun a b => by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    S.toList
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun x => by simp [l]
  set m := l.length with hm
  let s' : ℕ → ℝ := fun i => if h : i < m then s l[i] else 0
  have hs' : ∀ i (h : i < m), s' i = s l[i] := fun i h => by simp [s', h]
  let e : ∀ m', m' ≤ m → Fin m' ↪ Fin n := fun m' hm' =>
    ⟨fun i => l[i.val]'(by omega), fun i j hij => Fin.ext ((hl_nd.getElem_inj_iff).mp hij)⟩
  have lpre : ∀ m' ≤ m, LPle (fun i : Fin m' => s' i) k := by
    intro m' hm'
    have := hlp.comap (fun i => (hpos i).le) (e m' hm')
    have h2 : (fun i : Fin m' => s' i) = s ∘ (e m' hm') := by
      funext i; simp [s', e, show i.val < m by omega]; rfl
    rw [h2]; exact this
  have hbig : ∀ i < m, 1 / (k : ℝ) < s' i := by
    intro i hi; rw [hs' i hi]
    have : l[i] ∈ S := (hl_mem _).mp (List.getElem_mem hi)
    simpa [S] using this
  have hcard : m ≤ k * (k - 1) := by
    have hb := price_bound (fun i : Fin m => s' i) (M := ((k - 1 : ℕ) : ℝ)) (by positivity)
      (fun _ => 1) (fun _ => zero_le_one) (fun P hP => by
        have := card_lt_of_fits (k := k) (by omega) (fun i : Fin m => s' i)
          (fun i => hbig i i.2) P hP
        simp only [load, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
        exact_mod_cast this) (lpre m le_rfl)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb
    have : (m : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hb ⊢; linarith
    exact_mod_cast this
  have H : Hyp k m s' := {
    hk := hk,
    nonneg := fun i => by simp only [s']; split_ifs <;> [exact (hpos _).le; exact le_rfl],
    big := hbig,
    le1 := fun i hi => by rw [hs' i hi]; exact hle _,
    anti := fun i j hij hj => by
      rw [hs' i (by omega), hs' j hj]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have := List.pairwise_iff_getElem.mp hl_sorted i j (by omega) hj hlt
        simpa [cmp] using this,
    vol := by
      rw [lsum_range_eq, ← Fin.sum_univ_eq_sum_range]
      exact volume_le _ (fun i => by simp only [s']; split_ifs <;> [exact (hpos _).le; exact le_rfl])
        (lpre m le_rfl),
    lp := lpre,
    card := hcard
  }
  obtain ⟨g, hg⟩ := packed_to_fun (solve m s' H)
  refine ⟨fun x => if hx : x ∈ l then g (l.idxOf x) else 0, fun β => ?_⟩
  refine le_trans (le_of_eq ?_) (hg β)
  refine Finset.sum_bij' (fun x _ => l.idxOf x)
    (fun i hi => l[i]'(by simp only [Finset.mem_filter, Finset.mem_range] at hi; omega)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hxl : x ∈ l := (hl_mem x).mpr hx.1
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨List.idxOf_lt_length_iff.mpr hxl, ?_⟩
    have := hx.2; simp only [hxl, dite_true] at this; exact this
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hmem : l[i]'hi.1 ∈ l := List.getElem_mem _
    simp only [Finset.mem_filter]
    refine ⟨(hl_mem _).mp hmem, ?_⟩
    simp only [hmem, dite_true, hl_nd.idxOf_getElem]; exact hi.2
  · intro x hx; exact List.getElem_idxOf _
  · intro i hi; exact hl_nd.idxOf_getElem _ _
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hxl : x ∈ l := (hl_mem x).mpr hx.1
    rw [hs' _ (List.idxOf_lt_length_iff.mpr hxl), List.getElem_idxOf]

/-- **From an accepted comparison tree to MIRUP at ceiling `k`.** -/
theorem mirup_of_tree {k : ℕ} (hk : 2 ≤ k) {T : J} (hT : checkTree k T = true) {n : ℕ}
    (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s k) : Packs s (k + 1) :=
  mirup_of_sorted hk (fun _ _ H => checkTree_sound H hT) s hpos hle hlp

/-- **MIRUP at ceiling five.** -/
theorem mirup_le_five {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s 5) : Packs s 6 :=
  mirup_of_tree (k := 5) (by norm_num) tree5_accepted s hpos hle (by simpa using hlp)

end Mirup
