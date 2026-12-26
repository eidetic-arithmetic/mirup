import Mathlib
import Mirup.Pair.Check

/-!
# Soundness of the two-discard checker
-/

open Finset

namespace Mirup.Pair

/-! ## Componentwise order -/

lemma vle_iff : ∀ a b : List ℕ, vle a b = true ↔
    a.length = b.length ∧ ∀ i < a.length, a.getD i 0 ≤ b.getD i 0
  | [], [] => by simp [vle]
  | [], _ :: _ => by simp [vle]
  | _ :: _, [] => by simp [vle]
  | x :: xs, y :: ys => by
    rw [vle, Bool.and_eq_true, decide_eq_true_iff, vle_iff xs ys]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h2], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h1
      | succ i => simpa using h3 i (by simpa using hi)
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2 0 (by simp), by simpa using h1, fun i hi => ?_⟩
      simpa using h2 (i + 1) (by simpa using hi)

lemma vleI_iff : ∀ (a : List ℕ) (b : List ℤ), vleI a b = true ↔
    a.length = b.length ∧ ∀ i < a.length, ((a.getD i 0 : ℕ) : ℤ) ≤ b.getD i 0
  | [], [] => by simp [vleI]
  | [], _ :: _ => by simp [vleI]
  | _ :: _, [] => by simp [vleI]
  | x :: xs, y :: ys => by
    rw [vleI, Bool.and_eq_true, decide_eq_true_iff, vleI_iff xs ys]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h2], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h1
      | succ i => simpa using h3 i (by simpa using hi)
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2 0 (by simp), by simpa using h1, fun i hi => ?_⟩
      simpa using h2 (i + 1) (by simpa using hi)

lemma vle_refl (a : List ℕ) : vle a a = true := (vle_iff a a).2 ⟨rfl, fun _ _ => le_rfl⟩

lemma vle_trans {a b c : List ℕ} (h1 : vle a b = true) (h2 : vle b c = true) : vle a c = true := by
  rw [vle_iff] at *
  exact ⟨h1.1.trans h2.1, fun i hi => (h1.2 i hi).trans (h2.2 i (h1.1 ▸ hi))⟩

/-- A vector of the bad list. -/
def Good (v : List ℕ) : Prop :=
  v.length = 15 ∧ (∀ a b, a ≤ b → b < 15 → v.getD a 0 ≤ v.getD b 0) ∧ ∀ i, v.getD i 0 ≤ 8

/-- Membership in a domain. -/
def Mem (d : Dom) (v : List ℕ) : Prop := vle v d.U = true ∧ ∃ m ∈ d.M, vle m v = true

/-! ## Raising, escapes, minimization -/

lemma length_raise (m : List ℕ) (c val : ℕ) : (raise m c val).length = m.length := by
  simp [raise]

lemma getD_raise (m : List ℕ) (c val τ : ℕ) (hτ : τ < m.length) :
    (raise m c val).getD τ 0 = if c ≤ τ then max (m.getD τ 0) val else m.getD τ 0 := by
  simp [raise, List.getD_eq_getElem?_getD, hτ]

lemma raise_le {m v : List ℕ} (hv : Good v) (hm : vle m v = true) {c val : ℕ} (hc : c < 15)
    (hval : val ≤ v.getD c 0) : vle (raise m c val) v = true := by
  rw [vle_iff] at hm ⊢
  refine ⟨by rw [length_raise]; exact hm.1, fun τ hτ => ?_⟩
  rw [length_raise] at hτ
  rw [getD_raise m c val τ hτ]
  split_ifs with h
  · exact max_le (hm.2 τ hτ) (hval.trans (hv.2.1 c τ h (by rw [← hv.1, ← hm.1]; exact hτ)))
  · exact hm.2 τ hτ

lemma escapes_sound {U m v : List ℕ} {lim : List ℤ} (hv : Good v) (hvU : vle v U = true)
    (hlim : lim.length = 15) (hvl : vleI v lim = false) (hm : vle m v = true) :
    ∃ m' ∈ escapes U lim m, vle m' v = true := by
  unfold escapes
  split_ifs with hml
  · -- `m` lies below `lim`, but `v` does not: find the coordinate where `v` escapes
    have hvl' : ¬ (v.length = lim.length ∧ ∀ i < v.length, ((v.getD i 0 : ℕ) : ℤ) ≤ lim.getD i 0) := by
      rw [← vleI_iff]; simp [hvl]
    have hlen : v.length = lim.length := by rw [hv.1, hlim]
    push Not at hvl'
    obtain ⟨c, hc, hcv⟩ := hvl' hlen
    rw [vleI_iff] at hml
    rw [vle_iff] at hm hvU
    have hc15 : c < 15 := hv.1 ▸ hc
    have hmc : ((m.getD c 0 : ℕ) : ℤ) ≤ lim.getD c 0 := hml.2 c (by rw [hm.1]; exact hc)
    have hlim0 : 0 ≤ lim.getD c 0 := le_trans (by positivity) hmc
    have hU : lim.getD c 0 < (U.getD c 0 : ℤ) :=
      lt_of_lt_of_le hcv (by exact_mod_cast hvU.2 c hc)
    refine ⟨raise m c ((lim.getD c 0).toNat + 1), ?_, ?_⟩
    · rw [List.mem_filterMap]
      exact ⟨c, by rw [List.mem_range]; omega, by rw [if_pos hU]⟩
    · apply raise_le hv ((vle_iff m v).2 hm) hc15
      have : ((lim.getD c 0).toNat : ℤ) = lim.getD c 0 := Int.toNat_of_nonneg hlim0
      omega
  · exact ⟨m, List.mem_singleton_self _, hm⟩

/-- One step of `minimize`. -/
def minStep (acc : List (List ℕ)) (v : List ℕ) : List (List ℕ) :=
  if acc.any (fun a => vle a v) then acc else acc ++ [v]

lemma minimize_eq (z : List (List ℕ)) : minimize z = z.foldl minStep [] := rfl

lemma mem_foldl_minStep : ∀ (l acc : List (List ℕ)), ∀ a ∈ acc, a ∈ l.foldl minStep acc
  | [], _, _, h => h
  | v :: l, acc, a, h => by
    rw [List.foldl_cons]
    apply mem_foldl_minStep l
    unfold minStep; split_ifs
    · exact h
    · exact List.mem_append_left _ h

lemma minimize_sound_aux : ∀ (l acc : List (List ℕ)), ∀ x ∈ l,
    ∃ a ∈ l.foldl minStep acc, vle a x = true
  | [], _, _, h => by simp at h
  | v :: l, acc, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∃ a ∈ minStep acc x, vle a x = true := by
        unfold minStep; split_ifs with hany
        · simpa using hany
        · exact ⟨x, by simp, vle_refl x⟩
      obtain ⟨a, ha, hax⟩ := this
      exact ⟨a, mem_foldl_minStep l _ a ha, hax⟩
    · exact minimize_sound_aux l _ x h

lemma minimize_sound (z : List (List ℕ)) : ∀ x ∈ z, ∃ a ∈ minimize z, vle a x = true :=
  fun x hx => by rw [minimize_eq]; exact minimize_sound_aux z [] x hx

/-- **Removing a downset.** A good member of a domain outside the downset of `lim` stays a member. -/
lemma forbid_sound {d : Dom} {v : List ℕ} {lim : List ℤ} (hv : Good v) (hd : Mem d v)
    (hlim : lim.length = 15) (hvl : vleI v lim = false) : Mem (forbid d lim) v := by
  obtain ⟨hvU, m, hm, hmv⟩ := hd
  refine ⟨hvU, ?_⟩
  obtain ⟨m', hm', hm'v⟩ := escapes_sound hv hvU hlim hvl hmv
  have : m' ∈ (d.M.flatMap (escapes d.U lim)).mergeSort lexLe := by
    rw [List.mem_mergeSort, List.mem_flatMap]; exact ⟨m, hm, hm'⟩
  obtain ⟨a, ha, hav⟩ := minimize_sound _ m' this
  exact ⟨a, ha, vle_trans hav hm'v⟩

/-- **Restricting to a downset.** -/
lemma bound_sound {d : Dom} {v a : List ℕ} (hd : Mem d v) (hva : vle v a = true) :
    Mem (bound d a) v := by
  obtain ⟨hvU, m, hm, hmv⟩ := hd
  refine ⟨?_, m, List.mem_filter.mpr ⟨hm, vle_trans hmv hva⟩, hmv⟩
  show vle v (List.zipWith min d.U a) = true
  rw [vle_iff] at hvU hva ⊢
  refine ⟨by simp [List.length_zipWith, ← hvU.1, ← hva.1], fun i hi => ?_⟩
  have h1 : i < d.U.length := hvU.1 ▸ hi
  have h2 : i < a.length := hva.1 ▸ hi
  have e1 := hvU.2 i hi
  have e2 := hva.2 i hi
  have hz : (List.zipWith min d.U a).getD i 0 = min (d.U.getD i 0) (a.getD i 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, h1, h2]
  rw [hz]
  exact le_min e1 e2

/-! ## The invariant -/

variable {N : ℕ} (V : Fin N → List ℕ)

/-- Hypotheses on a bad list: good vectors, no two of which fit together. -/
structure Bad : Prop where
  good : ∀ j, Good (V j)
  nofit : ∀ j j', j ≠ j' → ∃ τ < 15, τ + 1 < (V j).getD τ 0 + (V j').getD τ 0

/-- The assertion of a node: distinct reserved members in the reserved domains, every other
member in the free domain. -/
def Inv (st : Dom × List Dom) (gs : List (Fin N)) : Prop :=
  gs.Nodup ∧ st.2.length = gs.length ∧
  (∀ i (h1 : i < st.2.length) (h2 : i < gs.length), Mem st.2[i] (V gs[i])) ∧
  ∀ j, j ∉ gs → Mem st.1 (V j)

variable {V}

lemma length_of_mem {d : Dom} {v : List ℕ} (hv : Good v) (h : Mem d v) : d.U.length = 15 := by
  have := ((vle_iff _ _).1 h.1).1; rw [← this, hv.1]

lemma length_comp (U : List ℕ) : (comp U).length = U.length := by simp [comp]

lemma getD_comp (U : List ℕ) (τ : ℕ) (h : τ < U.length) :
    (comp U).getD τ 0 = ((τ + 1 : ℕ) : ℤ) - (U.getD τ 0 : ℤ) := by
  simp [comp, List.getD_eq_getElem?_getD, h]

/-- A member outside the reserved index cannot lie below the complement of its domain. -/
lemma vleI_comp_false (hB : Bad V) {d : Dom} {j j' : Fin N} (hjj : j ≠ j') (hd : Mem d (V j')) :
    vleI (V j) (comp d.U) = false := by
  by_contra hc
  rw [Bool.not_eq_false, vleI_iff] at hc
  obtain ⟨τ, hτ, hlt⟩ := hB.nofit j j' hjj
  have hlen := length_of_mem (hB.good j') hd
  have h1 := hc.2 τ (by rw [(hB.good j).1]; exact hτ)
  rw [getD_comp _ _ (by omega)] at h1
  have h2 := ((vle_iff _ _).1 hd.1).2 τ (by rw [(hB.good j').1]; exact hτ)
  push_cast at h1
  omega

lemma pruneStep_inv (hB : Bad V) {st : Dom × List Dom} {gs : List (Fin N)} (h : Inv V st gs)
    (i : ℕ) : Inv V (pruneStep st i) gs := by
  obtain ⟨hnd, hlen, hres, hfree⟩ := h
  unfold pruneStep
  cases hi : st.2[i]? with
  | none => exact ⟨hnd, hlen, hres, hfree⟩
  | some di =>
    have hil : i < st.2.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    have hdi : st.2[i] = di := by rw [List.getElem?_eq_getElem hil] at hi; exact Option.some.inj hi
    have hig : i < gs.length := hlen ▸ hil
    have hmem : Mem di (V gs[i]) := hdi ▸ hres i hil hig
    have hU := length_of_mem (hB.good _) hmem
    have hcl : (comp di.U).length = 15 := by rw [length_comp, hU]
    refine ⟨hnd, by simp [hlen], fun b h1 h2 => ?_, fun j hj => ?_⟩
    · simp only [List.getElem_mapIdx]
      split_ifs with hb
      · subst hb; exact hres b (by simpa using h1) h2
      · have hne : gs[b] ≠ gs[i] := fun he => hb ((hnd.getElem_inj_iff).1 he)
        exact forbid_sound (hB.good _) (hres b (by simpa using h1) h2) hcl
          (vleI_comp_false hB hne hmem)
    · have hne : j ≠ gs[i] := fun he => hj (he ▸ List.getElem_mem hig)
      exact forbid_sound (hB.good _) (hfree j hj) hcl (vleI_comp_false hB hne hmem)

lemma foldl_inv {α β : Type*} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hf l (f a b) (hf a b h)

lemma prune_inv (hB : Bad V) {st : Dom × List Dom} {gs : List (Fin N)} (h : Inv V st gs) :
    Inv V (prune st) gs :=
  foldl_inv (fun s => Inv V s gs) pruneStep (fun s i hs => pruneStep_inv hB hs i) _ _ h

/-! ## Price leaves -/

lemma sum_zipWith_mul : ∀ (p m : List ℕ), p.length = m.length →
    (List.zipWith (· * ·) p m).sum = ∑ τ ∈ range p.length, p.getD τ 0 * m.getD τ 0
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: p, b :: m, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', sum_zipWith_mul p m (by simpa using h)]
    simp [add_comm]

lemma dot_eq {p m : List ℕ} (hp : p.length = 15) (hm : m.length = 15) :
    dot p m = ∑ τ ∈ range 15, p.getD τ 0 * m.getD τ 0 := by
  unfold dot; rw [sum_zipWith_mul p m (by rw [hp, hm]), hp]

lemma dot_mono {p m v : List ℕ} (hp : p.length = 15) (hv : v.length = 15)
    (hmv : vle m v = true) : dot p m ≤ dot p v := by
  rw [vle_iff] at hmv
  rw [dot_eq hp (hmv.1.trans hv), dot_eq hp hv]
  apply Finset.sum_le_sum; intro τ hτ
  exact Nat.mul_le_mul_left _ (hmv.2 τ (by rw [hmv.1, hv]; simpa using hτ))

lemma foldl_min_le (f : List ℕ → ℕ) : ∀ (l : List (List ℕ)) (acc : ℕ),
    l.foldl (fun a m => min a (f m)) acc ≤ acc ∧
    ∀ x ∈ l, l.foldl (fun a m => min a (f m)) acc ≤ f x
  | [], acc => by simp
  | y :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_min_le f l (min acc (f y))
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

lemma low_le {p : List ℕ} {d : Dom} {v : List ℕ} (hp : p.length = 15) (hv : Good v)
    (h : Mem d v) : low p d ≤ dot p v := by
  obtain ⟨-, m, hm, hmv⟩ := h
  exact ((foldl_min_le (dot p) d.M _).2 m hm).trans (dot_mono hp hv.1 hmv)

lemma sum_map_le_of_index {α β : Type*} (F : α → ℝ) (G : β → ℝ) :
    ∀ (l1 : List β) (l2 : List α), l1.length = l2.length →
    (∀ i (h1 : i < l1.length) (h2 : i < l2.length), F l2[i] ≤ G l1[i]) →
    (l2.map F).sum ≤ (l1.map G).sum
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: l1, a :: l2, hl, hi => by
    simp only [List.map_cons, List.sum_cons]
    have h0 := hi 0 (by simp) (by simp)
    rw [List.getElem_cons_zero, List.getElem_cons_zero] at h0
    exact add_le_add h0
      (sum_map_le_of_index F G l1 l2 (by simpa using hl)
        (fun i h1 h2 => by
          have := hi (i + 1) (by simpa using h1) (by simpa using h2)
          rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this))

lemma natsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-- **Price leaves.** No bad list satisfies the assertion of an accepted price leaf. -/
theorem leaf_sound (hB : Bad V) (y : Fin N → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hmass : (3 : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ < 15, ∑ j, y j * ((V j).getD τ 0 : ℝ) ≤ (τ : ℝ) + 1)
    {st : Dom × List Dom} {gs : List (Fin N)} (hI : Inv V st gs) {p : List ℕ}
    (hp : p.length = 15) (hleaf : leafOK st p = true) : False := by
  classical
  obtain ⟨hnd, hlen, hres, hfree⟩ := hI
  unfold leafOK at hleaf
  set h : ℕ := min (10 ^ 8) (low p st.1) with hh
  have hcost := of_decide_eq_true hleaf
  set D : Fin N → ℝ := fun j => (dot p (V j) : ℝ) with hD
  -- (1) the budgets bound the total price
  have h1 : ∑ j, y j * D j ≤ (dot p budget : ℝ) := by
    have hb : budget.length = 15 := by simp [budget]
    have hbudget : ∀ τ ∈ range 15, budget.getD τ 0 = τ + 1 := by
      intro τ hτ; simp [budget, List.getD_eq_getElem?_getD, Finset.mem_range.mp hτ]
    calc ∑ j, y j * D j
        = ∑ τ ∈ range 15, (p.getD τ 0 : ℝ) * ∑ j, y j * ((V j).getD τ 0 : ℝ) := by
          simp only [hD, dot_eq hp (hB.good _).1]
          push_cast
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ τ ∈ range 15, (p.getD τ 0 : ℝ) * ((τ : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro τ hτ
          exact mul_le_mul_of_nonneg_left (hbud τ (Finset.mem_range.mp hτ)) (Nat.cast_nonneg _)
      _ = (dot p budget : ℝ) := by
          rw [dot_eq hp hb]; push_cast
          exact Finset.sum_congr rfl fun τ hτ => by rw [hbudget τ hτ]; push_cast; ring
  -- (2) free members cost at least `h`
  have h2 : ∀ j, j ∉ gs → (h : ℝ) ≤ D j := fun j hj => by
    have := low_le hp (hB.good j) (hfree j hj)
    simp only [hD]; exact_mod_cast (min_le_right _ _).trans this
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
  have htot : (h : ℝ) * ∑ j, y j ≤ (dot p budget : ℝ) + ((st.2.map fun d => h - low p d).sum : ℝ) := by
    have : (h : ℝ) * ∑ j, y j = ∑ j, y j * D j + ∑ j, y j * ((h : ℝ) - D j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hcostR : (dot p budget : ℝ) + ((st.2.map fun d => h - low p d).sum : ℝ) < 3 * (h : ℝ) := by
    exact_mod_cast hcost
  have hpos : (0 : ℝ) < h := by
    have : (0 : ℝ) ≤ (dot p budget : ℝ) + ((st.2.map fun d => h - low p d).sum : ℝ) := by positivity
    linarith
  nlinarith

/-! ## Splits and the whole tree -/

lemma vleI_ofNat : ∀ (v a : List ℕ), vleI v (a.map Int.ofNat) = vle v a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [vleI, vle, List.map_cons, vleI_ofNat xs ys]
    congr 1
    simp [Int.ofNat_le]

lemma okVec_length {a : List ℕ} (h : okVec a = true) : a.length = 15 := by
  unfold okVec at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem check_sound (hB : Bad V) (y : Fin N → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hmass : (3 : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ < 15, ∑ j, y j * ((V j).getD τ 0 : ℝ) ≤ (τ : ℝ) + 1) :
    ∀ (t : PT) (st : Dom × List Dom) (gs : List (Fin N)), Inv V st gs → check st t = true → False := by
  intro t
  induction t with
  | X =>
    intro st gs hI hc
    obtain ⟨hnd, hlen, hres, hfree⟩ := prune_inv hB hI
    simp only [check, List.any_eq_true] at hc
    obtain ⟨d, hd, hemp⟩ := hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨-, m, hm, -⟩ := hres i hi (hlen ▸ hi)
    rw [List.isEmpty_iff] at hemp
    rw [hemp] at hm; simp at hm
  | L p =>
    intro st gs hI hc
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    exact leaf_sound hB y hy0 hy1 hmass hbud (prune_inv hB hI) hc.1 hc.2
  | S k a yes no ihy ihn =>
    intro st gs hI hc
    have hI' := prune_inv hB hI
    obtain ⟨hnd, hlen, hres, hfree⟩ := hI'
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hok, hk⟩, hbr⟩ := hc
    have ha := okVec_length hok
    have hlim : (a.map Int.ofNat).length = 15 := by simp [ha]
    set s := prune st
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
          (by rw [vleI_ofNat]; simpa using hex j hj)
        exact this
    · have hk1 : k - 1 < s.2.length := by omega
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
          exact forbid_sound (hB.good _) hmem hlim (by rw [vleI_ofNat]; simpa using hva)
        · exact hres i (by simpa using h1) h2

end Mirup.Pair
