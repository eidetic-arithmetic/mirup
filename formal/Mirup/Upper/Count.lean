import Mirup.Upper.Tree

/-!
# Counting starts, ends and durations in a slot tree
-/

open Finset

namespace Mirup.Upper

/-- Starts before `x`. -/
def AS (L : ℕ → ℕ) (h z C base a x : ℕ) : ℕ := (sl L h z C base a).countP (fun q => q.1 < x)

/-- Ends before `x`. -/
def ES (L : ℕ → ℕ) (h z C base a x : ℕ) : ℕ :=
  (sl L h z C base a).countP (fun q => q.1 + q.2 < x)

/-- Duration labels shorter than `x`. -/
def DS (L : ℕ → ℕ) (h z C base x : ℕ) : ℕ := (du L h z C base).countP (fun q => q < x)

/-- Sum of the parameters in the first `i` child subtrees. -/
def Kc (h z C i : ℕ) : ℕ := ∑ m ∈ range i, kk h ((z + m) % 6) (par (h + 1) z C m)

lemma Kc_succ (h z C i : ℕ) :
    Kc h z C (i + 1) = Kc h z C i + kk h ((z + i) % 6) (par (h + 1) z C i) :=
  Finset.sum_range_succ _ _

lemma kk_eq (h z C : ℕ) : kk (h + 1) z C = C + Kc h z C (6 * C) := by rw [kk, Kc]

lemma Kc_mono (h z C : ℕ) {i j : ℕ} (hij : i ≤ j) : Kc h z C i ≤ Kc h z C j :=
  Finset.sum_le_sum_of_subset (range_subset_range.2 hij)

lemma countP_sum' {α ι : Type*} (p : α → Prop) [DecidablePred p] (s : Finset ι)
    (f : ι → Multiset α) : (∑ i ∈ s, f i).countP p = ∑ i ∈ s, (f i).countP p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.countP_add, ih]

lemma sum_split {b i : ℕ} (g G : ℕ → ℕ) (hi : i < b) (h1 : ∀ m < i, g m = G m)
    (h2 : ∀ m, i < m → m < b → g m = 0) : ∑ m ∈ range b, g m = ∑ m ∈ range i, G m + g i := by
  have h3 : range b = range (i + 1) ∪ Ico (i + 1) b := by ext; simp; omega
  rw [h3, Finset.sum_union, Finset.sum_range_succ, Finset.sum_eq_zero (s := Ico (i + 1) b), add_zero,
    Finset.sum_congr rfl fun m hm => h1 m (mem_range.1 hm)]
  · intro m hm; simp at hm; exact h2 m (by omega) hm.2
  · rw [Finset.disjoint_left]; intro m; simp; omega

lemma own_count {α : Type*} (p : α → Prop) [DecidablePred p] (f : ℕ → α) {b j : ℕ} (hj : j ≤ b)
    (h : ∀ m < b, (p (f m) ↔ m < j)) : ((Multiset.range b).map f).countP p = j := by
  rw [Multiset.countP_map, Multiset.filter_congr (q := fun m => m < j)
    (fun m hm => h m (Multiset.mem_range.1 hm))]
  have : (Multiset.range b).filter (fun m => m < j) = ((range b).filter (fun m => m < j)).val := rfl
  rw [this, Finset.card_val]
  have : (range b).filter (fun m => m < j) = range j := by ext; simp; omega
  rw [this, card_range]

lemma countP_replicate' {α : Type*} (p : α → Prop) [DecidablePred p] (n : ℕ) (a : α) :
    (Multiset.replicate n a).countP p = if p a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.countP_cons, ih]; split_ifs <;> rfl

lemma card_sl (L : ℕ → ℕ) (h z C base a : ℕ) : (sl L h z C base a).card = 6 * kk h z C := by
  induction h generalizing z C base a with
  | zero => simp [sl, kk]
  | succ h ih =>
    rw [sl, Multiset.card_add, Multiset.card_sum, kk]
    simp only [ih, Multiset.card_map, Multiset.card_range, ← Finset.mul_sum]
    ring

lemma card_du (L : ℕ → ℕ) (h z C base : ℕ) : (du L h z C base).card = kk h z C := by
  induction h generalizing z C base with
  | zero => simp [du, kk]
  | succ h ih =>
    rw [du, Multiset.card_add, Multiset.card_sum, kk]
    simp only [ih, Multiset.card_replicate]

/-- Every duration label serves six slots. -/
lemma map_snd_sl (L : ℕ → ℕ) (h z C base a : ℕ) :
    (sl L h z C base a).map Prod.snd = 6 • du L h z C base := by
  induction h generalizing z C base a with
  | zero => simp [sl, du]
  | succ h ih =>
    have hs : (∑ i ∈ range (6 * C), sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map Prod.snd
        = ∑ i ∈ range (6 * C), (sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map Prod.snd :=
      map_sum (Multiset.mapAddMonoidHom Prod.snd) _ _
    rw [sl, du, Multiset.map_add, hs, smul_add, Finset.smul_sum]
    simp only [ih, Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.card_range,
      Multiset.nsmul_replicate]

section

variable {L : ℕ → ℕ} {β : ℕ} (hL : Grow L β)
include hL

omit hL in
lemma st_window {h z C base a i : ℕ} (hC : 0 < C) (hi : i < 6 * C) :
    a ≤ st L h z C base a i ∧
      st L h z C base a i + len L (h + 1) z C base ≤ a + wd L (h + 1) z C base := by
  have h1 := st_lt (L := L) h z C base a hi
  have h2 := st_last (L := L) h z C base a hC
  exact ⟨by unfold st; omega, by omega⟩

lemma mem_sl {h z C base a : ℕ} (hb : Bd β h C) {q : ℕ × ℕ} (hq : q ∈ sl L h z C base a) :
    a ≤ q.1 ∧ q.1 + q.2 ≤ a + wd L h z C base := by
  induction h generalizing z C base a with
  | zero => simp [sl] at hq
  | succ h ih =>
    rw [sl, Multiset.mem_add, Multiset.mem_map, Multiset.mem_sum] at hq
    rcases hq with ⟨i, hi, rfl⟩ | ⟨i, hi, hq⟩
    · exact st_window (L := L) hb.1 (Multiset.mem_range.1 hi)
    · rw [mem_range] at hi
      have h1 := ih (hb.child hi) hq
      have h2 := st_window (L := L) (z := z) (h := h) (base := base) (a := a) hb.1 hi
      have h3 := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
      have h4 := st_lt_ca (L := L) h z C base a i
      unfold cw at h3
      omega

lemma AS_low {h z C base a x : ℕ} (hb : Bd β h C) (hx : x ≤ a) : AS L h z C base a x = 0 := by
  rw [AS, Multiset.countP_eq_zero]
  intro q hq; have := mem_sl hL hb hq; omega

lemma ES_low {h z C base a x : ℕ} (hb : Bd β h C) (hx : x ≤ a) : ES L h z C base a x = 0 := by
  rw [ES, Multiset.countP_eq_zero]
  intro q hq; have := mem_sl hL hb hq; omega

lemma AS_high {h z C base a x : ℕ} (hb : Bd β h C) (hx : a + wd L h z C base < x) :
    AS L h z C base a x = 6 * kk h z C := by
  rw [AS, ← card_sl L h z C base a, Multiset.countP_eq_card]
  intro q hq; have := mem_sl hL hb hq; omega

lemma ES_high {h z C base a x : ℕ} (hb : Bd β h C) (hx : a + wd L h z C base < x) :
    ES L h z C base a x = 6 * kk h z C := by
  rw [ES, ← card_sl L h z C base a, Multiset.countP_eq_card]
  intro q hq; have := mem_sl hL hb hq; omega

omit hL in
lemma AS_succ (h z C base a x : ℕ) : AS L (h + 1) z C base a x
    = ((Multiset.range (6 * C)).map (fun i => (st L h z C base a i, len L (h + 1) z C base))).countP
        (fun q => q.1 < x)
      + ∑ i ∈ range (6 * C), AS L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
          (ca L h z C base a i) x := by
  rw [AS, sl, Multiset.countP_add, countP_sum']; rfl

omit hL in
lemma ES_succ (h z C base a x : ℕ) : ES L (h + 1) z C base a x
    = ((Multiset.range (6 * C)).map (fun i => (st L h z C base a i, len L (h + 1) z C base))).countP
        (fun q => q.1 + q.2 < x)
      + ∑ i ∈ range (6 * C), ES L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
          (ca L h z C base a i) x := by
  rw [ES, sl, Multiset.countP_add, countP_sum']; rfl

/-- Child `m` ends before slot `i > m` starts. -/
lemma child_before {h z C base a m i : ℕ} (hb : Bd β (h + 1) C) (hm : m < 6 * C) (hmi : m < i) :
    ca L h z C base a m + cw L h z C base m < st L h z C base a i := by
  have h1 := ca_add_lt hL (z := z) (base := base) (a := a) hb hm
  have h2 := st_lt (L := L) h z C base a hmi
  omega

/-- Counts at a point of the closed child window, or just right of it. -/
lemma AS_child {h z C base a i x : ℕ} (hb : Bd β (h + 1) C) (hi : i < 6 * C)
    (hx : ca L h z C base a i ≤ x) (hx' : x ≤ ca L h z C base a i + cw L h z C base i + 1) :
    AS L (h + 1) z C base a x = (i + 1) + 6 * Kc h z C i
      + AS L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i) x := by
  have hc := st_lt_ca (L := L) h z C base a i
  have hd := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
  rw [AS_succ, own_count (j := i + 1) _ _ (by omega), sum_split _
    (fun m => 6 * kk h ((z + m) % 6) (par (h + 1) z C m)) hi, ← Finset.mul_sum, Kc]
  · ring
  · intro m hm
    exact AS_high hL (hb.child (by omega)) (by
      have := child_before hL (z := z) (base := base) (a := a) hb (m := m) (by omega) hm
      unfold cw at this; omega)
  · intro m hm hm'
    apply AS_low hL (hb.child hm')
    have h1 := st_lt (L := L) h z C base a hm
    have h2 := st_lt_ca (L := L) h z C base a m
    omega
  · intro m hm
    constructor
    · intro h1
      by_contra h2
      have := st_lt (L := L) h z C base a (show i < m by omega)
      simp only at h1; omega
    · intro h1
      have := st_mono (L := L) h z C base a (show m ≤ i by omega)
      simp only; omega

lemma ES_child {h z C base a i x : ℕ} (hb : Bd β (h + 1) C) (hi : i < 6 * C)
    (hx : ca L h z C base a i ≤ x) (hx' : x ≤ ca L h z C base a i + cw L h z C base i + 1) :
    ES L (h + 1) z C base a x = i + 6 * Kc h z C i
      + ES L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i) x := by
  have hc := st_lt_ca (L := L) h z C base a i
  have hd := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
  rw [ES_succ, own_count (j := i) _ _ (by omega), sum_split _
    (fun m => 6 * kk h ((z + m) % 6) (par (h + 1) z C m)) hi, ← Finset.mul_sum, Kc, add_assoc]
  · intro m hm
    exact ES_high hL (hb.child (by omega)) (by
      have := child_before hL (z := z) (base := base) (a := a) hb (m := m) (by omega) hm
      unfold cw at this; omega)
  · intro m hm hm'
    apply ES_low hL (hb.child hm')
    have h1 := st_lt (L := L) h z C base a hm
    have h2 := st_lt_ca (L := L) h z C base a m
    omega
  · intro m hm
    constructor
    · intro h1
      by_contra h2
      have := st_mono (L := L) h z C base a (show i ≤ m by omega)
      simp only at h1; omega
    · intro h1
      have := st_lt (L := L) h z C base a h1
      simp only; omega

/-- Starts before slot `i`. -/
lemma AS_st {h z C base a i : ℕ} (hb : Bd β (h + 1) C) (hi : i ≤ 6 * C) :
    AS L (h + 1) z C base a (st L h z C base a i) = i + 6 * Kc h z C i := by
  rw [AS_succ, own_count (j := i) _ _ hi]
  · congr 1
    rw [Kc, Finset.mul_sum, ← Finset.sum_subset (range_subset_range.2 hi)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      apply AS_high hL (hb.child (by omega))
      have := child_before hL (z := z) (base := base) (a := a) hb (m := m) (by omega) hm
      unfold cw at this; omega
    · intro m hm hm'
      simp only [mem_range] at hm hm'
      apply AS_low hL (hb.child hm)
      have h1 := st_mono (L := L) h z C base a (show i ≤ m by omega)
      have h2 := st_lt_ca (L := L) h z C base a m
      omega
  · intro m hm
    constructor
    · intro h1
      by_contra h2
      have := st_mono (L := L) h z C base a (show i ≤ m by omega)
      simp only at h1; omega
    · intro h1
      have := st_lt (L := L) h z C base a h1
      simp only; omega

lemma mem_du {h z C base : ℕ} (hb : Bd β h C) {x : ℕ} (hx : x ∈ du L h z C base) :
    L base ≤ x ∧ x ≤ L (base + nn h z C - 1) := by
  have hmono : StrictMono L := hL.strictMono (hb.1.trans_le hb.le)
  induction h generalizing z C base with
  | zero => simp [du] at hx
  | succ h ih =>
    have hn := nn_pos h z C
    rw [du, Multiset.mem_add, Multiset.mem_sum] at hx
    rcases hx with hx | ⟨i, hi, hx⟩
    · rw [Multiset.eq_of_mem_replicate hx, len]
      exact ⟨hmono.monotone (by omega), le_rfl⟩
    · rw [mem_range] at hi
      have h1 := ih (hb.child hi) hx
      have h2 := cbase_mono h z C base (Nat.zero_le i)
      have h3 := cbase_mono h z C base (show i + 1 ≤ 6 * C by omega)
      have h4 := cbase_last h z C base
      rw [cbase_succ] at h3
      have h5 : cbase h z C base 0 = base := by simp [cbase]
      exact ⟨(hmono.monotone (by omega)).trans h1.1, h1.2.trans (hmono.monotone (by omega))⟩

omit hL in
lemma DS_succ (h z C base x : ℕ) : DS L (h + 1) z C base x
    = (if len L (h + 1) z C base < x then C else 0)
      + ∑ i ∈ range (6 * C), DS L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) x := by
  rw [DS, du, Multiset.countP_add, countP_sum', countP_replicate']; rfl

omit hL in
lemma DS_le (h z C base x : ℕ) : DS L h z C base x ≤ kk h z C := by
  rw [← card_du L h z C base]; exact Multiset.countP_le_card _ _

omit hL in
/-- Durations shorter than the slots of `v`. -/
lemma DS_len (h z C base : ℕ) :
    DS L (h + 1) z C base (len L (h + 1) z C base) + C ≤ kk (h + 1) z C := by
  rw [DS_succ, kk, ite_eq_right (lt_irrefl _), zero_add, add_comm]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => DS_le _ _ _ _ _) _

/-- Durations no longer than the slots of child `i` lie in the first `i + 1` children. -/
lemma DS_child {h z C base i x : ℕ} (hb : Bd β (h + 1 + 1) C) (hi : i < 6 * C)
    (hx : x ≤ len L (h + 1) ((z + i) % 6) (par (h + 1 + 1) z C i) (cbase (h + 1) z C base i)) :
    DS L (h + 1 + 1) z C base x ≤ Kc (h + 1) z C i
      + DS L (h + 1) ((z + i) % 6) (par (h + 1 + 1) z C i) (cbase (h + 1) z C base i) x := by
  have hmono : StrictMono L := hL.strictMono (hb.1.trans_le hb.le)
  have hs := cbase_succ (h + 1) z C base i
  have hlast := cbase_last (h + 1) z C base
  have hle := cbase_mono (h + 1) z C base (show i + 1 ≤ 6 * C by omega)
  have hn := nn_pos h ((z + i) % 6) (par (h + 1 + 1) z C i)
  unfold len at hx
  rw [DS_succ, ite_eq_right, zero_add, ← Finset.sum_subset (range_subset_range.2 (show i + 1 ≤ 6 * C by omega)),
    Finset.sum_range_succ]
  · exact Nat.add_le_add_right (Finset.sum_le_sum fun m _ => DS_le _ _ _ _ _) _
  · intro m hm hm'
    simp only [mem_range] at hm hm'
    rw [DS, Multiset.countP_eq_zero]
    intro q hq
    have h1 := (mem_du hL (hb.child hm) hq).1
    have h2 := cbase_mono (h + 1) z C base (show i + 1 ≤ m by omega)
    have h3 : L (cbase (h + 1) z C base i + nn (h + 1) ((z + i) % 6) (par (h + 1 + 1) z C i) - 1)
        ≤ L (cbase (h + 1) z C base m) := hmono.monotone (by omega)
    omega
  · have h3 : L (cbase (h + 1) z C base i + nn (h + 1) ((z + i) % 6) (par (h + 1 + 1) z C i) - 1)
        ≤ L (base + nn (h + 1 + 1) z C - 1) := hmono.monotone (by omega)
    unfold len; omega

end

end Mirup.Upper
