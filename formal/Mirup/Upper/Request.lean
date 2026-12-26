import Mirup.Upper.Count
import Mirup.Upper.Enum

/-!
# Requests: every sixth slot of each node
-/

open Finset

namespace Mirup.Upper

/-- The slots with index `5, 11, 17, …` of every node. -/
def rq (L : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Multiset (ℕ × ℕ)
  | 0, _, _, _, _ => 0
  | h + 1, z, C, base, a =>
    (Multiset.range C).map (fun i => (st L h z C base a (6 * i + 5), len L (h + 1) z C base))
    + ∑ i ∈ range (6 * C),
        rq L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i)

/-- Requested starts before `x`. -/
def RS (L : ℕ → ℕ) (h z C base a x : ℕ) : ℕ := (rq L h z C base a).countP (fun q => q.1 < x)

/-- Requested ends before `x`. -/
def RE (L : ℕ → ℕ) (h z C base a x : ℕ) : ℕ :=
  (rq L h z C base a).countP (fun q => q.1 + q.2 < x)

lemma map_snd_rq (L : ℕ → ℕ) (h z C base a : ℕ) :
    (rq L h z C base a).map Prod.snd = du L h z C base := by
  induction h generalizing z C base a with
  | zero => simp [rq, du]
  | succ h ih =>
    have hs : (∑ i ∈ range (6 * C), rq L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map Prod.snd
        = ∑ i ∈ range (6 * C), (rq L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map Prod.snd :=
      map_sum (Multiset.mapAddMonoidHom Prod.snd) _ _
    rw [rq, du, Multiset.map_add, hs]
    simp only [ih, Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.card_range]

lemma card_rq (L : ℕ → ℕ) (h z C base a : ℕ) : (rq L h z C base a).card = kk h z C := by
  rw [← card_du L h z C base, ← map_snd_rq L h z C base a, Multiset.card_map]

/-- A monotone predicate on own slots cuts off an initial segment. -/
lemma own_seg (f : ℕ → ℕ) (hf : Monotone f) (n x : ℕ) :
    ∃ j ≤ n, ∀ m < n, (f m < x ↔ m < j) := by
  have H : Enum ((Multiset.range n).map f) n f := ⟨fun i j hij _ => hf hij, rfl⟩
  refine ⟨((Multiset.range n).map f).countP (· < x), ?_, fun m hm => H.lt_iff hm x⟩
  simpa using Multiset.countP_le_card (· < x) ((Multiset.range n).map f)

lemma own_sixth {α : Type*} (p : α → Prop) [DecidablePred p] (f : ℕ → α) {C j : ℕ}
    (hj : j ≤ 6 * C) (h : ∀ m < 6 * C, (p (f m) ↔ m < j)) :
    ((Multiset.range C).map fun i => f (6 * i + 5)).countP p = j / 6 := by
  rw [countP_range_map]
  have h1 := card_sixth C j 5 (by norm_num) hj
  rw [Nat.add_sub_cancel] at h1
  rw [← h1]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [mem_range] at hi
  exact h _ (by omega)

/-- **Starts.** Every prefix has at least six original starts per request. -/
lemma RS_le (L : ℕ → ℕ) (h z C base a x : ℕ) :
    6 * RS L h z C base a x ≤ AS L h z C base a x := by
  induction h generalizing z C base a with
  | zero => simp [RS, rq]
  | succ h ih =>
    obtain ⟨j, hj, hseg⟩ := own_seg (st L h z C base a) (fun _ _ => st_mono h z C base a) (6 * C) x
    rw [AS_succ, RS, rq, Multiset.countP_add, countP_sum', own_count (j := j) _ _ hj hseg,
      own_sixth (fun q : ℕ × ℕ => q.1 < x) (fun i => (st L h z C base a i, len L (h + 1) z C base))
        hj hseg, mul_add, Finset.mul_sum]
    exact Nat.add_le_add (by omega) (Finset.sum_le_sum fun i _ => ih _ _ _ _)

lemma sum_one_off {n D : ℕ} (F G : ℕ → ℕ) (h : ∀ m < n, F m ≤ G m + D)
    (h1 : ∀ i < n, ∀ m < n, G i < F i → G m < F m → i = m) :
    ∑ m ∈ range n, F m ≤ ∑ m ∈ range n, G m + D := by
  by_cases hex : ∃ i < n, G i < F i
  · obtain ⟨i, hi, hGF⟩ := hex
    have hr : range n = insert i ((range n).erase i) := (Finset.insert_erase (mem_range.2 hi)).symm
    rw [hr, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _)]
    have h2 : ∑ m ∈ (range n).erase i, F m ≤ ∑ m ∈ (range n).erase i, G m := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_erase, mem_range] at hm
      by_contra hc
      exact hm.1 (h1 i hi m hm.2 hGF (not_le.1 hc)).symm
    have := h i hi
    omega
  · push Not at hex
    exact (Finset.sum_le_sum fun m hm => hex m (mem_range.1 hm)).trans (Nat.le_add_right _ _)

section

variable {L : ℕ → ℕ} {β : ℕ} (hL : Grow L β)
include hL

lemma RE_high {h z C base a x : ℕ} (hb : Bd β h C) (hx : a + wd L h z C base < x) :
    ES L h z C base a x = 6 * RE L h z C base a x := by
  rw [ES_high hL hb hx, RE, ← card_rq L h z C base a, eq_comm]
  congr 1
  rw [Multiset.countP_eq_card]
  -- requested slots are slots
  have key : ∀ (h z C base a : ℕ), Bd β h C → ∀ q ∈ rq L h z C base a, q ∈ sl L h z C base a := by
    intro h
    induction h with
    | zero => intro z C base a _ q hq; simp [rq] at hq
    | succ h ih =>
      intro z C base a hb q hq
      rw [rq, Multiset.mem_add, Multiset.mem_map, Multiset.mem_sum] at hq
      rw [sl, Multiset.mem_add, Multiset.mem_map, Multiset.mem_sum]
      rcases hq with ⟨i, hi, rfl⟩ | ⟨i, hi, hq⟩
      · rw [Multiset.mem_range] at hi
        exact Or.inl ⟨6 * i + 5, Multiset.mem_range.2 (by omega), rfl⟩
      · exact Or.inr ⟨i, hi, ih _ _ _ _ (hb.child (mem_range.1 hi)) q hq⟩
  intro q hq
  have := mem_sl hL hb (key _ _ _ _ _ hb q hq)
  omega

/-- **Ends.** A prefix of the original ends has at most `5 h` more ends than six per request. -/
lemma ES_le (h : ℕ) : ∀ {z C base a x : ℕ}, Bd β h C →
    ES L h z C base a x ≤ 6 * RE L h z C base a x + 5 * h := by
  induction h with
  | zero => intro z C base a x _; simp [ES, sl]
  | succ h ih =>
    intro z C base a x hb
    obtain ⟨j, hj, hseg⟩ := own_seg
      (fun i => st L h z C base a i + len L (h + 1) z C base)
      (fun _ _ hij => Nat.add_le_add_right (st_mono h z C base a hij) _) (6 * C) x
    rw [ES_succ, RE, rq, Multiset.countP_add, countP_sum', own_count (j := j) _ _ hj hseg,
      own_sixth (fun q : ℕ × ℕ => q.1 + q.2 < x)
        (fun i => (st L h z C base a i, len L (h + 1) z C base)) hj hseg, mul_add, Finset.mul_sum]
    have h1 := sum_one_off (n := 6 * C) (D := 5 * h)
      (fun i => ES L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i) x)
      (fun i => 6 * RE L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i) x) (fun i hi => ih (hb.child hi)) ?_
    · simp only [RE] at h1 ⊢; omega
    · -- at most one child window straddles the cut
      have str : ∀ i < 6 * C, 6 * RE L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
          (ca L h z C base a i) x < ES L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
          (ca L h z C base a i) x →
          ca L h z C base a i < x ∧ x ≤ ca L h z C base a i + cw L h z C base i := by
        intro i hi hlt
        constructor
        · by_contra hc
          rw [ES_low hL (hb.child hi) (not_lt.1 hc)] at hlt; omega
        · by_contra hc
          rw [RE_high hL (hb.child hi) (not_le.1 hc)] at hlt; omega
      have sep : ∀ i m, i < m → i < 6 * C → x ≤ ca L h z C base a i + cw L h z C base i →
          ca L h z C base a m < x → False := by
        intro i m him hi h2 h3
        have h4 := child_before hL (z := z) (base := base) (a := a) hb hi him
        have h5 := st_lt_ca (L := L) h z C base a m
        omega
      intro i hi m hm h2 h3
      have h2 := str i hi h2
      have h3 := str m hm h3
      rcases lt_trichotomy i m with h4 | h4 | h4
      · exact (sep i m h4 hi h2.2 h3.1).elim
      · exact h4
      · exact (sep m i h4 hm h3.2 h2.1).elim

end

end Mirup.Upper
