import Mathlib

/-!
# Sorted enumerations of finite multisets of naturals
-/

open Finset

namespace Mirup.Upper

/-- `g 0 ≤ g 1 ≤ … ≤ g (n-1)` lists `T`. -/
structure Enum (T : Multiset ℕ) (n : ℕ) (g : ℕ → ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j < n → g i ≤ g j
  map : (Multiset.range n).map g = T

lemma exists_list {α : Type*} [Inhabited α] (T : Multiset α) :
    ∃ q : ℕ → α, (Multiset.range T.card).map q = T := by
  induction T using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i => l.getD i default, ?_⟩
    simp only [Multiset.quot_mk_to_coe, Multiset.coe_card, Multiset.range, Multiset.map_coe]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [h2]

lemma exists_enum (T : Multiset ℕ) : ∃ g, Enum T T.card g := by
  set l := T.sort (· ≤ ·) with hl
  have hlen : l.length = T.card := Multiset.length_sort _
  have hs : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine ⟨fun i => l.getD i 0, ⟨fun i j hij hj => ?_, ?_⟩⟩
  · rw [← hlen] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (lt_of_le_of_lt hij hj), Option.getD_some]
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 hs _ _ _ _ h
  · conv_rhs => rw [← Multiset.sort_eq T (· ≤ ·)]
    rw [← hlen, ← hl]
    simp only [Multiset.range, Multiset.map_coe]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [h2]

lemma countP_range_map {α : Type*} (p : α → Prop) [DecidablePred p] (g : ℕ → α) (n : ℕ) :
    ((Multiset.range n).map g).countP p = #((range n).filter fun r => p (g r)) := by
  rw [Multiset.countP_map]; rfl

/-- In a sorted list, position `r` holds an entry below `x` iff `r` is less than the number of
such entries. -/
lemma Enum.lt_iff {T : Multiset ℕ} {n : ℕ} {g : ℕ → ℕ} (H : Enum T n g) {r : ℕ} (hr : r < n)
    (x : ℕ) : g r < x ↔ r < T.countP (· < x) := by
  rw [← H.map, countP_range_map]
  constructor
  · intro h
    have : range (r + 1) ⊆ (range n).filter fun r => g r < x := by
      intro i hi
      rw [mem_range] at hi
      rw [mem_filter, mem_range]
      exact ⟨by omega, (H.mono i r (by omega) hr).trans_lt h⟩
    simpa using Finset.card_le_card this
  · intro h
    by_contra h'
    have : ((range n).filter fun r => g r < x) ⊆ range r := by
      intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_range]
      by_contra hir
      have := H.mono r i (by omega) hi.1
      omega
    have := Finset.card_le_card this
    rw [card_range] at this
    omega

/-- Two listings of a multiset differ by a permutation. -/
lemma exists_perm {n : ℕ} (f g : ℕ → ℕ)
    (h : (Multiset.range n).map f = (Multiset.range n).map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ r, g (σ r) = f r := by
  classical
  have hc : ∀ v, Fintype.card {r : Fin n // f r = v} = Fintype.card {r : Fin n // g r = v} := by
    have key : ∀ (u : ℕ → ℕ) v, Fintype.card {r : Fin n // u r = v}
        = ((Multiset.range n).map u).countP (· = v) := by
      intro u v
      rw [countP_range_map, Fintype.card_subtype]
      refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
      · intro r hr; simpa using hr
      · intro a _ b _ hab; exact Fin.ext hab
      · intro b hb
        rw [mem_filter, mem_range] at hb
        exact ⟨⟨b, hb.1⟩, by simpa using hb.2, rfl⟩
    intro v; rw [key, key, h]
  let e : ∀ v, {r : Fin n // f r = v} ≃ {r : Fin n // g r = v} :=
    fun v => Fintype.equivOfCardEq (hc v)
  refine ⟨((Equiv.sigmaFiberEquiv fun r : Fin n => f r).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv fun r : Fin n => g r), fun r => ?_⟩
  exact (e (f r) ⟨r, rfl⟩).2

/-- Number of `g < k` with `t g + r < c`, for the retained positions. -/
lemma card_sixth (k c r : ℕ) (hr : r < 6) (hc : c ≤ 6 * k) :
    #((range k).filter fun g => 6 * g + r < c) = (c + 5 - r) / 6 := by
  have : (range k).filter (fun g => 6 * g + r < c) = range ((c + 5 - r) / 6) := by
    ext g; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

end Mirup.Upper
