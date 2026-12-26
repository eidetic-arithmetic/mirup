import Mirup.Deficiency.Assemble

/-!
# The deficiency theorem: hypotheses, heavy items, and case (i)
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

/-- The normal form, in weights. -/
structure Hyp (k q : ℕ) (s : Sizes n) (Lf : List (Multiset (Fin n) × ℝ)) : Prop where
  hk : 7 ≤ k
  hn : n + q = k * (k - 1)
  hq : 3 * q ≤ k + 1
  hs0 : ∀ i, 0 ≤ s i
  hw0 : ∀ i, 0 < wt k s i
  hW : ∑ i, wt k s i ≤ k + q
  hex : ∑ i, ex k s i ≤ q
  hex0 : ∀ i, 0 ≤ ex k s i
  hexn : ∀ i, ex k s i = ((⌈wt k s i⌉₊ - 1 : ℕ) : ℝ)
  hL0 : ∀ p ∈ Lf, 0 ≤ p.2
  hLc : ∀ p ∈ Lf, p.1.card = k - 1
  hLw : ∀ p ∈ Lf, load (wt k s) p.1 ≤ 1
  hLl : ∀ p ∈ Lf, ∀ i ∈ p.1, wt k s i ≤ 1
  hLcov : ∀ i, cov Lf i ≤ 1
  hLF : (k : ℝ) - q ≤ cost Lf

variable {k q : ℕ} {s : Sizes n} {Lf : List (Multiset (Fin n) × ℝ)}

/-- Heavy items, of weight above `1`. -/
noncomputable def Hv (k : ℕ) (s : Sizes n) : Finset (Fin n) := univ.filter fun i => 1 < wt k s i
/-- Light items. -/
noncomputable def Lt (k : ℕ) (s : Sizes n) : Finset (Fin n) := univ.filter fun i => wt k s i ≤ 1

lemma mem_Hv {i : Fin n} : i ∈ Hv k s ↔ 1 < wt k s i := by simp [Hv]
lemma mem_Lt {i : Fin n} : i ∈ Lt k s ↔ wt k s i ≤ 1 := by simp [Lt]

lemma disj_Hv_Lt : Disjoint (Hv k s) (Lt k s) :=
  Finset.disjoint_left.mpr fun i h1 h2 => by
    rw [mem_Hv] at h1; rw [mem_Lt] at h2; linarith

lemma Lt_eq : Lt k s = univ \ Hv k s := by
  ext i; simp [Lt, Hv]

lemma card_Lt : #(Lt k s) + #(Hv k s) = n := by
  rw [Lt_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_univ (Hv k s); simp at this; omega

lemma sum_split (f : Fin n → ℝ) : ∑ i, f i = ∑ i ∈ Hv k s, f i + ∑ i ∈ Lt k s, f i := by
  rw [← Finset.sum_union disj_Hv_Lt]
  congr 1
  ext i; simp only [mem_univ, mem_union, mem_Hv, mem_Lt, true_iff]
  exact (lt_or_ge 1 (wt k s i)).imp id id

section heavy

variable (H : Hyp k q s Lf)
include H

lemma ex_ge_one {i : Fin n} (hi : i ∈ Hv k s) : 1 ≤ ex k s i := by
  rw [H.hexn]
  have : 1 < ⌈wt k s i⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast mem_Hv.mp hi)
  exact_mod_cast (by omega : 1 ≤ ⌈wt k s i⌉₊ - 1)

lemma wt_le_ex (i : Fin n) : wt k s i ≤ ex k s i + 1 := by
  unfold ex; have := Nat.le_ceil (wt k s i); linarith

lemma sum_ex_Hv : ∑ i ∈ Hv k s, ex k s i ≤ q := by
  have := H.hex
  rw [sum_split (k := k) (s := s)] at this
  have : 0 ≤ ∑ i ∈ Lt k s, ex k s i := Finset.sum_nonneg fun i _ => H.hex0 i
  linarith

/-- At most `q` heavy items. -/
lemma card_Hv_le : #(Hv k s) ≤ q := by
  have h1 : (#(Hv k s) : ℝ) ≤ ∑ i ∈ Hv k s, ex k s i := by
    calc (#(Hv k s) : ℝ) = ∑ _i ∈ Hv k s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => ex_ge_one H hi
  exact_mod_cast h1.trans (sum_ex_Hv H)

/-- The heavy weight `h ≤ q + a`. -/
lemma heavy_le : ∑ i ∈ Hv k s, wt k s i ≤ q + #(Hv k s) := by
  calc ∑ i ∈ Hv k s, wt k s i ≤ ∑ i ∈ Hv k s, (ex k s i + 1) :=
        Finset.sum_le_sum fun i _ => wt_le_ex H i
    _ = ∑ i ∈ Hv k s, ex k s i + #(Hv k s) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ q + #(Hv k s) := by linarith [sum_ex_Hv H]

/-- The heavy weight `h ≥ a`. -/
lemma heavy_ge : (#(Hv k s) : ℝ) ≤ ∑ i ∈ Hv k s, wt k s i := by
  calc (#(Hv k s) : ℝ) = ∑ _i ∈ Hv k s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => (mem_Hv.mp hi).le

/-- With exactly `q` heavy items, each weighs at most `2`. -/
lemma heavy_le_two (ha : #(Hv k s) = q) {i : Fin n} (hi : i ∈ Hv k s) : wt k s i ≤ 2 := by
  have hsum := sum_ex_Hv H
  by_contra hcon
  push Not at hcon
  have h2 : 2 ≤ ex k s i := by
    rw [H.hexn]
    have : 2 < ⌈wt k s i⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hcon)
    exact_mod_cast (by omega : 2 ≤ ⌈wt k s i⌉₊ - 1)
  have : (q : ℝ) + 1 ≤ ∑ j ∈ Hv k s, ex k s j := by
    rw [← Finset.add_sum_erase _ _ hi]
    have : ((#(Hv k s) - 1 : ℕ) : ℝ) ≤ ∑ j ∈ (Hv k s).erase i, ex k s j := by
      calc ((#(Hv k s) - 1 : ℕ) : ℝ) = ∑ _j ∈ (Hv k s).erase i, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hi]; simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => ex_ge_one H (Finset.mem_of_mem_erase hj)
    have hpos : 1 ≤ #(Hv k s) := Finset.card_pos.mpr ⟨i, hi⟩
    push_cast [hpos] at this
    rw [ha] at this
    linarith
  linarith

end heavy

/-! ## Lightest sets are lightest -/

/-- A lightest set has the least weight among subsets of its size. -/
lemma lightest_le (w : Fin n → ℝ) {U S T : Finset (Fin n)} (hSU : S ⊆ U) (hTU : T ⊆ U)
    (hc : #S = #T) (hS : ∀ i ∈ S, ∀ x ∈ U, x ∉ S → w i ≤ w x) :
    ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i := by
  classical
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S),
    ← Finset.sum_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T)]
  have hcard : #(S \ (S ∩ T)) = #(T \ (S ∩ T)) := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hc]
  rcases (S \ (S ∩ T)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty] at hcard
    rw [he, Finset.card_eq_zero.mp hcard.symm]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ w hne
  have h1 : ∑ i ∈ S \ (S ∩ T), w i ≤ #(S \ (S ∩ T)) * w m := by
    calc _ ≤ ∑ _i ∈ S \ (S ∩ T), w m := Finset.sum_le_sum fun i hi => hmax i hi
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (#(T \ (S ∩ T)) : ℝ) * w m ≤ ∑ i ∈ T \ (S ∩ T), w i := by
    calc (#(T \ (S ∩ T)) : ℝ) * w m = ∑ _i ∈ T \ (S ∩ T), w m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
          have hxT := (Finset.mem_sdiff.mp hx).1
          have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨h, hxT⟩)
          exact hS m (Finset.mem_sdiff.mp hm).1 x (hTU hxT) hxS
  rw [hcard] at h1
  linarith

end Mirup.Deficiency
