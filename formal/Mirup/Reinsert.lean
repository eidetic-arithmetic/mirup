import Mirup.Basic

/-!
# Reinsertion of small items

If the items outside a set `S` have size at most `1/k`, total volume is at most `k`, and the
items of `S` pack into `k+1` bins, then everything packs into `k+1` bins (greedy insertion).
-/

open Finset

namespace Mirup

variable {n : ℕ}

/-- The items of `T` fit in `H` bins. -/
def PacksOn (s : Sizes n) (H : ℕ) (T : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin H, ∀ b, ∑ i ∈ T with f i = b, s i ≤ 1

lemma packs_iff_univ (s : Sizes n) (H : ℕ) : Packs s H ↔ PacksOn s H univ := Iff.rfl

/-- One greedy insertion step. -/
lemma PacksOn.insert_small {s : Sizes n} (hs : ∀ i, 0 ≤ s i) {k : ℕ} (hk : 0 < k)
    (hvol : ∑ i, s i ≤ k) {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T)
    (hsmall : s a ≤ 1 / k) (h : PacksOn s (k + 1) T) : PacksOn s (k + 1) (insert a T) := by
  classical
  obtain ⟨f, hf⟩ := h
  -- some bin has room for `a`
  have hroom : ∃ b, ∑ i ∈ T with f i = b, s i + s a ≤ 1 := by
    by_contra hno
    push_neg at hno
    have hsum : ∑ b : Fin (k + 1), (∑ i ∈ T with f i = b, s i + s a)
        > ∑ _b : Fin (k + 1), (1 : ℝ) := Finset.sum_lt_sum_of_nonempty univ_nonempty fun b _ => hno b
    rw [Finset.sum_add_distrib, Finset.sum_fiberwise] at hsum
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hT : ∑ i ∈ T, s i + s a ≤ k := by
      calc ∑ i ∈ T, s i + s a = ∑ i ∈ insert a T, s i := by rw [sum_insert ha, add_comm]
        _ ≤ ∑ i, s i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hs i)
        _ ≤ k := hvol
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have : (k : ℝ) * s a ≤ 1 := by
      rw [le_div_iff₀ hkpos] at hsmall; linarith
    push_cast at hsum
    nlinarith
  obtain ⟨b₀, hb₀⟩ := hroom
  refine ⟨Function.update f a b₀, fun b => ?_⟩
  have hfilter : ∀ b, (insert a T).filter (fun i => Function.update f a b₀ i = b) =
      (if b₀ = b then insert a (T.filter (fun i => f i = b)) else T.filter (fun i => f i = b)) := by
    intro b
    ext i
    by_cases hi : i = a
    · subst hi; by_cases hb : b₀ = b <;> simp [hb, ha]
    · by_cases hb : b₀ = b <;> simp [hb, hi, Function.update_of_ne hi]
  rw [hfilter b]
  split_ifs with hb
  · subst hb
    rw [sum_insert (by simp [ha]), add_comm]; exact hb₀
  · exact hf b

/-- **Reinsertion.** -/
theorem PacksOn.reinsert {s : Sizes n} (hs : ∀ i, 0 ≤ s i) {k : ℕ} (hk : 0 < k)
    (hvol : ∑ i, s i ≤ k) {S : Finset (Fin n)} (hsmall : ∀ i ∉ S, s i ≤ 1 / k)
    (h : PacksOn s (k + 1) S) : Packs s (k + 1) := by
  classical
  have key : ∀ U : Finset (Fin n), U ⊆ univ \ S → PacksOn s (k + 1) (S ∪ U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a U haU ih =>
      intro hsub
      have haS : a ∉ S := by
        have := hsub (mem_insert_self a U); simpa using this
      have hU : U ⊆ univ \ S := (subset_insert a U).trans hsub
      have hmem : a ∉ S ∪ U := by simp [haS, haU]
      have := (ih hU).insert_small hs hk hvol hmem (hsmall a haS)
      simpa [union_insert] using this
  have := key (univ \ S) le_rfl
  rw [packs_iff_univ]
  simpa using this

/-- Reinsertion combined with LP monotonicity: to prove `LPle s k → Packs s (k+1)` it suffices
to handle instances whose items all exceed `1/k`. -/
theorem packs_of_large {s : Sizes n} (hs : ∀ i, 0 < s i) {k : ℕ} (hk : 0 < k)
    (hlp : LPle s k) (S : Finset (Fin n)) (hS : ∀ i, i ∈ S ↔ 1 / (k : ℝ) < s i)
    (hlarge : PacksOn s (k + 1) S) : Packs s (k + 1) :=
  hlarge.reinsert (fun i => (hs i).le) hk (volume_le s (fun i => (hs i).le) hlp)
    (fun i hi => by rw [hS] at hi; exact not_lt.mp hi)

end Mirup
