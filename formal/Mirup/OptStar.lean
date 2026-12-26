import Mirup.Attain
import Mirup.Twelve
import Mirup.ExactVolume.Core

/-!
# The least optimum of a counterexample

Deleting one item from a counterexample with the fewest items leaves an instance that satisfies
MIRUP. Restoring the item in a bin of its own shows that the gap of the original is exactly two.
-/

open Finset

namespace Mirup

/-- Restoring one item costs at most one bin. -/
lemma packs_succ_of_tail {n H : ℕ} {s : Fin (n + 1) → ℝ} (hpos : ∀ i, 0 < s i)
    (hle : ∀ i, s i ≤ 1) (h : Packs (s ∘ (Fin.succEmb n)) H) : Packs s (H + 1) := by
  refine ExactVolume.packs_glue (n₂ := 1) (H₂ := 1) (fun a => (hpos a).le) (Fin.succEmb n)
    ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩ (fun a => ?_) h
    (packs_one_of_sum_le (by rw [Fin.sum_univ_one]; exact hle 0))
  refine Fin.cases (Or.inr ⟨0, rfl⟩) (fun j => Or.inl ⟨j, rfl⟩) a

/-- **The least optimum of a counterexample** is `⌈LP*⌉ + 2`. -/
theorem opt_star {c0 : ℝ} (h0 : CE c0) (hmin : ∀ c, CE c → c0 ≤ c) :
    IsLeast {H | ∃ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ ¬ MIRUP s ∧
      Packs s H} (⌈c0⌉₊ + 2) := by
  classical
  constructor
  · have hex : ∃ n, ∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ LPle s (⌈c0⌉₊ : ℝ) ∧
        ¬ Packs s (⌈c0⌉₊ + 1) := by
      obtain ⟨n, s, h1, h2, h3, h4⟩ := h0
      exact ⟨n, s, h1, h2, h3.mono (Nat.le_ceil _), h4⟩
    obtain ⟨s, hpos, hle, hlp, hnot⟩ := Nat.find_spec hex
    have hm : ∀ m < Nat.find hex, _ := fun m hm => Nat.find_min hex hm
    generalize Nat.find hex = n at s hpos hle hlp hnot hm
    refine ⟨n, s, hpos, hle, fun h => hnot ?_, ?_⟩
    · have := h _ hlp; rwa [Nat.ceil_natCast] at this
    · cases n with
      | zero => exact absurd ⟨fun i => i.elim0, fun b => by simp⟩ hnot
      | succ n =>
        refine packs_succ_of_tail hpos hle ?_
        by_contra hc
        exact hm n (Nat.lt_succ_self n) ⟨_, fun i => hpos _, fun i => hle _,
          hlp.comap (fun i => (hpos i).le) _, hc⟩
  · rintro H ⟨n, s, hpos, hle, hnot, hH⟩
    unfold MIRUP at hnot
    push Not at hnot
    obtain ⟨c, hc, hfail⟩ := hnot
    have h1 : ⌈c0⌉₊ ≤ ⌈c⌉₊ := Nat.ceil_le_ceil (hmin c ⟨n, s, hpos, hle, hc, hfail⟩)
    by_contra hlt
    exact hfail (hH.mono (by omega))

/-- A counterexample with at most `D` sizes and the fewest items packs into `⌈c⌉ + 2` bins. -/
theorem packs_of_ihd {D n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hd : #(univ.image s) ≤ D) (ih : IHD D n) {c : ℝ} (hc : LPle s c) :
    Packs s (⌈c⌉₊ + 2) := by
  classical
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun b => by simp⟩
  | succ n =>
    refine packs_succ_of_tail hpos hle (ih n (Nat.lt_succ_self n) _ (fun i => hpos _)
      (fun i => hle _) (le_trans (Finset.card_le_card fun v hv => ?_) hd) c
      (hc.comap (fun i => (hpos i).le) _))
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem s (mem_univ _)

end Mirup
