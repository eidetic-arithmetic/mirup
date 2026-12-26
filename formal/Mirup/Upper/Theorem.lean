import Mirup.Upper.Plan
import Mirup.Upper.Value
import Mirup.Upper.Distinct

/-!
# An explicit counterexample to MIRUP

The instance has `3 K` items, `LP = K`, `OPT = K + 2` and `2 K + N` distinct sizes, all rational.
The construction follows the appendix of the paper; the only change is that slot lengths are given by a fast
growing function of the postorder rank (`Lf`) instead of the recursion with the running maximum
`M`, and leaves have width one instead of zero. The combinatorial data, and so `K`, `N` and the
number of sizes, are the same.
-/

open Finset

namespace Mirup.Upper

/-- The number of distinct sizes. -/
def dval : ℕ := 86226300654171344877773247678031404003

lemma dval_eq : dval = 2 * Kval + Nval := by norm_num [dval, Kval, Nval]

lemma size_rat (x : Item kj) : ∃ q : ℚ, sz x = q :=
  ⟨(wt x + (ofs x + crd dv sv ev x / (100 * (MM + 1))) / 100) / 15, by
    unfold sz size; push_cast; rfl⟩

/-- **Explicit counterexample.** -/
theorem counterexample : ∃ (n : ℕ) (s : Fin n → ℝ), n = 3 * Kval ∧ (∀ i, 0 < s i) ∧
    (∀ i, s i ≤ 1) ∧ (∀ i, ∃ q : ℚ, s i = q) ∧ (∀ c, LPle s c ↔ (Kval : ℝ) ≤ c) ∧
    Packs s (Kval + 2) ∧ ¬ Packs s (Kval + 1) ∧ #(univ.image s) = dval := by
  classical
  have hcard : Fintype.card (Item kj) = 3 * Kval := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_kj]; ring
  let e : Item kj ≃ Fin (Fintype.card (Item kj)) := Fintype.equivFin _
  refine ⟨_, sz ∘ e.symm, hcard, fun i => size_pos dv sv ev MM dv_le sv_le ev_le _,
    fun i => size_le_one dv sv ev MM dv_le sv_le ev_le _, fun i => size_rat _, fun c => ?_, ?_, ?_, ?_⟩
  · rw [← sum_kj]
    constructor
    · exact le_lp e
    · intro hc
      obtain ⟨m, P, x, h1, h2, h3, h4⟩ := lp_le e
      exact ⟨m, P, x, h1, h2, h3.trans hc, h4⟩
  · rw [← sum_kj]; exact packs_two e
  · rw [← sum_kj]
    rintro ⟨f, hf⟩
    refine not_packs le_rfl (fun x => f (e x)) fun b => ?_
    refine le_trans (le_of_eq ?_) (hf b)
    refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact e.injective h
    · intro i hi; exact ⟨e.symm i, by simpa using hi, by simp⟩
    · intro x _; simp
  · rw [dval_eq, ← sum_kj, ← sum_nj, ← card_sizes, ← Finset.image_image,
      Finset.image_univ_equiv]

end Mirup.Upper
