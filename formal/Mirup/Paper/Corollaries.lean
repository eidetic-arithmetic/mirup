import Mirup.Ceiling7
import Mirup.CeilingSmall
import Mirup.Ceiling6

/-!
# Every counterexample has LP > 7 and OPT ≥ 10

`Mirup.MIRUP s` says that every feasible LP cost `c` gives a packing into `⌈c⌉ + 1` bins.
Since the LP is attained this is the usual modified integer round-up property; stated this way
it needs no definition of the LP value.
-/

open Finset

namespace Mirup

variable {n : ℕ}

/-- MIRUP for one instance: every feasible LP cost `c` gives a packing into `⌈c⌉ + 1` bins. -/
def MIRUP (s : Sizes n) : Prop := ∀ c : ℝ, LPle s c → Packs s (⌈c⌉₊ + 1)

lemma LPle.mono {s : Sizes n} {c c' : ℝ} (h : LPle s c) (hc : c ≤ c') : LPle s c' := by
  obtain ⟨m, P, x, hx, hP, hsum, hcov⟩ := h
  exact ⟨m, P, x, hx, hP, hsum.trans hc, hcov⟩

lemma Packs.mono {s : Sizes n} {H H' : ℕ} (h : Packs s H) (hH : H ≤ H') : Packs s H' := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => Fin.castLE hH (f i), fun b => ?_⟩
  by_cases hb : (b : ℕ) < H
  · have := hf ⟨b, hb⟩
    convert this using 2
    ext i; simp [Fin.ext_iff]
  · have : univ.filter (fun i => Fin.castLE hH (f i) = b) = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; apply hb; rw [← h]; exact (f i).2
    simp [this]

/-- One bin holds everything when the total size is at most one. -/
lemma packs_one_of_sum_le {s : Sizes n} (h : ∑ i, s i ≤ 1) : Packs s 1 :=
  ⟨fun _ => 0, fun b => by
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb; simpa using h⟩

/-- **LP bound, real form.** If the LP has a solution of cost `c ≤ 7`, then the instance
packs into `⌈c⌉ + 1` bins. -/
theorem mirup_of_le_seven (s : Sizes n) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1) {c : ℝ}
    (hc : c ≤ 7) (hlp : LPle s c) : Packs s (⌈c⌉₊ + 1) := by
  have hk : ⌈c⌉₊ ≤ 7 := Nat.ceil_le.mpr (by exact_mod_cast hc)
  have hlpk : LPle s (⌈c⌉₊ : ℝ) := hlp.mono (Nat.le_ceil c)
  have hvol := volume_le s (fun i => (hpos i).le) hlpk
  interval_cases h : ⌈c⌉₊
  · exact (packs_one_of_sum_le (by simpa using hvol.trans (by norm_num))).mono (by norm_num)
  · exact (packs_one_of_sum_le (by simpa using hvol)).mono (by norm_num)
  · exact mirup_le_two s hpos hle (by simpa using hlpk)
  · exact mirup_le_three s hpos hle (by simpa using hlpk)
  · exact mirup_le_four s hpos hle (by simpa using hlpk)
  · exact mirup_le_five s hpos hle (by simpa using hlpk)
  · exact mirup_le_six s hpos hle (by simpa using hlpk)
  · exact mirup_le_seven s hpos hle (by simpa using hlpk)

/-- **Bounds for counterexamples (LP part).** In a counterexample to MIRUP every feasible LP cost exceeds
seven; that is, `LP > 7`. -/
theorem lp_gt_seven_of_counterexample (s : Sizes n) (hpos : ∀ i, 0 < s i)
    (hle : ∀ i, s i ≤ 1) (hs : ¬ MIRUP s) {c : ℝ} (hc : LPle s c) : 7 < c := by
  by_contra h7
  push Not at h7
  apply hs
  intro c' hc'
  rcases le_total c' 7 with h | h
  · exact mirup_of_le_seven s hpos hle h hc'
  · exact (mirup_of_le_seven s hpos hle h7 hc).mono
      (by have := Nat.ceil_le_ceil (h7.trans h); omega)

/-- **Bounds for counterexamples (OPT part).** A counterexample to MIRUP does not pack into nine bins. -/
theorem opt_ge_ten_of_counterexample (s : Sizes n) (hpos : ∀ i, 0 < s i)
    (hle : ∀ i, s i ≤ 1) (hs : ¬ MIRUP s) : ¬ Packs s 9 := by
  intro h9
  apply hs
  intro c hc
  have h7 := lp_gt_seven_of_counterexample s hpos hle hs hc
  have : 7 < ⌈c⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h7)
  exact h9.mono (by omega)

end Mirup
