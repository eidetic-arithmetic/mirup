import Mathlib
import Mirup.Cert.LinearCore

/-!
# Linear contradiction certificates

A dense row `c · v ≤ rhs` (or `<`). A certificate is a list of `(row index, weight)` pairs with
natural weights. The checker adds the weighted rows; if every combined coefficient is
nonnegative and the combined right side is negative (or zero with a strict row used), then the
rows cannot all hold at a nonnegative point. Only this soundness theorem is trusted.
-/

namespace Mirup.Cert

/-- Dense dot product of an integer coefficient list with a real vector. -/
def dot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, v => (c : ℝ) * v 0 + dot cs (fun i => v (i + 1))

lemma dot_addL : ∀ (a b : List ℤ) (v : ℕ → ℝ), dot (addL a b) v = dot a v + dot b v
  | [], l, v => by simp [addL, dot]
  | a :: as, [], v => by simp [addL, dot]
  | a :: as, b :: bs, v => by
      simp only [addL, dot, dot_addL as bs]; push_cast; ring

lemma dot_smul (w : ℤ) : ∀ (a : List ℤ) (v : ℕ → ℝ), dot (a.map (w * ·)) v = w * dot a v
  | [], v => by simp [dot]
  | a :: as, v => by simp only [List.map, dot, dot_smul w as]; push_cast; ring

lemma dot_nonneg : ∀ (a : List ℤ) (v : ℕ → ℝ), (∀ c ∈ a, 0 ≤ c) → (∀ i, 0 ≤ v i) → 0 ≤ dot a v
  | [], _, _, _ => by simp [dot]
  | c :: cs, v, hc, hv => by
      simp only [dot]
      have h1 : (0 : ℝ) ≤ c := by exact_mod_cast hc c (by simp)
      have := dot_nonneg cs (fun i => v (i + 1)) (fun x hx => hc x (by simp [hx])) (fun i => hv _)
      nlinarith [hv 0]

/-- The row holds at `v`. -/
def Row.Holds (r : Row) (v : ℕ → ℝ) : Prop :=
  if r.strict then dot r.c v < r.rhs else dot r.c v ≤ r.rhs

lemma combine_inv (rows : List Row) (v : ℕ → ℝ) (hrows : ∀ r ∈ rows, r.Holds v) :
    ∀ (pairs : List (ℕ × ℕ)) c R st, combine rows pairs = some (c, R, st) →
      (if st then dot c v < R else dot c v ≤ R)
  | [], c, R, st, h => by
      simp [combine] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [dot]
  | (i, w) :: rest, c, R, st, h => by
      simp only [combine] at h
      split at h
      · rename_i r c0 R0 st0 hr hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ih := combine_inv rows v hrows rest c0 R0 st0 hc
        have hrow := hrows r (List.mem_of_getElem? hr)
        rw [dot_addL, dot_smul]
        unfold Row.Holds at hrow
        have hw : (0 : ℝ) ≤ (w : ℤ) := by exact_mod_cast Nat.zero_le w
        push_cast
        by_cases hs0 : st0 <;> by_cases hrs : r.strict <;> by_cases hwp : 0 < w <;>
          simp_all <;> first
          | nlinarith
          | (have : (0:ℝ) < w := by exact_mod_cast hwp); nlinarith
      · simp at h

/-- **Soundness of linear certificates.** -/
theorem checkLin_sound (rows : List Row) (pairs : List (ℕ × ℕ)) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hrows : ∀ r ∈ rows, r.Holds v) (h : checkLin rows pairs = true) :
    False := by
  unfold checkLin at h
  split at h
  · rename_i c R st hc
    have inv := combine_inv rows v hrows pairs c R st hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hnn, hR⟩ := h
    have h0 := dot_nonneg c v hnn hv
    rcases hR with hR | ⟨hR, hst⟩
    · have : (R : ℝ) < 0 := by exact_mod_cast hR
      split_ifs at inv <;> linarith
    · subst hst; have : (R : ℝ) = 0 := by exact_mod_cast hR
      simp at inv; linarith
  · simp at h

end Mirup.Cert
