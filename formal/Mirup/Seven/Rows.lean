import Mirup.Seven.Check
import Mirup.Cert.Sound

/-!
# Ceiling-seven format: truth of the rows

`X i = k s_i - 1` for actual items, and the gap valuation `Y_n j = X j - X (j+1)` for `j < n`,
`Y_n n = X n`. For labels at most `n`, `∑_{i ∈ a} X i` is the dot product of `yvec n a` with `Y_n`.
-/

namespace Mirup.Seven

open Mirup.Cert List

/-- Gap valuation of `X` through index `n`. -/
noncomputable def gaps (X : ℕ → ℝ) (n : ℕ) : ℕ → ℝ := fun j =>
  if j < n then X j - X (j + 1) else if j = n then X n else 0

lemma telescope (X : ℕ → ℝ) (n i : ℕ) : ∀ m : ℕ, m ≤ n + 1 →
    ∑ j ∈ Finset.range m, (if i ≤ j then gaps X n j else 0) =
      if i < m then X i - (if m ≤ n then X m else 0) else 0
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Finset.sum_range_succ, telescope X n i m (by omega)]
    unfold gaps
    by_cases him : i < m
    · simp only [him, ite_true, show i ≤ m by omega, show i < m + 1 by omega]
      by_cases hmn : m < n
      · simp [hmn, show m ≤ n by omega, show m + 1 ≤ n by omega]
      · have : m = n := by omega
        subst this; simp
    · by_cases hie : i = m
      · subst hie
        by_cases hmn : i < n
        · simp [hmn, show i + 1 ≤ n by omega]
        · have : i = n := by omega
          subst this; simp
      · simp [him, show ¬ i ≤ m by omega, show ¬ i < m + 1 by omega]

lemma sum_gaps_single (X : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (if i ≤ j then gaps X n j else 0) = X i := by
  rw [telescope X n i (n + 1) le_rfl]; simp [show i < n + 1 by omega]

lemma dot_yvec (X : ℕ → ℝ) (n : ℕ) (a : List ℕ) (ha : ∀ x ∈ a, x ≤ n) :
    dot (yvec n a) (gaps X n) = (a.map X).sum := by
  unfold yvec
  rw [dot_range_map]
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := ha x (by simp)
    rw [map_cons, sum_cons, ← ih (fun y hy => ha y (by simp [hy]))]
    rw [← sum_gaps_single X hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with h <;> simp [h] <;> (try ring)

lemma dot_append (l₁ l₂ : List ℤ) (v : ℕ → ℝ) :
    dot (l₁ ++ l₂) v = dot l₁ v + dot l₂ (fun i => v (i + l₁.length)) := by
  induction l₁ generalizing v with
  | nil => simp [dot]
  | cons c cs ih =>
    simp only [cons_append, dot, ih, length_cons]
    rw [add_assoc]; simp only [Nat.add_assoc]

lemma dot_replicate_zero (m : ℕ) (v : ℕ → ℝ) : dot (List.replicate m 0) v = 0 := by
  induction m generalizing v with
  | zero => simp [dot]
  | succ m ih => simp [List.replicate_succ, dot, ih]

lemma dot_negL : ∀ (l : List ℤ) (v : ℕ → ℝ), dot (negL l) v = - dot l v
  | [], v => by simp [negL, dot]
  | c :: cs, v => by
      have := dot_negL cs (fun i => v (i + 1))
      simp only [negL, List.map_cons, dot] at this ⊢; rw [this]; push_cast; ring

lemma dot_range_fn (m : ℕ) (f : ℕ → ℤ) (v : ℕ → ℝ) :
    dot ((List.range m).map f) v = ∑ j ∈ Finset.range m, (f j : ℝ) * v j := dot_range_map m f v

lemma dot_unitL {m j : ℕ} (hj : j < m) (c : ℤ) (v : ℕ → ℝ) : dot (unitL m j c) v = c * v j := by
  unfold unitL; rw [dot_range_fn]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => by simp at h; omega)]
  simp

lemma dot_replicate_one (m : ℕ) (v : ℕ → ℝ) :
    dot (List.replicate m 1) v = ∑ j ∈ Finset.range m, v j := by
  rw [show List.replicate m (1 : ℤ) = (List.range m).map (fun _ => 1) by simp, dot_range_fn]; simp

lemma yvec_length (n : ℕ) (a : List ℕ) : (yvec n a).length = n + 1 := by simp [yvec]

/-- The valuation: gaps through `n`, then the bin excesses. -/
noncomputable def val7 (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if i ≤ n then gaps X n i else u (i - (n + 1))

lemma val7_low (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    val7 X n u i = gaps X n i := by simp [val7, hi]

lemma dot_yvec_val7 (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) (a : List ℕ) (ha : ∀ x ∈ a, x ≤ n) :
    dot (yvec n a) (val7 X n u) = (a.map X).sum := by
  rw [← dot_yvec X n a ha]
  unfold yvec; rw [dot_range_map, dot_range_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [val7_low X n u j (by simp at hj; omega)]

lemma val7_shift (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    (fun i => val7 X n u (i + (n + 1))) = u := by
  funext i; simp [val7, show ¬ (i + (n + 1) ≤ n) by omega]

lemma dot_row (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) (a : List ℕ) (ha : ∀ x ∈ a, x ≤ n)
    (tail : List ℤ) :
    dot (yvec n a ++ tail) (val7 X n u) = (a.map X).sum + dot tail u := by
  rw [dot_append, yvec_length, dot_yvec_val7 X n u a ha, val7_shift]

lemma dot_negrow (X : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) (a : List ℕ) (ha : ∀ x ∈ a, x ≤ n) (m : ℕ) :
    dot (negL (yvec n a) ++ List.replicate m 0) (val7 X n u) = - (a.map X).sum := by
  rw [dot_append, dot_replicate_zero, add_zero, dot_negL, dot_yvec_val7 X n u a ha]

/-- Abstract truth of `rows7`. -/
theorem rows7_hold (k : ℕ) (st : St7) (n : ℕ) (pre : Bool) (dummy : ℕ) (X u : ℕ → ℝ)
    (hlab : labelsOK st n = true)
    (hbins : ∀ a ∈ st.bins, (a.map X).sum ≤ k - a.length)
    (hyes : ∀ a ∈ st.yes, (a.map X).sum ≤ k - a.length)
    (hno : ∀ a ∈ st.no, (k : ℝ) - a.length < (a.map X).sum)
    (hpos : 0 < X n) (hcap : X n ≤ k - 1)
    (hpre : pre = true → ∀ j < st.bins.length,
        ((st.bins.getD j [] ++ [st.r]).map X).sum - u j ≤ k - (st.bins.getD j []).length - 1)
    (hrej : pre = false → ∀ a ∈ st.bins, (k : ℝ) - a.length - 1 < ((a ++ [st.r]).map X).sum)
    (hvpre : pre = true → ∑ j ∈ Finset.range st.bins.length, u j - k * X st.r < 0)
    (hvrej : pre = false → if 0 < dummy then ((List.range (n + 1)).map X).sum <
        (k : ℝ) * k - n - 1 - dummy else ((List.range (n + 1)).map X).sum ≤ (k : ℝ) * k - n - 1) :
    ∀ r ∈ rows7 k st n pre dummy, r.Holds (val7 X n u) := by
  simp only [labelsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append,
    or_assoc] at hlab
  obtain ⟨hrn, hl⟩ := hlab
  have hlb : ∀ a ∈ st.bins, ∀ x ∈ a, x ≤ n := fun a ha x hx => by simpa using hl a (Or.inl ha) x hx
  have hly : ∀ a ∈ st.yes, ∀ x ∈ a, x ≤ n := fun a ha x hx => by
    simpa using hl a (Or.inr (Or.inl ha)) x hx
  have hln : ∀ a ∈ st.no, ∀ x ∈ a, x ≤ n := fun a ha x hx => by
    simpa using hl a (Or.inr (Or.inr ha)) x hx
  have hra : ∀ a ∈ st.bins, ∀ x ∈ a ++ [st.r], x ≤ n := fun a ha x hx => by
    simp at hx; rcases hx with hx | rfl
    · exact hlb a ha x hx
    · exact hrn
  intro row hrow
  simp only [rows7, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    at hrow
  rcases hrow with ((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | (rfl | rfl)) |
    ⟨⟨a, j⟩, haj, rfl⟩) | rfl
  · simp only [Row.Holds, ite_false, Bool.false_eq_true]
    rw [dot_row X n u a (hlb a ha), dot_replicate_zero]; push_cast; linarith [hbins a ha]
  · simp only [Row.Holds, ite_false, Bool.false_eq_true]
    rw [dot_row X n u a (hly a ha), dot_replicate_zero]; push_cast; linarith [hyes a ha]
  · simp only [Row.Holds, ite_true]
    rw [dot_negrow X n u a (hln a ha)]; push_cast; linarith [hno a ha]
  · simp only [Row.Holds, ite_true]
    rw [dot_negrow X n u [n] (by simp)]; simp; linarith
  · simp only [Row.Holds, ite_false, Bool.false_eq_true]
    rw [dot_row X n u [n] (by simp), dot_replicate_zero]; simp; push_cast; linarith
  · have hz := List.mem_zipIdx haj
    simp only [zero_add] at hz
    have hj : j < st.bins.length := hz.2.1
    have hjb : st.bins.getD j [] = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp [hz.2.2]
    have hab : a ∈ st.bins := by rw [← hjb]; exact mem_getD hj
    cases pre
    · simp only [Bool.false_eq_true, ite_false, Row.Holds, ite_true]
      rw [dot_negrow X n u _ (hra a hab)]; push_cast
      have := hrej rfl a hab; linarith
    · simp only [ite_true, Row.Holds, ite_false, Bool.false_eq_true]
      rw [dot_row X n u _ (hra a hab), dot_unitL hj]
      have := hpre rfl j hj; rw [hjb] at this; push_cast; linarith
  · cases pre
    · simp only [Bool.false_eq_true, ite_false]
      have hv := hvrej rfl
      unfold Row.Holds
      rw [dot_yvec_val7 X n u _ (fun x hx => by simp at hx; omega)]
      by_cases hd : 0 < dummy
      · simp only [hd, decide_true, ite_true] at hv ⊢; push_cast; linarith
      · simp only [hd, decide_false, ite_false, Bool.false_eq_true] at hv ⊢
        have : dummy = 0 := by omega
        subst this; push_cast; linarith
    · simp only [ite_true, Row.Holds]
      rw [dot_append, dot_replicate_one]
      have hneg : dot (negL ((yvec n [st.r]).map ((k : ℤ) * ·))) (val7 X n u) = - (k * X st.r) := by
        rw [dot_negL, dot_smul, dot_yvec_val7 X n u _ (by simp; exact hrn)]; simp
      have hlen : (negL ((yvec n [st.r]).map ((k : ℤ) * ·))).length = n + 1 := by
        simp [negL, yvec_length]
      rw [hneg, hlen, val7_shift]; push_cast; linarith [hvpre rfl]

end Mirup.Seven
