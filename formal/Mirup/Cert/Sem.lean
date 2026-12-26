import Mirup.Basic
import Mirup.Cert.Check

/-!
# Semantics for the comparison-tree checker

Sizes are a function `s : ℕ → ℝ`; items are the labels `0, …, N-1`, sorted by nonincreasing size,
all larger than `1/k`. Bins are lists of labels.
-/

namespace Mirup.Cert

open List

/-- Total size of a list of labels. -/
noncomputable def lsum (s : ℕ → ℝ) (l : List ℕ) : ℝ := (l.map s).sum

/-- Hypotheses on a sorted large instance with LP at most `k`. -/
structure Hyp (k N : ℕ) (s : ℕ → ℝ) : Prop where
  hk : 2 ≤ k
  nonneg : ∀ i, 0 ≤ s i
  big : ∀ i < N, 1 / (k : ℝ) < s i
  le1 : ∀ i < N, s i ≤ 1
  anti : ∀ i j, i ≤ j → j < N → s j ≤ s i
  vol : lsum s (range N) ≤ k
  lp : ∀ m ≤ N, LPle (fun i : Fin m => s i) k
  card : N ≤ k * (k - 1)

/-- A packing of all `N` items into at most `k+1` bins. -/
def Packed (k N : ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ b : List (List ℕ), b.flatten.Perm (range N) ∧ (∀ a ∈ b, lsum s a ≤ 1) ∧ b.length ≤ k + 1

variable {k N : ℕ} {s : ℕ → ℝ}

@[simp] lemma lsum_nil : lsum s [] = 0 := by simp [lsum]
@[simp] lemma lsum_cons (x : ℕ) (l : List ℕ) : lsum s (x :: l) = s x + lsum s l := by simp [lsum]
@[simp] lemma lsum_append (l l' : List ℕ) : lsum s (l ++ l') = lsum s l + lsum s l' := by
  simp [lsum]

lemma lsum_nonneg (h : ∀ i, 0 ≤ s i) (l : List ℕ) : 0 ≤ lsum s l :=
  List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, _, rfl⟩; exact h i)

lemma lsum_sublist (h : ∀ i, 0 ≤ s i) {l l' : List ℕ} (hl : l.Sublist l') :
    lsum s l ≤ lsum s l' := by
  unfold lsum
  exact (hl.map s).sum_le_sum (by simp only [List.mem_map]; rintro _ ⟨i, _, rfl⟩; exact h i)

lemma lsum_perm {l l' : List ℕ} (h : l.Perm l') : lsum s l = lsum s l' := by
  unfold lsum; exact (h.map s).sum_eq

lemma lsum_flatten (b : List (List ℕ)) : lsum s b.flatten = (b.map (lsum s)).sum := by
  induction b with
  | nil => simp
  | cons a b ih => simp [ih]

lemma lsum_range_succ (r : ℕ) : lsum s (range (r + 1)) = lsum s (range r) + s r := by
  simp [range_succ]

lemma lsum_range_mono (h : ∀ i, 0 ≤ s i) {r N : ℕ} (hr : r ≤ N) :
    lsum s (range r) ≤ lsum s (range N) := by
  induction N with
  | zero => simp at hr; subst hr; rfl
  | succ N ih =>
    rcases Nat.lt_or_ge r (N + 1) with h' | h'
    · rw [lsum_range_succ]; linarith [ih (by omega), h N]
    · rw [show r = N + 1 by omega]

lemma lsum_replicate (m x : ℕ) : lsum s (List.replicate m x) = m * s x := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]; ring

/-- A list of at least `k` labels below `N` does not fit. -/
lemma one_lt_lsum (H : Hyp k N s) {l : List ℕ} (hl : ∀ x ∈ l, x < N) (hlen : k ≤ l.length) :
    1 < lsum s l := by
  have hk : (0 : ℝ) < k := by have := H.hk; exact_mod_cast (by omega : 0 < k)
  have key : ∀ l : List ℕ, (∀ x ∈ l, x < N) → l ≠ [] → (l.length : ℝ) / k < lsum s l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl _
      have hx := H.big x (hl x (by simp))
      rcases eq_or_ne l [] with rfl | hne
      · simpa using hx
      · have := ih (fun y hy => hl y (by simp [hy])) hne
        simp only [lsum_cons, length_cons]; push_cast
        rw [add_div]; linarith
  have hne : l ≠ [] := by rintro rfl; have := H.hk; simp at hlen; omega
  have := key l hl hne
  have : (1 : ℝ) ≤ (l.length : ℝ) / k := by
    rw [le_div_iff₀ hk]; simp; exact_mod_cast hlen
  linarith

lemma flatten_set_perm (x : ℕ) : ∀ (b : List (List ℕ)) (j : ℕ) (hj : j < b.length),
    (b.set j (b[j] ++ [x])).flatten.Perm (b.flatten ++ [x])
  | [], _, hj => by simp at hj
  | c :: cs, 0, _ => by
      simp only [set_cons_zero, flatten_cons, getElem_cons_zero, append_assoc]
      exact (perm_append_comm.append_left c).trans (by simp)
  | c :: cs, j + 1, hj => by
      simp only [set_cons_succ, flatten_cons, getElem_cons_succ, append_assoc]
      exact (flatten_set_perm x cs j (by simpa using hj)).append_left c

lemma mem_labels {b : List (List ℕ)} {n : ℕ} (hp : b.flatten.Perm (range n)) {a : List ℕ}
    (ha : a ∈ b) {x : ℕ} (hx : x ∈ a) : x < n := by
  have : x ∈ b.flatten := mem_flatten.mpr ⟨a, ha, hx⟩
  simpa using hp.subset this

/-- From a consistent prefix, either everything packs or a rejection state is reached whose
bins extend the current bins. -/
theorem future (H : Hyp k N s) :
    ∀ (d n : ℕ) (b : List (List ℕ)), N - n = d → n ≤ N → b.flatten.Perm (range n) →
      (∀ a ∈ b, lsum s a ≤ 1) → b.length ≤ k + 1 →
      Packed k N s ∨ ∃ (r : ℕ) (b' : List (List ℕ)), n ≤ r ∧ r < N ∧ b'.flatten.Perm (range r) ∧
        (∀ a ∈ b', lsum s a ≤ 1) ∧ b'.length = k + 1 ∧
        (∀ j, (b.getD j []).Sublist (b'.getD j [])) ∧ ∀ a ∈ b', 1 < lsum s a + s r := by
  intro d
  induction d with
  | zero =>
    intro n b hd hn hp hf hl
    left; exact ⟨b, by rwa [show n = N by omega] at hp, hf, hl⟩
  | succ d ih =>
    intro n b hd hn hp hf hl
    have hnN : n < N := by omega
    by_cases hfit : ∃ j, ∃ hj : j < b.length, lsum s b[j] + s n ≤ 1
    · obtain ⟨j, hj, hfj⟩ := hfit
      have hp' : (b.set j (b[j] ++ [n])).flatten.Perm (range (n + 1)) := by
        rw [range_succ]; exact (flatten_set_perm n b j hj).trans (hp.append_right _)
      rcases ih (n + 1) _ (by omega) (by omega) hp' (by
          intro a ha
          rcases mem_or_eq_of_mem_set ha with ha | rfl
          · exact hf a ha
          · simpa using hfj) (by simpa using hl) with h | ⟨r, b', h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl h
      · right
        refine ⟨r, b', by omega, h2, h3, h4, h5, fun j' => ?_, h7⟩
        refine List.Sublist.trans ?_ (h6 j')
        by_cases hjj : j' = j
        · subst hjj
          simp [getD_eq_getElem?_getD, getElem?_set, hj]
        · simp [getD_eq_getElem?_getD, getElem?_set, Ne.symm hjj]
    · push Not at hfit
      by_cases hlen : b.length < k + 1
      · have hp' : (b ++ [[n]]).flatten.Perm (range (n + 1)) := by
          rw [range_succ]; simpa using hp.append_right [n]
        rcases ih (n + 1) (b ++ [[n]]) (by omega) (by omega) hp' (by
            intro a ha
            rcases mem_append.mp ha with ha | ha
            · exact hf a ha
            · simp at ha; subst ha; simpa using H.le1 n hnN) (by simp; omega)
          with h | ⟨r, b', h1, h2, h3, h4, h5, h6, h7⟩
        · exact Or.inl h
        · right
          refine ⟨r, b', by omega, h2, h3, h4, h5, fun j' => List.Sublist.trans ?_ (h6 j'), h7⟩
          by_cases hj' : j' < b.length
          · simp [getD_eq_getElem?_getD, getElem?_append_left hj']
          · simp [getD_eq_getElem?_getD, getElem?_eq_none (by omega : b.length ≤ j')]
      · right
        refine ⟨n, b, le_rfl, hnN, hp, hf, by omega, fun _ => Sublist.refl _, ?_⟩
        intro a ha
        obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
        exact hfit j hj

end Mirup.Cert
