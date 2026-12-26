import Mathlib

/-!
# Bin packing and the configuration LP

Items are labelled `Fin n` with real sizes. A *pattern* is a multiset of labels (labels may
repeat, which is the unrestricted Gilmore–Gomory LP on unit demands) of total size at most one.
`LPle I c` says the fractional covering LP has a solution of cost at most `c`.
-/

open Finset

namespace Mirup

variable {n : ℕ}

/-- Sizes of `n` labelled items. -/
abbrev Sizes (n : ℕ) := Fin n → ℝ

/-- Total size of a pattern. -/
noncomputable def load (s : Sizes n) (P : Multiset (Fin n)) : ℝ := (P.map s).sum

/-- A pattern fits in a unit bin. -/
def Fits (s : Sizes n) (P : Multiset (Fin n)) : Prop := load s P ≤ 1

/-- The configuration LP has a fractional cover of cost at most `c`. -/
def LPle (s : Sizes n) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Multiset (Fin n)) (x : Fin m → ℝ),
    (∀ j, 0 ≤ x j) ∧ (∀ j, Fits s (P j)) ∧ (∑ j, x j ≤ c) ∧
    ∀ i, 1 ≤ ∑ j, x j * ((P j).count i : ℝ)

/-- All items fit in `H` unit bins. -/
def Packs (s : Sizes n) (H : ℕ) : Prop :=
  ∃ f : Fin n → Fin H, ∀ b, ∑ i ∈ univ.filter (fun i => f i = b), s i ≤ 1

lemma load_eq_sum_count (s : Sizes n) (P : Multiset (Fin n)) :
    load s P = ∑ i, (P.count i : ℝ) * s i := by
  classical
  unfold load
  rw [Finset.sum_multiset_map_count]
  rw [← Finset.sum_subset (Finset.subset_univ P.toFinset)]
  · simp [nsmul_eq_mul]
  · intro i _ hi
    simp [Multiset.count_eq_zero_of_notMem (by simpa using hi)]

/-- **Weak duality.** Nonnegative prices on which every fitting pattern costs at most `M`
give `∑ p ≤ M c` whenever the LP has cost at most `c`. -/
theorem price_bound (s : Sizes n) {c M : ℝ} (hM : 0 ≤ M) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hfit : ∀ P, Fits s P → load p P ≤ M) (hlp : LPle s c) : ∑ i, p i ≤ M * c := by
  obtain ⟨m, P, x, hx, hP, hc, hcov⟩ := hlp
  calc ∑ i, p i ≤ ∑ i, p i * ∑ j, x j * ((P j).count i : ℝ) := by
        gcongr with i
        exact le_mul_of_one_le_right (hp i) (hcov i)
    _ = ∑ j, x j * load p (P j) := by
        simp_rw [load_eq_sum_count, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, x j * M := by
        gcongr with j
        · exact hx j
        · exact hfit _ (hP j)
    _ = M * ∑ j, x j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ M * c := by gcongr

/-- Volume is a lower bound for the LP. -/
theorem volume_le (s : Sizes n) (hs : ∀ i, 0 ≤ s i) {c : ℝ} (h : LPle s c) : ∑ i, s i ≤ c := by
  simpa using price_bound s zero_le_one s hs (fun P hP => hP) h

/-- Restriction of a pattern along an injection: keep the multiplicity of each retained label. -/
def restrict {m : ℕ} (e : Fin m ↪ Fin n) (P : Multiset (Fin n)) : Multiset (Fin m) :=
  ∑ a : Fin m, P.count (e a) • ({a} : Multiset (Fin m))

lemma count_restrict {m : ℕ} (e : Fin m ↪ Fin n) (P : Multiset (Fin n)) (b : Fin m) :
    (restrict e P).count b = P.count (e b) := by
  classical
  unfold restrict
  rw [Multiset.count_sum']
  simp [Multiset.count_singleton]

/-- Deleting items cannot increase the LP: restrict along an injection `e`. -/
theorem LPle.comap {m : ℕ} {s : Sizes n} (hs : ∀ i, 0 ≤ s i) {c : ℝ} (h : LPle s c)
    (e : Fin m ↪ Fin n) : LPle (s ∘ e) c := by
  classical
  obtain ⟨r, P, x, hx, hP, hc, hcov⟩ := h
  refine ⟨r, fun j => restrict e (P j), x, hx, fun j => ?_, hc, fun a => ?_⟩
  · unfold Fits
    rw [load_eq_sum_count]
    simp_rw [count_restrict, Function.comp]
    calc ∑ a : Fin m, ((P j).count (e a) : ℝ) * s (e a)
        = ∑ i ∈ univ.map e, ((P j).count i : ℝ) * s i := by rw [Finset.sum_map]
      _ ≤ ∑ i, ((P j).count i : ℝ) * s i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hs i))
      _ = load s (P j) := (load_eq_sum_count s _).symm
      _ ≤ 1 := hP j
  · simpa [count_restrict] using hcov (e a)

end Mirup
