import Mirup.Slots
import Mirup.TypeLP
import Mirup.Paper.Corollaries

/-!
# The harmonic instance

Type `t : Fin 10` has size `1/(t+2)` and demand `t+1`, so there are `55` items.
We prove:
* `LPle s c ↔ 221209/27720 ≤ c` (the LP value is `11 - H₁₁`);
* `Packs s 8` and `¬ Packs s 7` (so `OPT = 8 = ⌈LP⌉`);
* any family of supported columns (column `j` holds `j+2` items of type `j`) that
  accommodates all items has at least ten members.
-/

open Finset

namespace Mirup.Harmonic

/-- Types of the `55` items, listed type by type. -/
def typeList : List (Fin 10) :=
  [0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6,
   7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

lemma typeList_length : typeList.length = 55 := rfl

/-- The type of each item. -/
def τ (i : Fin 55) : Fin 10 := typeList[i.1]'(by rw [typeList_length]; exact i.2)

/-- Size of type `t`. -/
noncomputable def σ (t : Fin 10) : ℝ := 1 / ((t : ℝ) + 2)

/-- Item sizes. -/
noncomputable def s : Sizes 55 := σ ∘ τ

/-- Integer sizes on the common denominator `27720`. -/
def w (t : Fin 10) : ℕ := 27720 / ((t : ℕ) + 2)

lemma w_spec : ∀ t : Fin 10, w t * ((t : ℕ) + 2) = 27720 := by decide

lemma σ_eq (t : Fin 10) : σ t = (w t : ℝ) / 27720 := by
  have h := w_spec t
  have hw : (w t : ℝ) * ((t : ℝ) + 2) = 27720 := by exact_mod_cast h
  have h2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  rw [σ, div_eq_div_iff h2 (by norm_num)]
  linarith

lemma σ_pos (t : Fin 10) : 0 < σ t := by unfold σ; positivity

lemma σ_anti : Antitone σ := by
  intro a b hab
  unfold σ
  have : (a : ℝ) ≤ b := by exact_mod_cast hab
  gcongr

lemma demand : ∀ t : Fin 10, #(univ.filter fun i => τ i = t) = (t : ℕ) + 1 := by decide

lemma prefix_demand :
    ∀ t : Fin 10, #(univ.filter fun i => τ i ≤ t) * 2 = ((t : ℕ) + 1) * ((t : ℕ) + 2) := by
  decide

lemma volume_nat : ∑ i, w (τ i) = 221209 := by decide

lemma volume : ∑ i, s i = 221209 / 27720 := by
  simp only [s, Function.comp, σ_eq, ← Finset.sum_div]
  rw [← Nat.cast_sum (R := ℝ), volume_nat]
  norm_num

/-! ## The LP value -/

lemma lp_upper : LPle s (221209 / 27720) := by
  refine lple_of_typeLPle (fun t => (σ_pos t).le) ⟨10, fun j t => if t = j then (j : ℕ) + 2 else 0,
    fun j => ((j : ℝ) + 1) / ((j : ℝ) + 2), fun j => by positivity, fun j => ?_, ?_, fun t => ?_⟩
  · simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
      if_true, σ]
    push_cast
    rw [mul_one_div, div_self (by positivity)]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  · rw [demand t]
    simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ,
      if_true]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]

/-- **Harmonic instance, LP value.** `LP = 11 - H₁₁ = 221209/27720`. -/
theorem lp_iff (c : ℝ) : LPle s c ↔ 221209 / 27720 ≤ c := by
  constructor
  · intro h
    rw [← volume]
    exact volume_le s (fun i => (σ_pos _).le) h
  · intro h
    exact lp_upper.mono h

/-! ## The optimum -/

/-- Bin of each item in an eight-bin packing. -/
def binList : List (Fin 8) :=
  [5, 5, 1, 4, 3, 0, 7, 4, 3, 1, 7, 7, 6, 5, 1, 7, 6, 6, 4, 3, 2, 7, 6, 4, 3, 2, 2, 0, 6, 6,
   2, 2, 1, 0, 0, 0, 7, 6, 6, 4, 3, 2, 2, 0, 0, 7, 4, 4, 3, 3, 2, 2, 1, 1, 0]

def bin (i : Fin 55) : Fin 8 := binList[i.1]'(by have : binList.length = 55 := rfl; omega)

lemma bins_fit : ∀ b : Fin 8, ∑ i ∈ univ.filter (fun i => bin i = b), w (τ i) ≤ 27720 := by
  decide

theorem packs_eight : Packs s 8 := by
  refine ⟨bin, fun b => ?_⟩
  simp only [s, Function.comp, σ_eq, ← Finset.sum_div]
  rw [← Nat.cast_sum (R := ℝ), div_le_one (by norm_num)]
  exact_mod_cast bins_fit b

/-- A packing into `H` bins is an LP solution of cost `H`. -/
theorem lple_of_packs {n : ℕ} {s : Sizes n} {H : ℕ} (h : Packs s H) : LPle s H := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨H, fun b => (univ.filter fun i => f i = b).val, fun _ => 1, fun _ => zero_le_one,
    fun b => ?_, by simp, fun i => ?_⟩
  · unfold Fits load
    simpa [Finset.sum_eq_multiset_sum] using hf b
  · rw [Finset.sum_eq_single (f i)]
    · simp [Multiset.count_eq_one_of_mem (univ.filter fun i' => f i' = f i).nodup]
    · intro b _ hb
      simp [Multiset.count_eq_zero, Ne.symm hb]
    · simp

theorem not_packs_seven : ¬ Packs s 7 := by
  intro h
  have := (lp_iff 7).mp (lple_of_packs h)
  norm_num at this

/-! ## Ten columns are needed -/

/-- Column `j` of the basic solution: `j+2` items of type `j`. -/
def col (j : Fin 10) : Fin 10 → ℕ := fun t => if t = j then (j : ℕ) + 2 else 0

lemma col_fits (j : Fin 10) : ∑ t, (col j t : ℝ) * σ t = 1 := by
  simp only [col, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
    if_true, σ]
  push_cast
  rw [mul_one_div, div_self (by positivity)]

lemma col_prefix (a i : Fin 10) :
    ∑ t ∈ univ.filter (· ≤ i), col a t = if a ≤ i then (a : ℕ) + 2 else 0 := by
  unfold col
  rw [Finset.sum_ite_eq']
  simp

lemma abel : ∀ a i : Fin 10,
    (if a ≤ i then (a : ℕ) + 2 else 0) + #(univ.filter fun u : Fin 10 => a ≤ u ∧ u < i) =
      if a ≤ i then (i : ℕ) + 2 else 0 := by decide

lemma tri : ∀ i : Fin 10, (∑ u ∈ univ.filter (· < i), ((u : ℕ) + 1)) * 2 = (i : ℕ) * ((i : ℕ) + 1) := by
  decide

/-- **Harmonic instance, columns.** Any family of supported columns that accommodates all items
has at least ten members, even with repetitions. -/
theorem ten_columns {m : ℕ} (cols : Fin m → Fin 10) (h : Slots.Accom τ (fun c => col (cols c))) :
    10 ≤ m := by
  classical
  have hP := (Slots.accom_iff τ _).mp h
  let N : Fin 10 → ℕ := fun i => #(univ.filter fun c => cols c ≤ i)
  let S : Fin 10 → ℕ := fun i => ∑ c, if cols c ≤ i then (cols c : ℕ) + 2 else 0
  have hS : ∀ i : Fin 10, ((i : ℕ) + 1) * ((i : ℕ) + 2) ≤ 2 * S i := by
    intro i
    have := hP i
    simp only [col_prefix] at this
    have h2 := prefix_demand i
    show _ ≤ 2 * ∑ c, _
    omega
  have hid : ∀ i : Fin 10, S i + ∑ u ∈ univ.filter (· < i), N u = ((i : ℕ) + 2) * N i := by
    intro i
    have e1 : ∑ u ∈ univ.filter (· < i), N u =
        ∑ c, #(univ.filter fun u : Fin 10 => cols c ≤ u ∧ u < i) := by
      simp only [N, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : u < i <;> by_cases h2 : cols c ≤ u <;> simp [h1, h2]
    have e2 : ((i : ℕ) + 2) * N i = ∑ c, if cols c ≤ i then (i : ℕ) + 2 else 0 := by
      simp only [N, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => abel (cols c) i
  have key : ∀ k (i : Fin 10), (i : ℕ) = k → (i : ℕ) + 1 ≤ N i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hik
    by_contra hlt
    push Not at hlt
    have hlow : ∑ u ∈ univ.filter (· < i), ((u : ℕ) + 1) ≤ ∑ u ∈ univ.filter (· < i), N u :=
      Finset.sum_le_sum fun u hu => ih u (by simp at hu; omega) u rfl
    have h1 := hS i
    have h2 := hid i
    have h3 := tri i
    have h4 : ((i : ℕ) + 2) * N i ≤ ((i : ℕ) + 2) * (i : ℕ) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h9 := key 9 9 rfl
  have : N 9 ≤ m := by simpa using Finset.card_le_univ (univ.filter fun c => cols c ≤ 9)
  simp at h9
  omega

end Mirup.Harmonic
