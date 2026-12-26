import Mirup.BarrierData
import Mirup.Paper.Corollaries
import Mirup.Harmonic

/-!
# The barrier instance

We prove `LP = 88177/8820`, `OPT = 10`, that no eleven supported columns accommodate all
items, and that twelve do. The violation of `Π(9,3)` is `Mirup.Profile.not_pi_nine_three`.
-/

open Finset

namespace Mirup.BarrierInstance

lemma σ_nonneg (t : Fin 13) : 0 ≤ σ t := by unfold σ; positivity

lemma volume : ∑ i, s i = 88177 / 8820 := by
  simp only [s, Function.comp, σ, ← Finset.sum_div]
  rw [← Nat.cast_sum (R := ℝ), volume_nat]
  norm_num

lemma lp_upper : LPle s (88177 / 8820) := by
  refine lple_of_typeLPle σ_nonneg ⟨13, col, fun j => (X j : ℝ) / 17640, fun j => by positivity,
    fun j => ?_, ?_, fun t => ?_⟩
  · simp only [σ, mul_div_assoc', ← Finset.sum_div]
    rw [div_le_one (by norm_num)]
    exact_mod_cast (col_full j).le
  · rw [← Finset.sum_div, ← Nat.cast_sum, X_sum]; norm_num
  · have h := demand t
    have h' : (#(univ.filter fun i => τ i = t) : ℝ) * 17640 = ∑ j, (X j : ℝ) * col j t := by
      exact_mod_cast h
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ (by norm_num), h']

/-- **Barrier instance, LP value.** -/
theorem lp_iff (c : ℝ) : LPle s c ↔ 88177 / 8820 ≤ c := by
  constructor
  · intro h
    rw [← volume]
    exact volume_le s (fun i => σ_nonneg _) h
  · intro h
    exact lp_upper.mono h


/-- The LP solution is basic, with all coefficients in `(0, 1)`: the thirteen columns are linearly
independent and exactly full, and the coefficients meet every demand with equality. -/
theorem basic_solution :
    LinearIndependent ℝ (fun j t => (col j t : ℝ)) ∧ (∀ j, ∑ t, (col j t : ℝ) * σ t = 1) ∧
      ∃ x : Fin 13 → ℝ, (∀ j, 0 < x j ∧ x j < 1) ∧ ∑ j, x j = 88177 / 8820 ∧
        ∀ t, ∑ j, x j * col j t = #(univ.filter fun i => τ i = t) := by
  refine ⟨?_, fun j => ?_, fun j => (X j : ℝ) / 17640, fun j => ?_, ?_, fun t => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ t, (∑ j, g j * (col j t : ℝ)) * (inv t i : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrFun hg t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this, zero_mul]
    simp only [Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ j, ∑ t, g j * (col j t : ℝ) * (inv t i : ℝ) = g j * if j = i then 17640 else 0 := by
      intro j
      have h3 : ∑ t, (col j t : ℝ) * (inv t i : ℝ) = if j = i then 17640 else 0 := by
        exact_mod_cast col_inv j i
      rw [← h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    linarith
  · simp only [σ, mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by norm_num)]
    exact_mod_cast col_full j
  · have h := X_range j
    have h1 : (0 : ℝ) < X j := by exact_mod_cast h.1
    have h2 : (X j : ℝ) < 17640 := by exact_mod_cast h.2
    exact ⟨by positivity, by rw [div_lt_one (by norm_num)]; exact h2⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, X_sum]; norm_num
  · have h' : (#(univ.filter fun i => τ i = t) : ℝ) * 17640 = ∑ j, (X j : ℝ) * col j t := by
      exact_mod_cast demand t
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← h', mul_div_cancel_right₀ _ (by norm_num)]

/-- **Barrier instance, optimum.** `OPT = 10`. -/
theorem packs_ten : Packs s 10 := by
  refine ⟨bin, fun b => ?_⟩
  simp only [s, Function.comp, σ, ← Finset.sum_div]
  rw [← Nat.cast_sum (R := ℝ), div_le_one (by norm_num)]
  exact_mod_cast bins_fit b

theorem not_packs_nine : ¬ Packs s 9 := by
  intro h
  have := (lp_iff 9).mp (Harmonic.lple_of_packs h)
  norm_num at this

/-! ## Eleven columns do not accommodate the items; twelve do -/

lemma mem_comps : ∀ (r k : ℕ) (v : List ℕ), v.length = r → v.sum = k → v ∈ comps k r := by
  intro r
  induction r with
  | zero =>
    intro k v hl hs
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [comps, ← hs]
  | succ r ih =>
    intro k v hl hs
    obtain ⟨a, v, rfl⟩ : ∃ a v', v = a :: v' := by
      cases v with
      | nil => simp at hl
      | cons a v' => exact ⟨a, v', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons] at hl hs
    simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, by omega, v, ih _ _ hl (by omega), rfl⟩

set_option trustEvalAsAxioms true in
/-- Every multiset of eleven supported columns violates a prefix inequality. -/
theorem eleven_accepted : (comps 11 13).all violates = true := by native_decide

/-- **Barrier instance, eleven columns.** No eleven supported columns, repetitions allowed,
accommodate all items. -/
theorem not_accom_eleven (cols : Fin 11 → Fin 13) :
    ¬ Slots.Accom τ (fun c => col (cols c)) := by
  classical
  intro h
  have hP := (Slots.accom_iff τ _).mp h
  let v : List ℕ := List.ofFn fun j : Fin 13 => #(univ.filter fun c => cols c = j)
  have hv : ∀ j : Fin 13, v.getD j 0 = #(univ.filter fun c => cols c = j) := by
    intro j; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
  have hmem : v ∈ comps 11 13 := by
    refine mem_comps 13 11 v (by simp [v]) ?_
    simp only [v, List.sum_ofFn]
    have := Finset.card_eq_sum_card_fiberwise (f := cols) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simpa using this.symm
  have hviol := List.all_eq_true.mp eleven_accepted v hmem
  simp only [violates, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hviol
  obtain ⟨i0, hi0, hi⟩ := hviol
  let i : Fin 13 := ⟨i0, hi0⟩
  replace hi : ∑ j : Fin 13, v.getD j 0 * P j i < D i := by
    rw [D_eq]
    simp only [P_eq]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    rw [← List.map_coe_finRange_eq_range, List.map_map] at hi
    exact hi
  have hPi := hP i
  have : ∑ c, ∑ t ∈ univ.filter (· ≤ i), col (cols c) t = ∑ j : Fin 13, v.getD j 0 * P j i := by
    simp only [hv, P]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cols) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
      smul_eq_mul]
  rw [this] at hPi
  exact absurd hPi (not_le.mpr hi)

/-- **Barrier instance, twelve columns.** Twelve supported columns accommodate all items. -/
theorem accom_twelve : Slots.Accom τ (fun c => col (twelve c)) :=
  (Slots.accom_iff τ _).mpr twelve_prefix

end Mirup.BarrierInstance
