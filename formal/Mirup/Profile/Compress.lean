import Mirup.Profile.Defs

/-!
# Compression and monotonicity of `Π(L, r)` in `L`
-/

open Finset

namespace Mirup.Profile

lemma card_le_of_mass {N r : ℕ} (y : Fin N → ℝ) (hy1 : ∀ j, y j ≤ 1) (hr : (r : ℝ) ≤ ∑ j, y j) :
    r ≤ N := by
  have : ∑ j, y j ≤ N := by
    calc ∑ j, y j ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => hy1 j
      _ = N := by simp
  exact_mod_cast hr.trans this

/-- **Compression.** Prefix-count columns `B i j` (nondecreasing in the row `i`,
at most `L`) with weights `y ∈ (0,1]` of mass at least `r` and integer budgets
`E i ≥ ∑ j, y j * B i j`: if `Π(L, r)` holds, some `r - 1` columns can be discarded. -/
theorem compressN {L r d m : ℕ} (hPi : PiN L r m) (B : Fin d → Fin m → ℕ)
    (hBmono : ∀ j, Monotone (fun i => B i j)) (hBL : ∀ i j, B i j ≤ L)
    (y : Fin m → ℝ) (hy0 : ∀ j, 0 < y j) (hy1 : ∀ j, y j ≤ 1) (hr : (r : ℝ) ≤ ∑ j, y j)
    (E : Fin d → ℕ) (hE : ∀ i, ∑ j, y j * (B i j : ℝ) ≤ E i) :
    ∃ D : Finset (Fin m), D.card = r - 1 ∧ ∀ i, ∑ j ∈ D, B i j ≤ E i := by
  classical
  set Q := (r - 1) * L - 1
  -- rows whose surplus is within the budget `τ + 1`
  let F : Fin Q → Finset (Fin d) := fun τ => univ.filter (fun i => E i ≤ (τ : ℕ) + 1)
  let v : Fin m → Fin Q → ℕ := fun j τ => (F τ).sup (fun i => B i j)
  -- on a nonempty `F τ` the supremum is attained at its largest row, for every column
  have hsup : ∀ τ, (F τ).Nonempty → ∃ i ∈ F τ, ∀ j, v j τ = B i j := by
    intro τ hne
    refine ⟨(F τ).max' hne, (F τ).max'_mem hne, fun j => ?_⟩
    apply le_antisymm
    · exact Finset.sup_le fun i hi => hBmono j ((F τ).le_max' i hi)
    · exact Finset.le_sup (f := fun i => B i j) ((F τ).max'_mem hne)
  obtain ⟨D, hD, hfit⟩ := hPi v y
    (fun j a b hab => Finset.sup_mono (fun i hi => by
      simp only [F, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.trans (by have : (a : ℕ) ≤ b := hab; omega)))
    (fun j τ => Finset.sup_le fun i _ => hBL i j) hy0 hy1 hr
    (fun τ => by
      rcases (F τ).eq_empty_or_nonempty with he | hne
      · simp [v, he]; positivity
      · obtain ⟨i, hi, hv⟩ := hsup τ hne
        simp only [hv]
        refine (hE i).trans ?_
        simp only [F, mem_filter, mem_univ, true_and] at hi
        exact_mod_cast hi)
  refine ⟨D, hD, fun i => ?_⟩
  by_cases h0 : E i = 0
  · -- zero surplus forces zero entries
    have hz : ∀ j, B i j = 0 := by
      intro j
      by_contra hj
      have hpos : 0 < y j * (B i j : ℝ) :=
        mul_pos (hy0 j) (by exact_mod_cast Nat.pos_of_ne_zero hj)
      have : 0 < ∑ j, y j * (B i j : ℝ) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => y j * (B i j : ℝ))
          (fun j _ => mul_nonneg (hy0 j).le (Nat.cast_nonneg _)) (mem_univ j))
      have := this.trans_le (hE i); rw [h0] at this; simp at this
    simp [hz, h0]
  · by_cases hQ : E i ≤ Q
    · let τ : Fin Q := ⟨E i - 1, by omega⟩
      have hmem : i ∈ F τ := by simp [F, τ]; omega
      calc ∑ j ∈ D, B i j ≤ ∑ j ∈ D, v j τ :=
            Finset.sum_le_sum fun j _ => Finset.le_sup (f := fun i => B i j) hmem
        _ ≤ (τ : ℕ) + 1 := hfit τ
        _ = E i := by simp [τ]; omega
    · calc ∑ j ∈ D, B i j ≤ ∑ _j ∈ D, L := Finset.sum_le_sum fun j _ => hBL i j
        _ = (r - 1) * L := by simp [hD]
        _ ≤ E i := by omega

/-- **Compression**, with `Π(L, r)` for all numbers of profiles. -/
theorem compress {L r d m : ℕ} (hPi : Pi L r) (B : Fin d → Fin m → ℕ)
    (hBmono : ∀ j, Monotone (fun i => B i j)) (hBL : ∀ i j, B i j ≤ L)
    (y : Fin m → ℝ) (hy0 : ∀ j, 0 < y j) (hy1 : ∀ j, y j ≤ 1) (hr : (r : ℝ) ≤ ∑ j, y j)
    (E : Fin d → ℕ) (hE : ∀ i, ∑ j, y j * (B i j : ℝ) ≤ E i) :
    ∃ D : Finset (Fin m), D.card = r - 1 ∧ ∀ i, ∑ j ∈ D, B i j ≤ E i :=
  compressN (hPi.toN m) B hBmono hBL y hy0 hy1 hr E hE

/-- Extending profiles constantly: `Π(L + 1, r)` implies `Π(L, r)`. -/
theorem pi_mono {L r : ℕ} (h : Pi (L + 1) r) : Pi L r := by
  classical
  intro N v y hmono hvL hy0 hy1 hr hbud
  rcases Nat.eq_zero_or_pos ((r - 1) * L - 1) with hQ0 | hQpos
  · -- no coordinates: any `r - 1` indices work
    have hN := card_le_of_mass y hy1 hr
    obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N)))
      (n := r - 1) (by simp; omega)
    exact ⟨D, hD, fun τ => absurd τ.2 (by omega)⟩
  have hQle : (r - 1) * L - 1 ≤ (r - 1) * (L + 1) - 1 := by
    have : (r - 1) * L ≤ (r - 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  let cl : Fin ((r - 1) * (L + 1) - 1) → Fin ((r - 1) * L - 1) :=
    fun τ => ⟨min (τ : ℕ) ((r - 1) * L - 1 - 1), by omega⟩
  have hcl : Monotone cl := fun a b hab => by
    show min (a : ℕ) _ ≤ min (b : ℕ) _
    have : (a : ℕ) ≤ b := hab
    omega
  have hclle : ∀ τ, ((cl τ : ℕ) : ℝ) ≤ ((τ : ℕ) : ℝ) := fun τ => by
    exact_mod_cast (min_le_left _ _)
  obtain ⟨D, hD, hfit⟩ := h N (fun j τ => v j (cl τ)) y
    (fun j a b hab => hmono j (hcl hab)) (fun j τ => Nat.le_succ_of_le (hvL j _)) hy0 hy1
    (by exact_mod_cast hr)
    (fun τ => (hbud (cl τ)).trans (by linarith [hclle τ]))
  refine ⟨D, hD, fun τ => ?_⟩
  have := hfit ⟨τ, by omega⟩
  have hc : cl ⟨τ, by omega⟩ = τ := by
    ext; simp only [cl]; omega
  simpa [hc] using this

theorem pi_anti {L L' r : ℕ} (hLL : L ≤ L') (h : Pi L' r) : Pi L r := by
  induction hLL with
  | refl => exact h
  | step _ ih => exact ih (pi_mono ‹_›)

end Mirup.Profile
