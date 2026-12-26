import Mirup.Profile.Defs

/-!
# One discard: `Π(L, 2)` holds exactly for `L ≤ 10`

Ordered charging (`Charging.lean`) is used here in its dual form: the weights
`w τ = f τ - f (τ + 1)` with `f τ = 1 / (τ + 2)` satisfy `(σ + 2) ∑_{τ ≥ σ} w τ = 1` and
`∑ (τ + 1) w τ = ∑ f τ = H_L - 1`.
-/

open Finset

namespace Mirup.Profile

/-- `f τ = 1 / (τ + 2)`. -/
noncomputable def f (τ : ℕ) : ℝ := 1 / ((τ : ℝ) + 2)

/-- Telescoping weights on `range Q`. -/
noncomputable def w (Q τ : ℕ) : ℝ := f τ - (if τ + 1 < Q then f (τ + 1) else 0)

lemma f_pos (τ : ℕ) : 0 < f τ := by unfold f; positivity

lemma f_anti {a b : ℕ} (h : a ≤ b) : f b ≤ f a := by
  unfold f
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (by omega : a + 2 ≤ b + 2)

lemma w_nonneg (Q τ : ℕ) : 0 ≤ w Q τ := by
  unfold w
  split_ifs
  · linarith [f_anti (Nat.le_succ τ)]
  · linarith [f_pos τ]

lemma sum_w_Ico (Q : ℕ) : ∀ k σ, σ + k = Q → 0 < k → ∑ τ ∈ Ico σ Q, w Q τ = f σ := by
  intro k
  induction k with
  | zero => intro σ _ h; omega
  | succ k ih =>
    intro σ hσ _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : Ico (σ + 1) Q = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty, add_zero]
      unfold w; rw [if_neg (by omega)]; ring
    · rw [ih (σ + 1) (by omega) hk]
      unfold w; rw [if_pos (by omega)]; ring

lemma sum_w_mul (Q : ℕ) :
    ∑ τ ∈ range Q, w Q τ * ((τ : ℝ) + 1) = ∑ τ ∈ range Q, f τ := by
  have h1 : ∀ τ ∈ range Q, w Q τ * ((τ : ℝ) + 1) = ∑ _σ ∈ Ico 0 (τ + 1), w Q τ := by
    intro τ _; simp [mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.range_eq_Ico, ← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.mem_Ico] at hσ
  exact sum_w_Ico Q (Q - σ) σ (by omega) (by omega)

/-- The weighted sum of the budgets. -/
lemma harmonic_lt_two {Q : ℕ} (hQ : Q ≤ 9) : ∑ τ ∈ range Q, f τ < 2 := by
  have : ∑ τ ∈ range Q, f τ ≤ ∑ τ ∈ range 9, f τ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hQ)
      (fun τ _ _ => (f_pos τ).le)
  refine this.trans_lt ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, f]
  norm_num

/-- **Charging in dual form.** If no single vector fits, the mass is at most
`∑_{τ < Q} 1 / (τ + 2) = H_{Q+1} - 1`. -/
theorem mass_le_of_no_fit {Q N : ℕ} (v : Fin N → Fin Q → ℕ) (y : Fin N → ℝ)
    (hmono : ∀ j, Monotone (v j)) (hpos : ∀ j, 0 ≤ y j)
    (hbud : ∀ τ, ∑ j, y j * (v j τ : ℝ) ≤ (τ : ℝ) + 1)
    (hno : ∀ j, ∃ τ : Fin Q, (τ : ℕ) + 1 < v j τ) :
    ∑ j, y j ≤ ∑ τ ∈ range Q, f τ := by
  classical
  choose σ hσ using hno
  -- extend to ℕ-indexed coordinates
  let V : Fin N → ℕ → ℝ := fun j τ => if h : τ < Q then (v j ⟨τ, h⟩ : ℝ) else 0
  have key : ∀ j, 1 ≤ ∑ τ ∈ range Q, w Q τ * V j τ := by
    intro j
    have hs := (σ j).2
    calc (1 : ℝ) = ((σ j : ℕ) + 2 : ℝ) * f (σ j) := by
            unfold f; field_simp
      _ = ((σ j : ℕ) + 2 : ℝ) * ∑ τ ∈ Ico (σ j : ℕ) Q, w Q τ := by
            rw [sum_w_Ico Q (Q - σ j) (σ j) (by omega) (by omega)]
      _ = ∑ τ ∈ Ico (σ j : ℕ) Q, w Q τ * ((σ j : ℕ) + 2 : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ τ ∈ Ico (σ j : ℕ) Q, w Q τ * V j τ := by
            apply Finset.sum_le_sum
            intro τ hτ
            rw [Finset.mem_Ico] at hτ
            apply mul_le_mul_of_nonneg_left _ (w_nonneg Q τ)
            simp only [V, dif_pos hτ.2]
            have h1 := hσ j
            have h2 := hmono j (show σ j ≤ (⟨τ, hτ.2⟩ : Fin Q) from Fin.mk_le_mk.mpr hτ.1)
            exact_mod_cast (by omega : (σ j : ℕ) + 2 ≤ v j ⟨τ, hτ.2⟩)
      _ ≤ ∑ τ ∈ range Q, w Q τ * V j τ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro τ; simp [Finset.mem_Ico, Finset.mem_range]
            · intro τ _ _
              apply mul_nonneg (w_nonneg Q τ)
              simp only [V]; split_ifs <;> simp
  have hbudV : ∀ τ ∈ range Q, ∑ j, y j * V j τ ≤ (τ : ℝ) + 1 := by
    intro τ hτ
    rw [Finset.mem_range] at hτ
    simpa [V, dif_pos hτ] using hbud ⟨τ, hτ⟩
  calc ∑ j, y j ≤ ∑ j, y j * ∑ τ ∈ range Q, w Q τ * V j τ := by
        apply Finset.sum_le_sum; intro j _
        exact le_mul_of_one_le_right (hpos j) (key j)
    _ = ∑ τ ∈ range Q, w Q τ * ∑ j, y j * V j τ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ τ ∈ range Q, w Q τ * ((τ : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro τ hτ
        exact mul_le_mul_of_nonneg_left (hbudV τ hτ) (w_nonneg Q τ)
    _ = ∑ τ ∈ range Q, f τ := sum_w_mul Q

/-- **One discard, positive half.** `Π(L, 2)` holds for `L ≤ 10`. -/
theorem pi_two_of_le {L : ℕ} (hL : L ≤ 10) : Pi L 2 := by
  intro N v y hmono _ hpos _ hmass hbud
  by_contra hno
  have hno' : ∀ j, ∃ τ : Fin ((2 - 1) * L - 1), (τ : ℕ) + 1 < v j τ := by
    intro j; by_contra h; push Not at h
    exact hno ⟨{j}, by simp, fun τ => by simpa using h τ⟩
  have := mass_le_of_no_fit v y hmono (fun j => (hpos j).le) hbud hno'
  have h2 := harmonic_lt_two (Q := (2 - 1) * L - 1) (by omega)
  push_cast at hmass
  linarith

/-- **One discard, negative half.** `Π(L, 2)` fails for `L ≥ 11`: the step profiles
`u_σ(τ) = (σ + 2) [σ ≤ τ]` with weights `1 / (σ + 2)`, `σ < 10`. -/
theorem not_pi_two_of_ge {L : ℕ} (hL : 11 ≤ L) : ¬ Pi L 2 := by
  intro h
  set Q := (2 - 1) * L - 1 with hQ
  let v : Fin 10 → Fin Q → ℕ := fun σ τ => if (σ : ℕ) ≤ τ then (σ : ℕ) + 2 else 0
  let y : Fin 10 → ℝ := fun σ => 1 / ((σ : ℝ) + 2)
  have hmono : ∀ σ, Monotone (v σ) := by
    intro σ a b hab
    have hab' : (a : ℕ) ≤ b := hab
    simp only [v]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  obtain ⟨D, hD, hfit⟩ := h 10 v y hmono
    (fun σ τ => by simp only [v]; split_ifs <;> omega)
    (fun σ => by simp only [y]; positivity)
    (fun σ => by
      simp only [y]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg σ.1 : (0:ℝ) ≤ _)])
    (by simp only [y, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num)
    (fun τ => by
      have : ∀ σ : Fin 10, y σ * (v σ τ : ℝ) = if (σ : ℕ) ≤ τ then 1 else 0 := by
        intro σ; simp only [y, v]; split_ifs
        · push_cast; field_simp
        · simp
      simp_rw [this]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have : (univ.filter (fun σ : Fin 10 => (σ : ℕ) ≤ τ)).card ≤ (τ : ℕ) + 1 := by
        calc (univ.filter (fun σ : Fin 10 => (σ : ℕ) ≤ τ)).card
            = ((univ.filter (fun σ : Fin 10 => (σ : ℕ) ≤ τ)).map Fin.valEmbedding).card :=
              (Finset.card_map _).symm
          _ ≤ (range ((τ : ℕ) + 1)).card := by
              apply Finset.card_le_card
              intro x; simp only [Finset.mem_map, mem_filter, mem_univ, true_and,
                Fin.valEmbedding_apply, mem_range]
              rintro ⟨a, ha, rfl⟩; omega
          _ = (τ : ℕ) + 1 := Finset.card_range _
      exact_mod_cast this)
  obtain ⟨σ, rfl⟩ := Finset.card_eq_one.mp (by simpa using hD)
  have hσQ : (σ : ℕ) < Q := by omega
  have := hfit ⟨σ, hσQ⟩
  simp [v] at this

/-- **One discard.** `Π(L, 2)` holds if and only if `L ≤ 10`. -/
theorem pi_two_iff (L : ℕ) : Pi L 2 ↔ L ≤ 10 :=
  ⟨fun h => by by_contra h'; exact not_pi_two_of_ge (by omega) h, pi_two_of_le⟩

end Mirup.Profile
