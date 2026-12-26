import Mirup.BarrierInstance
import Mirup.Deficiency.Theorem

/-!
# Statements made in remarks

* the support of the barrier instance cannot be optimal when all sizes are at least `1/42`;
* clipped savings after deleting labels, and the averaging argument for one full bin;
* the range of the inequality used in case (ii) of the deficiency theorem.
-/

open Finset

namespace Mirup

/-! ## Scope of the barrier -/

namespace BarrierInstance

/-- The pattern `228D`. -/
def newCol (t : Fin 13) : ℕ := [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1].getD t 0

/-- Coefficients, scaled by `17640`, of a cheaper solution that uses `228D`. -/
def newX (j : Fin 14) : ℕ :=
  [20871, 10584, 14700, 14112, 4536, 15680, 15435, 11340, 8820, 14700, 13860, 9606, 13230,
    8820].getD j 0

def newQ (j : Fin 14) (t : Fin 13) : ℕ := if h : (j : ℕ) < 13 then col ⟨j, h⟩ t else newCol t

lemma newX_sum : ∑ j, newX j = 176294 := by decide

lemma newX_demand : ∀ t : Fin 13,
    #(univ.filter fun i => τ i = t) * 17640 = ∑ j, newX j * newQ j t := by decide

/-- **Scope of the barrier.** Take any sizes for the thirteen types for which the thirteen columns
fit and the solution supported on them is optimal. Then `228D` does not fit, and the size of type
`D` is less than `1/42`. -/
theorem scope (ρ : Fin 13 → ℝ) (h0 : ∀ t, 0 ≤ ρ t) (hfit : ∀ j, ∑ t, (col j t : ℝ) * ρ t ≤ 1)
    (hopt : ∀ c, LPle (ρ ∘ τ) c → 88177 / 8820 ≤ c) :
    1 < 2 * ρ 1 + ρ 7 + ρ 12 ∧ ρ 12 < 1 / 42 := by
  have hnew : ∑ t, (newCol t : ℝ) * ρ t = 2 * ρ 1 + ρ 7 + ρ 12 := by
    simp [Fin.sum_univ_succ, newCol]; ring_nf
  have h1 : 1 < 2 * ρ 1 + ρ 7 + ρ 12 := by
    by_contra hc
    push Not at hc
    have h2 : LPle (ρ ∘ τ) (176294 / 17640) := by
      refine lple_of_typeLPle h0 ⟨14, newQ, fun j => (newX j : ℝ) / 17640, fun j => by positivity,
        fun j => ?_, ?_, fun t => ?_⟩
      · unfold newQ
        by_cases h : (j : ℕ) < 13
        · simp only [h, dite_eq_left]; exact hfit _
        · simp only [h, dite_eq_right, not_false_iff]; rw [hnew]; exact hc
      · rw [← Finset.sum_div, ← Nat.cast_sum, newX_sum]; norm_num
      · have h' : (#(univ.filter fun i => τ i = t) : ℝ) * 17640 =
            ∑ j, (newX j : ℝ) * newQ j t := by exact_mod_cast newX_demand t
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        rw [le_div_iff₀ (by norm_num), h']
    have h3 := hopt _ h2
    norm_num at h3
  have h22 : 2 * ρ 1 + 7 * ρ 12 ≤ 1 := by
    have h := hfit 7
    have e : ∑ t, (col 7 t : ℝ) * ρ t = 2 * ρ 1 + 7 * ρ 12 := by
      have hc : ∀ t, col 7 t = [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7].getD t 0 := by decide
      simp only [hc]
      simp [Fin.sum_univ_succ]
    linarith
  have h88 : 7 * ρ 7 + 2 * ρ 10 ≤ 1 := by
    have h := hfit 10
    have e : ∑ t, (col 10 t : ℝ) * ρ t = 7 * ρ 7 + 2 * ρ 10 := by
      have hc : ∀ t, col 10 t = [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 2, 0, 0].getD t 0 := by decide
      simp only [hc]
      simp [Fin.sum_univ_succ]
    linarith
  have := h0 10
  exact ⟨h1, by linarith⟩

end BarrierInstance

namespace Deficiency

variable {n : ℕ}

/-! ## Clipped savings: two comments -/

/-- **Clipped savings after deleting labels.** If a set `D` of labels is deleted, the conclusion
holds for the lightest labels outside `D` as long as `F - #D ≥ 2 t - 1`. -/
theorem clipped_delete {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (w : Fin n → ℝ)
    (U S D : Finset (Fin n)) (L : List (Multiset (Fin n) × ℝ))
    (hx : ∀ p ∈ L, 0 ≤ p.2) (hcard : ∀ p ∈ L, p.1.card = ℓ) (hwt : ∀ p ∈ L, load w p.1 ≤ 1)
    (hU : ∀ p ∈ L, ∀ i ∈ p.1, i ∈ U) (hcov : ∀ i, cov L i ≤ 1)
    (hF : 2 * (t : ℝ) - 1 ≤ cost L - #D)
    (hSU : S ⊆ U \ D) (hSc : #S = t * ℓ) (hlight : ∀ i ∈ S, ∀ j ∈ U \ D, j ∉ S → w i ≤ w j) :
    ∃ g : Fin n → ℕ, (∀ a ∈ S, g a < t) ∧
      ∀ b < t, #(S.filter fun a => g a = b) = ℓ ∧ ∑ a ∈ S.filter (fun a => g a = b), w a ≤ 1 := by
  classical
  set L' := L.filter fun p => decide (∀ d ∈ D, d ∉ p.1) with hL'
  have hmem : ∀ p ∈ L', p ∈ L ∧ ∀ d ∈ D, d ∉ p.1 := fun p hp => by
    simpa [hL', List.mem_filter] using hp
  refine clipped hℓ ht w (U \ D) S L' (fun p hp => hx p (hmem p hp).1)
    (fun p hp => hcard p (hmem p hp).1) (fun p hp => hwt p (hmem p hp).1)
    (fun p hp i hi => mem_sdiff.mpr ⟨hU p (hmem p hp).1 i hi, fun hd => (hmem p hp).2 i hd hi⟩)
    (fun i => (cov_filter_le hx _ i).trans (hcov i)) ?_ hSU hSc hlight
  have h1 := cost_avoid hx D
  have h2 : ∑ d ∈ D, cov L d ≤ #D := by
    simpa using Finset.sum_le_card_nsmul D (cov L) 1 fun d _ => hcov d
  linarith

/-- **One full bin by averaging.** With mass at least one, some pattern in the support is at least
as heavy as the `ℓ` lightest labels. -/
theorem exists_heavy_pattern {ℓ : ℕ} (hℓ : 0 < ℓ) (w : Fin n → ℝ) (U S : Finset (Fin n))
    (L : List (Multiset (Fin n) × ℝ)) (hx : ∀ p ∈ L, 0 ≤ p.2) (hcard : ∀ p ∈ L, p.1.card = ℓ)
    (hU : ∀ p ∈ L, ∀ i ∈ p.1, i ∈ U) (hcov : ∀ i, cov L i ≤ 1) (hF : 1 ≤ cost L)
    (hSU : S ⊆ U) (hSc : #S = ℓ) (hlight : ∀ i ∈ S, ∀ j ∈ U, j ∉ S → w i ≤ w j) :
    ∃ p ∈ L, 0 < p.2 ∧ ∑ i ∈ S, w i ≤ load w p.1 := by
  classical
  by_contra hno
  push Not at hno
  have hne : S.Nonempty := by rw [← Finset.card_pos, hSc]; exact hℓ
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image S w hne
  set c := w i0
  -- the value `∑ᵢ cov i · (w i - c)` computed in two ways
  have hload : ∀ p ∈ L, load (fun i => w i - c) p.1 = load w p.1 - ℓ * c := fun p hp => by
    unfold load
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard p hp,
      nsmul_eq_mul]
  have hcovU : ∀ i, i ∉ U → cov L i = 0 := fun i hi => by
    unfold cov
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    simp [Multiset.count_eq_zero.mpr fun h => hi (hU p hp i h)]
  have hlow : ∑ i ∈ S, (w i - c) ≤ ∑ i, cov L i * (w i - c) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
    have h1 : ∑ i ∈ S, (w i - c) ≤ ∑ i ∈ univ.filter (fun i => i ∈ S), cov L i * (w i - c) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_le_sum fun i hi => ?_
      have := hmax i hi; have := hcov i
      nlinarith
    have h2 : 0 ≤ ∑ i ∈ univ.filter (fun i => i ∉ S), cov L i * (w i - c) := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hiS := (mem_filter.mp hi).2
      by_cases hiU : i ∈ U
      · exact mul_nonneg (cov_nonneg hx i) (sub_nonneg.mpr (hlight i0 hi0 i hiU hiS))
      · simp [hcovU i hiU]
    linarith
  have hSsum : ∑ i ∈ S, (w i - c) = ∑ i ∈ S, w i - ℓ * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
  have hneg : ∑ i ∈ S, (w i - c) ≤ 0 :=
    Finset.sum_nonpos fun i hi => sub_nonpos.mpr (hmax i hi)
  rw [sum_cov_mul] at hlow
  -- every pattern with positive weight is strictly lighter
  have key : ∀ M : List (Multiset (Fin n) × ℝ), (∀ p ∈ M, p ∈ L) →
      (M.map fun p => p.2 * load (fun i => w i - c) p.1).sum ≤
        cost M * ∑ i ∈ S, (w i - c) ∧
      (0 < cost M → (M.map fun p => p.2 * load (fun i => w i - c) p.1).sum <
        cost M * ∑ i ∈ S, (w i - c)) := by
    intro M
    induction M with
    | nil => intro _; simp [cost]
    | cons p M ih =>
      intro hM
      obtain ⟨h1, h2⟩ := ih fun q hq => hM q (by simp [hq])
      have hp := hM p (by simp)
      have hp0 := hx p hp
      have hl := hload p hp
      simp only [cost, List.map_cons, List.sum_cons] at h1 h2 ⊢
      rcases hp0.eq_or_lt with h | h
      · rw [← h]; simp only [zero_mul, zero_add]; exact ⟨h1, h2⟩
      · have h3 : p.2 * load (fun i => w i - c) p.1 < p.2 * ∑ i ∈ S, (w i - c) := by
          refine mul_lt_mul_of_pos_left ?_ h
          rw [hl, hSsum]; linarith [hno p hp h]
        rw [add_mul]
        exact ⟨by linarith, fun _ => by linarith⟩
  have h := (key L fun p hp => hp).2 (by linarith)
  nlinarith

/-! ## Where `1/3` comes from -/

/-- The smaller root of `x² - 3 x + 1`. -/
noncomputable def ratio : ℝ := (3 - √5) / 2

lemma ratio_root : ratio ^ 2 - 3 * ratio + 1 = 0 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold ratio; nlinarith

lemma ratio_lt : ratio < 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : 0 ≤ √5 := Real.sqrt_nonneg 5
  unfold ratio; nlinarith

/-- **The inequality of case (ii).** It holds for every deficiency `q ≤ ρ k`, where
`ρ = (3 - √5)/2 ≈ 0.38`, and `ρ` is best possible: for `α > ρ` and large `k` it fails for all
`q` with `α k ≤ q ≤ k`. -/
theorem case_two_range :
    (∀ k q : ℝ, 1 ≤ k → 0 ≤ q → q ≤ ratio * k → (k - 1) * (q - 1) ≤ (k - q) ^ 2) ∧
    (∀ α : ℝ, ratio < α → ∃ K : ℝ, ∀ k q : ℝ, K ≤ k → α * k ≤ q → q ≤ k →
      (k - q) ^ 2 < (k - 1) * (q - 1)) := by
  have hr := ratio_root
  have hr1 := ratio_lt
  constructor
  · intro k q hk hq hqk
    -- `k² - 3 k q + q² = (ρ k - q) ((3 - ρ) k - q)`
    have h1 : 0 ≤ (ratio * k - q) * ((3 - ratio) * k - q) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    have h2 : (ratio * k - q) * ((3 - ratio) * k - q) =
        k ^ 2 - 3 * k * q + q ^ 2 - (ratio ^ 2 - 3 * ratio + 1) * k ^ 2 := by ring
    rw [h2, hr] at h1
    nlinarith
  · intro α hα
    by_cases hα1 : 1 < α
    · refine ⟨1, fun k q hk h1 h2 => ?_⟩
      nlinarith
    push Not at hα1
    -- `δ = -(α² - 3 α + 1) > 0`
    have hδ : 0 < 3 * α - 1 - α ^ 2 := by nlinarith
    refine ⟨max 1 (3 / (3 * α - 1 - α ^ 2)), fun k q hk h1 h2 => ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk2 : 3 ≤ k * (3 * α - 1 - α ^ 2) := by
      have := (le_max_right _ _).trans hk
      rwa [div_le_iff₀ hδ] at this
    -- `q ↦ q² - 3 k q` decreases on `q ≤ k`
    have h3 : q ^ 2 - 3 * k * q ≤ (α * k) ^ 2 - 3 * k * (α * k) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by nlinarith : (0 : ℝ) ≤ 3 * k - q - α * k)]
    nlinarith

end Deficiency

end Mirup
