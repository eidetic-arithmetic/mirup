import Mirup.TypeLP
import Mirup.Deficiency.Balance

/-!
# Clipped savings

Fractional patterns of length `ℓ` and weight at most `1`, of total mass `F ≥ 2t - 1`, covering
every label at most once, let the `t ℓ` lightest labels be split into `t` sets of `ℓ` labels,
each of weight at most `1`. Repetitions inside patterns are allowed.

Patterns are a weighted list `L` as in `Mirup.TypeLP`; `U` is the set of available labels.
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

/-- Coverage as a sum of pattern sums: `∑ᵢ cov L i · z i = ∑_P x_P · z(P)`. -/
lemma sum_cov_mul (L : List (Multiset (Fin n) × ℝ)) (z : Fin n → ℝ) :
    ∑ i, cov L i * z i = (L.map fun p => p.2 * load z p.1).sum := by
  induction L with
  | nil => simp [cov]
  | cons p L ih =>
    simp only [cov, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, load_eq_sum_count, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma list_sum_le {L : List (Multiset (Fin n) × ℝ)} {f g : Multiset (Fin n) × ℝ → ℝ}
    (h : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- A pattern of length `ℓ` and weight at most `1` has clipped savings at least `R`. -/
lemma pattern_savings {ℓ : ℕ} (w : Fin n → ℝ) (c R : ℝ) (hR : R = (ℓ : ℝ) * c - 1) (hR0 : 0 ≤ R)
    (P : Multiset (Fin n)) (hcard : P.card = ℓ) (hw : load w P ≤ 1) :
    R ≤ load (fun i => min R (max (c - w i) 0)) P := by
  unfold load
  by_cases hbig : ∃ i ∈ P, R ≤ c - w i
  · obtain ⟨i, hi, hRi⟩ := hbig
    obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 : min R (max (c - w i) 0) = R := min_eq_left (le_max_of_le_left hRi)
    have h2 : 0 ≤ (P'.map fun i => min R (max (c - w i) 0)).sum :=
      Multiset.sum_nonneg fun x hx => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
        exact le_min hR0 (le_max_right _ _)
    linarith
  · push Not at hbig
    have : (P.map fun i => c - w i).sum ≤ (P.map fun i => min R (max (c - w i) 0)).sum :=
      Multiset.sum_map_le_sum_map _ _ fun i hi =>
        le_min (hbig i hi).le (le_max_left _ _)
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard,
      nsmul_eq_mul] at this
    unfold load at hw
    linarith

/-- **Clipped savings.** -/
theorem clipped {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (w : Fin n → ℝ) (U S : Finset (Fin n))
    (L : List (Multiset (Fin n) × ℝ))
    (hx : ∀ p ∈ L, 0 ≤ p.2) (hcard : ∀ p ∈ L, p.1.card = ℓ) (hwt : ∀ p ∈ L, load w p.1 ≤ 1)
    (hU : ∀ p ∈ L, ∀ i ∈ p.1, i ∈ U) (hcov : ∀ i, cov L i ≤ 1)
    (hF : 2 * (t : ℝ) - 1 ≤ cost L)
    (hSU : S ⊆ U) (hSc : #S = t * ℓ) (hlight : ∀ i ∈ S, ∀ j ∈ U, j ∉ S → w i ≤ w j) :
    ∃ g : Fin n → ℕ, (∀ a ∈ S, g a < t) ∧
      ∀ b < t, #(S.filter fun a => g a = b) = ℓ ∧ ∑ a ∈ S.filter (fun a => g a = b), w a ≤ 1 := by
  classical
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hSc]; positivity
  set c := S.sup' hne w with hc
  have hwc : ∀ i ∈ S, w i ≤ c := fun i hi => Finset.le_sup' w hi
  obtain ⟨i0, hi0S, hi0⟩ := Finset.exists_mem_eq_sup' hne w
  set R := (ℓ : ℝ) * c - 1 with hRdef
  -- a group of `ℓ` labels of `S` weighs at most `ℓ c`
  have hgrp : ∀ G ⊆ S, #G = ℓ → ∑ a ∈ G, w a ≤ ℓ * c := fun G hG hGc => by
    calc ∑ a ∈ G, w a ≤ ∑ a ∈ G, c := Finset.sum_le_sum fun a ha => hwc a (hG ha)
      _ = ℓ * c := by rw [Finset.sum_const, hGc, nsmul_eq_mul]
  by_cases hR : R ≤ 0
  · obtain ⟨g, hg, hgb⟩ := deal (m := t) (ℓ := ℓ) (c := 0) S (fun _ => (0 : ℝ)) ht hSc le_rfl
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    refine ⟨g, hg, fun b hb => ⟨(hgb b hb).1, ?_⟩⟩
    have := hgrp _ (Finset.filter_subset _ _) (hgb b hb).1
    linarith
  push Not at hR
  set z : Fin n → ℝ := fun i => min R (max (c - w i) 0) with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => le_min hR.le (le_max_right _ _)
  have hzR : ∀ i, z i ≤ R := fun i => min_le_left _ _
  have hzS : ∀ i ∈ S, z i ≤ c - w i := fun i hi => by
    have h := hwc i hi
    calc z i ≤ max (c - w i) 0 := min_le_right _ _
      _ = c - w i := max_eq_left (by linarith)
  -- total savings on `S`
  have hcov0 : ∀ i, i ∉ U → cov L i = 0 := by
    intro i hi
    unfold cov
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have : p.1.count i = 0 := Multiset.count_eq_zero.mpr fun h => hi (hU p hp i h)
    simp [this]
  have hcovnn : ∀ i, 0 ≤ cov L i := fun i => by
    unfold cov
    exact List.sum_nonneg fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hx p hp) (Nat.cast_nonneg _)
  have hzoff : ∀ i, i ∉ S → cov L i * z i = 0 := by
    intro i hi
    by_cases hiU : i ∈ U
    · have : w i0 ≤ w i := hlight i0 hi0S i hiU hi
      have : z i = 0 := by
        simp only [z]
        rw [max_eq_right (by have hci : c = w i0 := hc.trans hi0; linarith)]
        exact min_eq_right hR.le
      simp [this]
    · simp [hcov0 i hiU]
  have hsave : cost L * R ≤ ∑ i ∈ S, z i := by
    calc cost L * R = (L.map fun p => p.2 * R).sum := by
          unfold cost
          rw [List.sum_map_mul_right]
      _ ≤ (L.map fun p => p.2 * load z p.1).sum :=
          list_sum_le fun p hp => mul_le_mul_of_nonneg_left
            (pattern_savings w c R hRdef hR.le p.1 (hcard p hp) (hwt p hp)) (hx p hp)
      _ = ∑ i, cov L i * z i := (sum_cov_mul L z).symm
      _ = ∑ i ∈ S, cov L i * z i := by
          rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzoff i hi]
      _ ≤ ∑ i ∈ S, z i := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_left (hz0 i) (hcov i)
  -- deal `S` by savings
  obtain ⟨g, hg, hgb⟩ := deal (m := t) (ℓ := ℓ) S z ht hSc hR.le (fun i _ => hzR i)
    (fun i _ => hz0 i)
  refine ⟨g, hg, fun b hb => ⟨(hgb b hb).1, ?_⟩⟩
  set G := S.filter fun a => g a = b
  have hlow := (hgb b hb).2.2
  have htR : (t : ℝ) * R ≤ t * ∑ a ∈ G, z a := by
    have : ((t : ℝ) - 1) * R ≤ cost L * R - t * R := by nlinarith
    nlinarith
  have hGz : R ≤ ∑ a ∈ G, z a := le_of_mul_le_mul_left htR (by exact_mod_cast ht)
  have hGw : ∑ a ∈ G, w a ≤ ∑ a ∈ G, (c - z a) :=
    Finset.sum_le_sum fun a ha => by
      have := hzS a (Finset.mem_of_mem_filter a ha); linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, (hgb b hb).1, nsmul_eq_mul] at hGw
  linarith

end Mirup.Deficiency
