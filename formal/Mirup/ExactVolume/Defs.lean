import Mirup.ExactVolume.Core

/-!
# Exact-volume triples: definitions of Yuan and Sun, and the upper bounds

An instance consists of `3 m` items with sizes in `(1/4, 1/2)` whose total size and LP value are
both `m`. Here the LP is the one of Yuan and Sun, whose configurations are sets of items.
Coordinates of patterns are the distinct sizes.
-/

open Finset

namespace Mirup.ExactVolume

variable {n m : ℕ}

/-- The LP over *sets* of items has a solution of cost at most `c`. -/
def SetLPle (s : Sizes n) (c : ℝ) : Prop :=
  ∃ (R : ℕ) (C : Fin R → Finset (Fin n)) (x : Fin R → ℝ), (∀ j, 0 ≤ x j) ∧
    (∀ j, ∑ a ∈ C j, s a ≤ 1) ∧ ∑ j, x j ≤ c ∧ ∀ a, 1 ≤ ∑ j, if a ∈ C j then x j else 0

/-- **Exact volume**: sizes in `(1/4, 1/2)`, total size `m`, and LP value `m`. The LP value is
at least the total size, so it is enough to ask for a solution of cost at most `m`. -/
structure IsExact (m : ℕ) (s : Sizes (3 * m)) : Prop where
  lo : ∀ a, 1 / 4 < s a
  hi : ∀ a, s a < 1 / 2
  vol : ∑ a, s a = m
  lp : SetLPle s m

/-- The distinct sizes. -/
abbrev Vals (s : Sizes n) := {v : ℝ // v ∈ univ.image s}

/-- The multiplicity vector of a set of items. -/
noncomputable def pat (s : Sizes n) (C : Finset (Fin n)) : Vals s → ℝ := fun v => #(C.filter fun a => s a = v)

/-- The full patterns: multiplicity vectors of three items of total size one. -/
def fullPatterns (s : Sizes n) : Set (Vals s → ℝ) :=
  {p | ∃ C : Finset (Fin n), #C = 3 ∧ ∑ a ∈ C, s a = 1 ∧ p = pat s C}

/-- The affine dimension of the pattern polytope. -/
noncomputable def patternDim (s : Sizes n) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (fullPatterns s)))

/-- The demand vector is a nonnegative combination of distinct full patterns with at most `k`
nonintegral coefficients. -/
def FracLE (s : Sizes n) (k : ℕ) : Prop :=
  ∃ (R : ℕ) (p : Fin R → Vals s → ℝ) (y : Fin R → ℝ), Function.Injective p ∧
    (∀ j, p j ∈ fullPatterns s) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j, y j • p j = pat s univ ∧
    #(univ.filter fun j => Int.fract (y j) ≠ 0) ≤ k

/-- The least number of bins. -/
noncomputable def opt (s : Sizes n) : ℕ := sInf {H | Packs s H}

lemma pat_apply (s : Sizes n) (C : Finset (Fin n)) (a : Fin n) :
    pat s C ⟨s a, mem_image_of_mem s (mem_univ a)⟩ = #(C.filter fun b => s b = s a) := rfl

/-- **At most fourteen nonintegral coefficients**, for labelled items. -/
theorem packs_of_fracLE {s : Sizes (3 * m)} (H : IsExact m s) (h : FracLE s 14) :
    Packs s (m + 1) := by
  classical
  obtain ⟨R, p, y, -, hp, hy, hsum, h14⟩ := h
  choose C hC3 hC1 hCp using hp
  obtain ⟨σ, τ, hσ, hs, hsurj⟩ := exists_types s
  have hsa : ∀ a, s a = σ (τ a) := fun a => congrFun hs a
  have hval : ∀ i, σ i ∈ univ.image s := fun i => by
    obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; exact mem_image_of_mem s (mem_univ a)
  have hiff : ∀ a i, s a = σ i ↔ τ a = i := fun a i => by rw [hsa]; exact hσ.injective.eq_iff
  let Q : Fin R → _ → ℕ := fun j i => #((C j).filter fun a => τ a = i)
  have hQ : ∀ j (g : _ → ℝ), ∑ i, (Q j i : ℝ) * g i = ∑ a ∈ C j, g (τ a) := by
    intro j g
    rw [← Finset.sum_fiberwise (C j) τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hs]
  refine packs_of_combination hσ (fun i => ?_) (fun i => ?_) τ rfl Q (fun j => ?_) (fun j => ?_) y
    hy (fun i => ?_) h14
  · obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; linarith [H.lo a]
  · obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; linarith [H.hi a]
  · have := hQ j (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, hC3] at this
    exact_mod_cast this
  · rw [hQ, ← hC1 j]; exact Finset.sum_congr rfl fun a _ => (hsa a).symm
  · have h1 := congrFun hsum ⟨σ i, hval i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hCp, pat, hiff] at h1
    exact h1.symm

/-- **At most fourteen nonintegral coefficients, unrestricted patterns.** Here a pattern is any
vector of three items of total size one. It may use a size more often than the instance does. -/
theorem packs_of_unrestricted {s : Sizes (3 * m)} (hpos : ∀ a, 0 < s a) (hle : ∀ a, s a ≤ 1)
    {R : ℕ} (p : Fin R → Vals s → ℕ) (y : Fin R → ℝ) (h3 : ∀ j, ∑ v, p j v = 3)
    (h1 : ∀ j, ∑ v, (p j v : ℝ) * v = 1) (hy : ∀ j, 0 ≤ y j)
    (hsum : ∀ v, ∑ j, y j * p j v = #(univ.filter fun a => s a = v))
    (h14 : #(univ.filter fun j => Int.fract (y j) ≠ 0) ≤ 14) : Packs s (m + 1) := by
  classical
  obtain ⟨σ, τ, hσ, hs, hsurj⟩ := exists_types s
  have hsa : ∀ a, s a = σ (τ a) := fun a => congrFun hs a
  have hval : ∀ i, σ i ∈ univ.image s := fun i => by
    obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; exact mem_image_of_mem s (mem_univ a)
  let e : _ ≃ Vals s := Equiv.ofBijective (fun i => (⟨σ i, hval i⟩ : Vals s))
    ⟨fun i j h => hσ.injective (congrArg Subtype.val h), fun v => by
      obtain ⟨a, -, ha⟩ := mem_image.mp v.2
      exact ⟨τ a, Subtype.ext (by rw [← ha, hsa])⟩⟩
  rw [hs]
  refine packs_of_combination hσ (fun i => ?_) (fun i => ?_) τ rfl (fun j i => p j (e i))
    (fun j => ?_) (fun j => ?_) y hy (fun i => ?_) h14
  · obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; exact hpos a
  · obtain ⟨a, rfl⟩ := hsurj i; rw [← hsa]; exact hle a
  · exact (Equiv.sum_comp e (p j)).trans (h3 j)
  · exact (Equiv.sum_comp e fun v => (p j v : ℝ) * v).trans (h1 j)
  · rw [hsum (e i)]
    have : univ.filter (fun a => s a = (e i : ℝ)) = univ.filter fun a => τ a = i := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      change s a = σ i ↔ _
      rw [hsa]; exact hσ.injective.eq_iff
    rw [this]; rfl

/-! ## From the dimension to the number of coefficients -/

/-- In an exact instance, an LP solution of cost `m` uses only full triples and covers every
item exactly. -/
lemma IsExact.tight {s : Sizes (3 * m)} (H : IsExact m s) :
    ∃ (R : ℕ) (C : Fin R → Finset (Fin (3 * m))) (x : Fin R → ℝ), (∀ j, 0 ≤ x j) ∧
      (∀ j, x j ≠ 0 → #(C j) = 3 ∧ ∑ a ∈ C j, s a = 1) ∧ ∑ j, x j = m ∧
      ∀ a, ∑ j, (if a ∈ C j then x j else 0) = 1 := by
  classical
  obtain ⟨R, C, x, hx, hfit, hcost, hcov⟩ := H.lp
  have hs0 : ∀ a, 0 < s a := fun a => by linarith [H.lo a]
  have hswap : ∑ a, s a * ∑ j, (if a ∈ C j then x j else 0) = ∑ j, x j * ∑ a ∈ C j, s a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => a ∈ C j)]
    rw [Finset.sum_eq_zero (s := univ.filter fun a => a ∉ C j)
      (fun a ha => by rw [ite_eq_right (mem_filter.mp ha).2, mul_zero]), add_zero]
    have : univ.filter (fun a => a ∈ C j) = C j := by ext; simp
    rw [this]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha, mul_comm]
  have h1 : (m : ℝ) ≤ ∑ a, s a * ∑ j, (if a ∈ C j then x j else 0) := by
    rw [← H.vol]
    exact Finset.sum_le_sum fun a _ => le_mul_of_one_le_right (hs0 a).le (hcov a)
  have h2 : ∑ j, x j * ∑ a ∈ C j, s a ≤ ∑ j, x j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hx j) (hfit j)
  have hcostE : ∑ j, x j = m := le_antisymm hcost (h1.trans (hswap ▸ h2))
  have hcovE : ∀ a, ∑ j, (if a ∈ C j then x j else 0) = 1 := by
    have h3 : ∑ a, s a * (∑ j, (if a ∈ C j then x j else 0) - 1) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, H.vol, hswap]
      linarith [hswap ▸ h1]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hs0 a).le (sub_nonneg.mpr (hcov a)))).mp h3
    intro a
    have := (mul_eq_zero.mp (h4 a (mem_univ a))).resolve_left (hs0 a).ne'
    linarith
  refine ⟨R, C, x, hx, fun j hj => ?_, hcostE, hcovE⟩
  have h5 : ∑ j, x j * (1 - ∑ a ∈ C j, s a) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib]
    linarith [hswap ▸ h1]
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx j) (sub_nonneg.mpr (hfit j)))).mp h5 j (mem_univ j)
  have h7 : ∑ a ∈ C j, s a = 1 := by
    have := (mul_eq_zero.mp h6).resolve_left hj; linarith
  refine ⟨card_eq_three_of_sum H.lo H.hi h7, h7⟩
where
  card_eq_three_of_sum {s : Sizes (3 * m)} (lo : ∀ a, 1 / 4 < s a) (hi : ∀ a, s a < 1 / 2)
      {C : Finset (Fin (3 * m))} (h : ∑ a ∈ C, s a = 1) : #C = 3 := by
    have hne : C.Nonempty := by
      by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; subst hc; simp at h
    have h1 := Finset.sum_lt_sum_of_nonempty hne (fun a _ => lo a)
    have h2 := Finset.sum_lt_sum_of_nonempty hne (fun a _ => hi a)
    rw [h, Finset.sum_const, nsmul_eq_mul] at h1 h2
    have h3 : (#C : ℝ) < 4 := by linarith
    have h4 : (2 : ℝ) < #C := by linarith
    have h5 : #C < 4 := by exact_mod_cast h3
    have h6 : 2 < #C := by exact_mod_cast h4
    omega

/-- **Dimension and coefficients.** In dimension `d` at most `d + 1` patterns are needed. -/
theorem fracLE_of_dim {s : Sizes (3 * m)} (hm : 0 < m) (H : IsExact m s) :
    FracLE s (patternDim s + 1) := by
  classical
  obtain ⟨R, C, x, hx, hfull, hcost, hcov⟩ := H.tight
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcomb : ∑ j, x j • pat s (C j) = pat s univ := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pat, Finset.card_filter]
    push_cast
    calc ∑ j, x j * ∑ a ∈ C j, (if s a = v then (1 : ℝ) else 0)
        = ∑ j, ∑ a, (if s a = v then (if a ∈ C j then x j else 0) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun a => a ∈ C j)]
          rw [Finset.sum_eq_zero (s := univ.filter fun a => a ∉ C j)
            (fun a ha => by rw [ite_eq_right (mem_filter.mp ha).2]; simp), add_zero]
          have : univ.filter (fun a => a ∈ C j) = C j := by ext; simp
          rw [this]
          exact Finset.sum_congr rfl fun a ha => by simp [ha]
      _ = ∑ a, (if s a = v then ∑ j, (if a ∈ C j then x j else 0) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
      _ = _ := Finset.sum_congr rfl fun a _ => by rw [hcov]
  -- the scaled demand lies in the polytope
  have hmem : (m : ℝ)⁻¹ • pat s univ ∈ convexHull ℝ (fullPatterns s) := by
    have h1 : (m : ℝ)⁻¹ • pat s univ =
        ∑ j ∈ univ.filter (fun j => x j ≠ 0), ((m : ℝ)⁻¹ * x j) • pat s (C j) := by
      rw [← hcomb, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [smul_smul]
      · push Not at h; simp [h]
    rw [h1]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => mul_nonneg (inv_nonneg.mpr hm'.le) (hx j))
      ?_ (fun j hj => subset_convexHull ℝ _ ?_)
    · rw [← Finset.mul_sum, Finset.sum_filter_ne_zero, hcost, inv_mul_cancel₀ hm'.ne']
    · obtain ⟨h3, h4⟩ := hfull j (mem_filter.mp hj).2
      exact ⟨C j, h3, h4, rfl⟩
  obtain ⟨ι, _, z, w, hz, hai, hw, -, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ patternDim s + 1 := by
    refine hai.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
    exact Submodule.finrank_mono (vectorSpan_mono ℝ (hz.trans (subset_convexHull ℝ _)))
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => z (e.symm j), fun j => m * w (e.symm j),
    hai.injective.comp e.symm.injective, fun j => hz ⟨_, rfl⟩,
    fun j => mul_nonneg hm'.le (hw _).le, ?_, ?_⟩
  · have h1 : ∑ j, ((m : ℝ) * w (e.symm j)) • z (e.symm j) = ∑ i, ((m : ℝ) * w i) • z i :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [h1]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hwz, smul_smul, mul_inv_cancel₀ hm'.ne', one_smul]
  · refine (Finset.card_le_univ _).trans ?_
    simpa using hcard

lemma FracLE.mono {s : Sizes n} {k k' : ℕ} (h : FracLE s k) (hk : k ≤ k') : FracLE s k' := by
  obtain ⟨R, p, y, h1, h2, h3, h4, h5⟩ := h
  exact ⟨R, p, y, h1, h2, h3, h4, h5.trans hk⟩

end Mirup.ExactVolume
