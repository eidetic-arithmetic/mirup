import Mirup.ExactVolume.Defs

/-!
# An exact instance of dimension five with gap one

This is the instance of Yuan and Sun (Proposition 8.1) with eighteen items of seven sizes. The
centered sizes are `0, 3, -6, 1, -2, 4, 2`, in units of `1/100`.
-/

open Finset

namespace Mirup.ExactVolume

/-! ## The dimension is at most the number of sizes minus two -/

lemma sum_pat {n : ℕ} (s : Sizes n) (C : Finset (Fin n)) (g : ℝ → ℝ) :
    ∑ v : Vals s, pat s C v * g v = ∑ a ∈ C, g (s a) := by
  classical
  let q : Fin n → Vals s := fun a => ⟨s a, mem_image_of_mem s (mem_univ a)⟩
  rw [← Finset.sum_fiberwise C q]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : C.filter (fun a => q a = v) = C.filter fun a => s a = v := by
    ext a; simp [q, Subtype.ext_iff]
  rw [h1, Finset.sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]), Finset.sum_const,
    nsmul_eq_mul]
  rfl

/-- Total count and total size of a vector of multiplicities. -/
noncomputable def moments {n : ℕ} (s : Sizes n) : (Vals s → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun p := (∑ v, p v, ∑ v, p v * v)
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, mul_assoc]

lemma moments_apply {n : ℕ} (s : Sizes n) (p : Vals s → ℝ) :
    moments s p = (∑ v, p v, ∑ v, p v * v) := rfl

theorem patternDim_add_two_le {n : ℕ} (s : Sizes n) {a b : Fin n} (hab : s a ≠ s b) :
    patternDim s + 2 ≤ #(univ.image s) := by
  classical
  have hsurj : Function.Surjective (moments s) := by
    rintro ⟨u, w⟩
    let va : Vals s := ⟨s a, mem_image_of_mem s (mem_univ a)⟩
    let vb : Vals s := ⟨s b, mem_image_of_mem s (mem_univ b)⟩
    have hne : va ≠ vb := fun h => hab (congrArg Subtype.val h)
    have hd : s a - s b ≠ 0 := sub_ne_zero.mpr hab
    refine ⟨Pi.single va ((w - u * s b) / (s a - s b)) +
      Pi.single vb ((u * s a - w) / (s a - s b)), ?_⟩
    rw [moments_apply]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mem_univ, Pi.single_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', ite_true, Prod.mk.injEq]
    constructor
    · field_simp; ring
    · field_simp; ring
  have hker : vectorSpan ℝ (convexHull ℝ (fullPatterns s)) ≤ LinearMap.ker (moments s) := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_def,
      Submodule.span_le]
    rintro _ ⟨_, ⟨C, hC, hC1, rfl⟩, _, ⟨C', hC', hC1', rfl⟩, rfl⟩
    have key : ∀ D : Finset (Fin n), #D = 3 → ∑ a ∈ D, s a = 1 → moments s (pat s D) = (3, 1) := by
      intro D h3 h1
      have e1 := sum_pat s D (fun _ => 1)
      have e2 := sum_pat s D id
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul, h3, id, h1] at e1 e2
      rw [moments_apply, e1, e2]; norm_num
    simp [vsub_eq_sub, key C hC hC1, key C' hC' hC1']
  have h1 := Submodule.finrank_mono hker
  have h2 := LinearMap.finrank_range_add_finrank_ker (moments s)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h2
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h2
  unfold patternDim
  omega

/-! ## The instance -/

/-- Centered sizes. -/
def exβ : Fin (3 * 6) → ℤ := ![0, 0, 0, 0, 0, 3, 3, 3, -6, -6, 1, 1, 1, -2, -2, -2, 4, 2]

noncomputable def exS : Sizes (3 * 6) := fun a => 1 / 3 + (exβ a : ℝ) / 100

lemma exS_sum (C : Finset (Fin (3 * 6))) :
    ∑ a ∈ C, exS a = (#C : ℝ) / 3 + ((∑ a ∈ C, exβ a : ℤ) : ℝ) / 100 := by
  simp only [exS, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast; rw [Finset.sum_div]; ring

lemma exS_eq_iff (a b : Fin (3 * 6)) : exS a = exS b ↔ exβ a = exβ b := by
  unfold exS
  constructor
  · intro h
    have : (exβ a : ℝ) = exβ b := by linarith
    exact_mod_cast this
  · intro h; rw [h]

/-- A half-integral LP solution. -/
def exC : Fin 12 → Finset (Fin (3 * 6)) :=
  ![{0, 1, 4}, {0, 2, 4}, {1, 2, 3}, {3, 15, 17}, {5, 6, 9}, {5, 7, 8}, {6, 7, 9}, {8, 16, 17},
    {10, 11, 14}, {10, 12, 14}, {11, 12, 13}, {13, 15, 16}]

lemma exC_ok : ∀ j, #(exC j) = 3 ∧ ∑ a ∈ exC j, exβ a = 0 := by decide

lemma exC_cov : ∀ a, #(univ.filter fun j => a ∈ exC j) = 2 := by decide

theorem exS_exact : IsExact 6 exS := by
  have hlo : ∀ a, -8 < exβ a := by decide
  have hhi : ∀ a, exβ a < 16 := by decide
  refine ⟨fun a => ?_, fun a => ?_, ?_, 12, exC, fun _ => 1 / 2, fun _ => by norm_num,
    fun j => ?_, by norm_num, fun a => ?_⟩
  · have : (-8 : ℝ) < exβ a := by exact_mod_cast hlo a
    unfold exS; linarith
  · have : (exβ a : ℝ) < 16 := by exact_mod_cast hhi a
    unfold exS; linarith
  · rw [exS_sum, show ∑ a, exβ a = 0 by decide]; norm_num
  · rw [exS_sum, (exC_ok j).1, (exC_ok j).2]; norm_num
  · rw [← Finset.sum_filter, Finset.sum_const, exC_cov]; norm_num

theorem exS_dim : patternDim exS ≤ 5 := by
  classical
  have h1 := patternDim_add_two_le exS (a := 0) (b := 5)
    (fun h => absurd ((exS_eq_iff _ _).1 h) (by decide))
  have h2 : #(univ.image exS) = #(univ.image exβ) := by
    have : univ.image exS = (univ.image exβ).image fun z : ℤ => 1 / 3 + (z : ℝ) / 100 := by
      rw [Finset.image_image]; rfl
    rw [this, Finset.card_image_of_injective]
    intro x y h
    have : (x : ℝ) = y := by simp only at h; linarith
    exact_mod_cast this
  have h3 : #(univ.image exβ) = 7 := by decide
  omega

/-- The six full patterns, with coefficients `3/2, 3/2, 3/2, 1/2, 1/2, 1/2`. -/
def exP : Fin 6 → Finset (Fin (3 * 6)) :=
  ![{0, 1, 2}, {5, 6, 8}, {10, 11, 13}, {13, 14, 16}, {0, 13, 17}, {8, 16, 17}]

def exY : Fin 6 → ℕ := ![3, 3, 3, 1, 1, 1]

theorem exS_frac : FracLE exS 6 := by
  classical
  have hP : ∀ j, #(exP j) = 3 ∧ ∑ a ∈ exP j, exβ a = 0 := by decide
  have hcov : ∀ a, ∑ j, exY j * #((exP j).filter fun b => exβ b = exβ a) =
      2 * #(univ.filter fun b => exβ b = exβ a) := by decide
  have hinj : ∀ i j, i ≠ j → ∃ a, #((exP i).filter fun b => exβ b = exβ a) ≠
      #((exP j).filter fun b => exβ b = exβ a) := by decide
  refine ⟨6, fun j => pat exS (exP j), fun j => (exY j : ℝ) / 2, fun i j hij => ?_, fun j => ?_,
    fun j => by positivity, ?_, (Finset.card_le_univ _).trans (by simp)⟩
  · by_contra hne
    obtain ⟨a, ha⟩ := hinj i j hne
    have := congrFun hij ⟨exS a, mem_image_of_mem exS (mem_univ a)⟩
    simp only [pat, exS_eq_iff] at this
    exact ha (by exact_mod_cast this)
  · exact ⟨exP j, (hP j).1, by rw [exS_sum, (hP j).1, (hP j).2]; norm_num, rfl⟩
  · funext ⟨v, hv⟩
    obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pat, exS_eq_iff]
    have : ((∑ j, exY j * #((exP j).filter fun b => exβ b = exβ a) : ℕ) : ℝ) =
        ((2 * #(univ.filter fun b => exβ b = exβ a) : ℕ) : ℝ) := by rw [hcov a]
    push_cast at this
    have h2 : ∑ j, (exY j : ℝ) / 2 * (#((exP j).filter fun b => exβ b = exβ a) : ℝ) =
        (∑ j, (exY j : ℝ) * (#((exP j).filter fun b => exβ b = exβ a) : ℝ)) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, this]; ring

/-- A zero-sum triple contains an even number of the three items of centered size `3`. -/
lemma ex_even {C : Finset (Fin (3 * 6))} (hC : #C = 3) (h0 : ∑ a ∈ C, exβ a = 0) :
    #(C.filter fun a => exβ a = 3) % 2 = 0 := by
  have hV : ∀ a, exβ a ∈ ([0, 3, -6, 1, -2, 4, 2] : List ℤ) := by decide
  have key : ∀ x ∈ ([0, 3, -6, 1, -2, 4, 2] : List ℤ), ∀ y ∈ ([0, 3, -6, 1, -2, 4, 2] : List ℤ),
      ∀ z ∈ ([0, 3, -6, 1, -2, 4, 2] : List ℤ), x + (y + z) = 0 →
      ((if x = 3 then 1 else 0) + ((if y = 3 then 1 else 0) + if z = 3 then 1 else 0)) % 2 = 0 := by
    decide
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at h0
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  exact key _ (hV a) _ (hV b) _ (hV c) h0

/-- Six bins do not suffice. -/
theorem exS_not_packs : ¬ Packs exS 6 := by
  classical
  rintro ⟨f, hf⟩
  let S : Fin 6 → Finset (Fin (3 * 6)) := fun b => univ.filter fun a => f a = b
  have htot : ∑ b, ∑ a ∈ S b, exS a = 6 := by
    rw [Finset.sum_fiberwise, exS_exact.vol]; norm_num
  have h1 : ∀ b, ∑ a ∈ S b, exS a = 1 := by
    have h2 : ∑ b, (1 - ∑ a ∈ S b, exS a) = 0 := by
      rw [Finset.sum_sub_distrib, htot]; norm_num
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hf b))).mp h2
    intro b; have := h3 b (mem_univ b); linarith
  have hev : ∀ b, #((S b).filter fun a => exβ a = 3) % 2 = 0 := by
    intro b
    have h3 := IsExact.tight.card_eq_three_of_sum exS_exact.lo exS_exact.hi (h1 b)
    refine ex_even h3 ?_
    have := h1 b
    rw [exS_sum, h3] at this
    have h4 : ((∑ a ∈ S b, exβ a : ℤ) : ℝ) = 0 := by push_cast at this ⊢; linarith
    exact_mod_cast h4
  have hsum : ∑ b, #((S b).filter fun a => exβ a = 3) = 3 := by
    have h3 : #(univ.filter fun a => exβ a = 3) = 3 := by decide
    refine Eq.trans ?_ h3
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext a; simp [S, and_comm]
  have : (∑ b, #((S b).filter fun a => exβ a = 3)) % 2 = 0 := by
    rw [Finset.sum_nat_mod]; simp [hev]
  omega

/-! ## The exact values -/

/-- The gaps `OPT - m` of exact instances of pattern dimension at most `d`. -/
def gapsDim (d : ℕ) : Set ℕ :=
  {g | ∃ (m : ℕ) (s : Sizes (3 * m)), 0 < m ∧ IsExact m s ∧ patternDim s ≤ d ∧ opt s = m + g}

/-- The gaps `OPT - m` of exact instances whose demand vector needs at most `k` nonintegral
coefficients. -/
def gapsFrac (k : ℕ) : Set ℕ :=
  {g | ∃ (m : ℕ) (s : Sizes (3 * m)), 0 < m ∧ IsExact m s ∧ FracLE s k ∧ opt s = m + g}

lemma opt_le {n H : ℕ} {s : Sizes n} (h : Packs s H) : opt s ≤ H := Nat.sInf_le h

lemma exS_opt : opt exS = 6 + 1 := by
  have h7 : Packs exS 7 := packs_of_fracLE exS_exact (exS_frac.mono (by norm_num))
  refine le_antisymm (opt_le h7) ?_
  by_contra hc
  have hmem : Packs exS (opt exS) := Nat.sInf_mem (s := {H | Packs exS H}) ⟨7, h7⟩
  exact exS_not_packs (hmem.mono (by omega))

/-- **Nonintegral coefficients.** The maximum gap over instances with at most `k` nonintegral
coefficients is `1` for `6 ≤ k ≤ 14`. -/
theorem max_gap_frac {k : ℕ} (h6 : 6 ≤ k) (h14 : k ≤ 14) : IsGreatest (gapsFrac k) 1 := by
  refine ⟨⟨6, exS, by norm_num, exS_exact, exS_frac.mono h6, exS_opt⟩, ?_⟩
  rintro g ⟨m, s, -, H, hk, hg⟩
  have := opt_le (packs_of_fracLE H (hk.mono h14))
  omega

/-- **Dimension.** The maximum gap over instances of dimension at most `d` is `1` for
`5 ≤ d ≤ 13`. -/
theorem max_gap_dim {d : ℕ} (h5 : 5 ≤ d) (h13 : d ≤ 13) : IsGreatest (gapsDim d) 1 := by
  refine ⟨⟨6, exS, by norm_num, exS_exact, exS_dim.trans h5, exS_opt⟩, ?_⟩
  rintro g ⟨m, s, hm, H, hd, hg⟩
  have := opt_le (packs_of_fracLE H ((fracLE_of_dim hm H).mono (by omega)))
  omega

end Mirup.ExactVolume
