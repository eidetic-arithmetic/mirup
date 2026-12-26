import Mirup.ExactVolume.Remainder

/-!
# Exact-volume triples: at most fourteen nonintegral coefficients

The integer parts of the coefficients are packed directly. What is left is a remainder in the
sense of `Mirup.ExactVolume.Rem`.
-/

open Finset

namespace Mirup.ExactVolume

variable {n t : ℕ}

/-- Two packed parts that cover all items give a packing. -/
lemma packs_glue {n₁ n₂ H₁ H₂ : ℕ} {s : Sizes n} (hs : ∀ a, 0 ≤ s a) (e₁ : Fin n₁ ↪ Fin n)
    (e₂ : Fin n₂ ↪ Fin n) (hcov : ∀ a, (∃ j, e₁ j = a) ∨ ∃ j, e₂ j = a)
    (h₁ : Packs (s ∘ e₁) H₁) (h₂ : Packs (s ∘ e₂) H₂) : Packs s (H₁ + H₂) := by
  classical
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  have hc : ∀ a, (¬ ∃ j, e₁ j = a) → ∃ j, e₂ j = a := fun a h => (hcov a).resolve_left h
  let f : Fin n → Fin (H₁ + H₂) := fun a =>
    if h : ∃ j, e₁ j = a then Fin.castAdd H₂ (f₁ h.choose)
    else Fin.natAdd H₁ (f₂ (hc a h).choose)
  have key : ∀ {n' : ℕ} (e : Fin n' ↪ Fin n) (S : Finset (Fin n)) (T : Finset (Fin n')),
      (∀ a ∈ S, ∃ j ∈ T, e j = a) → ∑ j ∈ T, (s ∘ e) j ≤ 1 → ∑ a ∈ S, s a ≤ 1 := by
    intro n' e S T hST hT
    calc ∑ a ∈ S, s a ≤ ∑ a ∈ T.map e, s a :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => by obtain ⟨j, hj, rfl⟩ := hST a ha; exact mem_map_of_mem e hj)
            (fun a _ _ => hs a)
      _ = ∑ j ∈ T, (s ∘ e) j := by rw [Finset.sum_map]; rfl
      _ ≤ 1 := hT
  refine ⟨f, fun b => ?_⟩
  refine Fin.addCases (fun c => ?_) (fun c => ?_) b
  · refine key e₁ _ _ (fun a ha => ?_) (hf₁ c)
    simp only [mem_filter, mem_univ, true_and, f] at ha
    split_ifs at ha with h
    · exact ⟨h.choose, by simpa using Fin.castAdd_injective _ _ ha, h.choose_spec⟩
    · have := congrArg Fin.val ha; simp at this; omega
  · refine key e₂ _ _ (fun a ha => ?_) (hf₂ c)
    simp only [mem_filter, mem_univ, true_and, f] at ha
    split_ifs at ha with h
    · have := congrArg Fin.val ha; simp at this; omega
    · exact ⟨(hc a h).choose, by simpa using Fin.natAdd_injective _ _ ha, (hc a h).choose_spec⟩

/-- Type counts of the items in a set, listed in order. -/
lemma cnt_orderEmb (τ : Fin n → Fin t) (T : Finset (Fin n)) (i : Fin t) :
    cnt (τ ∘ T.orderEmbOfFin rfl) i = #(T.filter fun a => τ a = i) := by
  classical
  unfold cnt
  rw [← Finset.card_map (T.orderEmbOfFin rfl).toEmbedding]
  congr 1; ext a
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨T.orderEmbOfFin_mem rfl j, hj⟩
  · rintro ⟨ha, hi⟩
    have : a ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, hi, rfl⟩

/-- Items whose type counts are an integer combination of fitting columns pack exactly. -/
lemma packs_columns {R : ℕ} {σ : Fin t → ℝ} (hσ : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    (τ : Fin n → Fin t) (Q : Fin R → Fin t → ℕ) (hQ : ∀ j, ∑ i, (Q j i : ℝ) * σ i ≤ 1)
    (z : Fin R → ℕ) (hz : ∀ i, cnt τ i = ∑ j, z j * Q j i) : Packs (σ ∘ τ) (∑ j, z j) := by
  let e := finSigmaFinEquiv (n := z)
  refine Slots.packs_of_accom σ (fun i => (hpos i).le) hσ.antitone τ
    (fun c => Q (e.symm c).1) (fun c => hQ _) ((Slots.accom_iff _ _).2 fun i => ?_)
  rw [prefix_eq]
  apply le_of_eq
  have h1 : ∑ c, ∑ i' ∈ univ.filter (· ≤ i), Q (e.symm c).1 i' =
      ∑ p : (j : Fin R) × Fin (z j), ∑ i' ∈ univ.filter (· ≤ i), Q p.1 i' :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp_rw [hz, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **At most fourteen nonintegral coefficients.** If the type counts of `3 m` items are a
nonnegative combination of full triples with at most `14` nonintegral coefficients, the items
pack into `m + 1` bins. -/
theorem packs_of_combination {m R : ℕ} {σ : Fin t → ℝ} (hσ : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    (hle : ∀ i, σ i ≤ 1) (τ : Fin n → Fin t) (hn : n = 3 * m) (Q : Fin R → Fin t → ℕ)
    (hcard : ∀ j, ∑ i, Q j i = 3) (hfull : ∀ j, ∑ i, (Q j i : ℝ) * σ i = 1) (y : Fin R → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hcov : ∀ i, (cnt τ i : ℝ) = ∑ j, y j * Q j i)
    (h14 : #(univ.filter fun j => Int.fract (y j) ≠ 0) ≤ 14) : Packs (σ ∘ τ) (m + 1) := by
  classical
  -- make the fractional columns independent
  obtain ⟨x', hx', hsum, -, hsupp, hli⟩ := reduce_support (fun j i => (Q j i : ℝ)) _
    (fun j => Int.fract (y j)) rfl (fun j => Int.fract_nonneg _)
  let x : Fin R → ℝ := fun j => Int.fract (x' j)
  let z : Fin R → ℕ := fun j => ⌊y j⌋₊ + ⌊x' j⌋₊
  have hsum' : ∀ i, ∑ j, x' j * (Q j i : ℝ) = ∑ j, Int.fract (y j) * (Q j i : ℝ) := by
    intro i; have := congrFun hsum i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hcov' : ∀ i, (cnt τ i : ℝ) = ((∑ j, z j * Q j i : ℕ) : ℝ) + ∑ j, x j * Q j i := by
    intro i
    have h1 : ∀ j, y j = (⌊y j⌋₊ : ℝ) + Int.fract (y j) := fun j => by
      rw [natCast_floor_eq_intCast_floor (hy j)]; exact (Int.floor_add_fract _).symm
    have h2 : ∀ j, x' j = (⌊x' j⌋₊ : ℝ) + x j := fun j => by
      rw [natCast_floor_eq_intCast_floor (hx' j)]; exact (Int.floor_add_fract _).symm
    calc (cnt τ i : ℝ) = ∑ j, (⌊y j⌋₊ : ℝ) * Q j i + ∑ j, Int.fract (y j) * (Q j i : ℝ) := by
          rw [hcov, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, ← h1]
      _ = ∑ j, (⌊y j⌋₊ : ℝ) * Q j i + (∑ j, (⌊x' j⌋₊ : ℝ) * Q j i + ∑ j, x j * Q j i) := by
          rw [← hsum', ← Finset.sum_add_distrib (f := fun j => (⌊x' j⌋₊ : ℝ) * (Q j i : ℝ))]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, ← h2]
      _ = _ := by
          simp only [z]; push_cast
          rw [← add_assoc, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
  have hx0 : ∀ j, 0 ≤ x j := fun j => Int.fract_nonneg _
  have hzle : ∀ i, ∑ j, z j * Q j i ≤ cnt τ i := by
    intro i
    have : ((∑ j, z j * Q j i : ℕ) : ℝ) ≤ cnt τ i := by
      rw [hcov']; exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => mul_nonneg (hx0 j) (Nat.cast_nonneg _))
    exact_mod_cast this
  -- the items packed by the integer parts
  have hex : ∀ i, ∃ Z ⊆ univ.filter (fun a => τ a = i), #Z = ∑ j, z j * Q j i :=
    fun i => Finset.exists_subset_card_eq (hzle i)
  choose Zf hZf hZc using hex
  let T : Finset (Fin n) := univ.filter fun a => a ∈ Zf (τ a)
  have hTi : ∀ i, T.filter (fun a => τ a = i) = Zf i := by
    intro i; ext a
    simp only [T, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h; have : τ a = i := by simpa using hZf i h
      subst this; exact ⟨h, rfl⟩
  have hT : ∀ i, cnt (τ ∘ T.orderEmbOfFin rfl) i = ∑ j, z j * Q j i := by
    intro i; rw [cnt_orderEmb, hTi, hZc]
  have hTc : ∀ i, cnt (τ ∘ Tᶜ.orderEmbOfFin rfl) i + ∑ j, z j * Q j i = cnt τ i := by
    intro i
    rw [cnt_orderEmb, ← hZc i, ← hTi i]
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro a h1 h2
      exact (mem_compl.mp (mem_filter.mp h1).1) (mem_filter.mp h2).1
  set Z := ∑ j, z j
  have hTcard : #T = 3 * Z := by
    have := sum_cnt (τ ∘ T.orderEmbOfFin rfl)
    rw [← this]; simp_rw [hT]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hcard]
    rw [← Finset.sum_mul, mul_comm]
  have hZm : Z ≤ m := by
    have : #T ≤ n := by simpa using Finset.card_le_univ T
    omega
  have hTccard : #Tᶜ = 3 * (m - Z) := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  -- the remainder
  let P : Finset (Fin R) := univ.filter fun j => x j ≠ 0
  have hPsub : P ⊆ supp x' := by
    intro j hj
    simp only [P, supp, mem_filter, mem_univ, true_and, x] at hj ⊢
    intro h0; rw [h0] at hj; simp at hj
  have hP14 : #P ≤ 14 := (Finset.card_le_card (hPsub.trans hsupp)).trans h14
  let ej : Fin #P → Fin R := fun c => (P.equivFin.symm c).1
  have hej : ∀ c, ej c ∈ P := fun c => (P.equivFin.symm c).2
  have hRem : Rem σ (τ ∘ Tᶜ.orderEmbOfFin rfl) (fun c => Q (ej c)) (fun c => x (ej c)) (m - Z) :=
    { anti := hσ
      pos := hpos
      le1 := hle
      card := fun c => hcard _
      full := fun c => hfull _
      x0 := fun c => lt_of_le_of_ne (hx0 _) (Ne.symm (by simpa [P] using hej c))
      x1 := fun c => Int.fract_lt_one _
      cover := fun i => by
        have h1 : ((cnt (τ ∘ Tᶜ.orderEmbOfFin rfl) i : ℕ) : ℝ) = ∑ j, x j * Q j i := by
          have h2 := hcov' i
          rw [← hTc i] at h2; push_cast at h2 ⊢; linarith
        rw [h1, ← Finset.sum_subset (Finset.subset_univ P)
          (fun j _ hj => by simp only [P, mem_filter, mem_univ, true_and, not_not] at hj; simp [hj]),
          ← Finset.sum_coe_sort P]
        exact (Fintype.sum_equiv P.equivFin.symm _ _ (fun _ => rfl)).symm
      size := hTccard
      indep := hli.comp (fun c => ⟨ej c, hPsub (hej c)⟩) (fun a b hab =>
        P.equivFin.symm.injective (Subtype.ext (congrArg (fun u => u.1) hab))) }
  have h1 := hRem.packs hP14
  have h2 := packs_columns hσ hpos (τ ∘ T.orderEmbOfFin rfl) Q (fun j => (hfull j).le) z hT
  have := packs_glue (s := σ ∘ τ) (fun a => (hpos _).le) (Tᶜ.orderEmbOfFin rfl).toEmbedding
    (T.orderEmbOfFin rfl).toEmbedding (fun a => by
      by_cases ha : a ∈ T
      · right
        have : a ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
        exact this
      · left
        have : a ∈ Set.range (Tᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; simpa using ha
        exact this) h1 h2
  have he : m - Z + 1 + Z = m + 1 := by omega
  rwa [he] at this

end Mirup.ExactVolume
