import Mirup.Basic

/-!
# The type LP and the label LP agree

Items `Fin n` have types `τ : Fin n → Fin d` and sizes `σ ∘ τ`. A type solution consists of
multiplicity vectors `Q j : Fin d → ℕ` with weights covering every demand
`b t = #{i | τ i = t}`, repetition beyond demand allowed.
-/

open Finset

namespace Mirup

variable {n d : ℕ}

/-- The type LP has a solution of cost at most `c`. -/
def TypeLPle (σ : Fin d → ℝ) (τ : Fin n → Fin d) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (Q : Fin m → Fin d → ℕ) (x : Fin m → ℝ),
    (∀ j, 0 ≤ x j) ∧ (∀ j, ∑ t, (Q j t : ℝ) * σ t ≤ 1) ∧ (∑ j, x j ≤ c) ∧
    ∀ t, (#(univ.filter fun i => τ i = t) : ℝ) ≤ ∑ j, x j * Q j t

/-! ## Label solutions as lists -/

/-- Coverage of label `l` by a weighted list of patterns. -/
noncomputable def cov (L : List (Multiset (Fin n) × ℝ)) (l : Fin n) : ℝ :=
  (L.map fun p => p.2 * ((p.1.count l : ℕ) : ℝ)).sum

noncomputable def cost (L : List (Multiset (Fin n) × ℝ)) : ℝ := (L.map (·.2)).sum

lemma lple_of_list {s : Sizes n} {c : ℝ} (L : List (Multiset (Fin n) × ℝ))
    (h0 : ∀ p ∈ L, 0 ≤ p.2) (hfit : ∀ p ∈ L, Fits s p.1) (hc : cost L ≤ c)
    (hcov : ∀ l, 1 ≤ cov L l) : LPle s c := by
  refine ⟨L.length, fun j => L[(j : ℕ)].1, fun j => L[(j : ℕ)].2,
    fun j => h0 _ (List.getElem_mem _), fun j => hfit _ (List.getElem_mem _), ?_, fun l => ?_⟩
  · rw [Fin.sum_univ_fun_getElem L (fun p => p.2)]; exact hc
  · rw [Fin.sum_univ_fun_getElem L (fun p => p.2 * ((p.1.count l : ℕ) : ℝ))]; exact hcov l

/-! ## Symmetrizing one type -/

variable (τ : Fin n → Fin d)

/-- Move every occurrence of type `t` to the label `k`. -/
def mv (t : Fin d) (k : Fin n) (P : Multiset (Fin n)) : Multiset (Fin n) :=
  P.map fun l => if τ l = t then k else l

/-- Number of occurrences of type `t`. -/
def occ (t : Fin d) (P : Multiset (Fin n)) : ℕ := (P.filter fun l => τ l = t).card

lemma count_mv_of_ne {t : Fin d} {k l : Fin n} (hk : τ k = t) (hl : τ l ≠ t) (P : Multiset (Fin n)) :
    (mv τ t k P).count l = P.count l := by
  classical
  unfold mv
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    congr 1
    split_ifs with h1 h2 h3 h3 <;> simp_all

lemma count_mv_self {t : Fin d} {k : Fin n} (hk : τ k = t) (P : Multiset (Fin n)) :
    (mv τ t k P).count k = occ τ t P := by
  classical
  unfold mv occ
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all

lemma count_mv_other {t : Fin d} {k l : Fin n} (hk : τ k = t) (hl : τ l = t) (hkl : l ≠ k)
    (P : Multiset (Fin n)) : (mv τ t k P).count l = 0 := by
  classical
  rw [Multiset.count_eq_zero]
  unfold mv
  simp only [Multiset.mem_map, not_exists, not_and]
  intro a _ h
  split_ifs at h with ha
  · exact hkl h.symm
  · exact ha (h ▸ hl)

lemma load_mv {σ : Fin d → ℝ} {t : Fin d} {k : Fin n} (hk : τ k = t) (P : Multiset (Fin n)) :
    load (σ ∘ τ) (mv τ t k P) = load (σ ∘ τ) P := by
  unfold load mv
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro l _
  simp only [Function.comp]
  split_ifs with h <;> simp [hk, h]

/-- Aggregate coverage of type `t`. -/
noncomputable def acov (L : List (Multiset (Fin n) × ℝ)) (t : Fin d) : ℝ :=
  (L.map fun p => p.2 * (occ τ t p.1 : ℝ)).sum

/-- Symmetrize type `t` over its labels `K`. -/
noncomputable def symm (t : Fin d) (K : List (Fin n)) (L : List (Multiset (Fin n) × ℝ)) :
    List (Multiset (Fin n) × ℝ) :=
  L.flatMap fun p => K.map fun k => (mv τ t k p.1, p.2 / (K.length : ℝ))

lemma sum_symm (t : Fin d) (K : List (Fin n)) (L : List (Multiset (Fin n) × ℝ))
    (g : Multiset (Fin n) × ℝ → ℝ) :
    ((symm τ t K L).map g).sum =
      (L.map fun p => (K.map fun k => g (mv τ t k p.1, p.2 / (K.length : ℝ))).sum).sum := by
  unfold symm
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

lemma len_ne (K : List (Fin n)) (hK : K ≠ []) : (K.length : ℝ) ≠ 0 := by
  have := List.length_pos_iff.mpr hK; positivity

lemma cost_symm (t : Fin d) (K : List (Fin n)) (hK : K ≠ []) (L : List (Multiset (Fin n) × ℝ)) :
    cost (symm τ t K L) = cost L := by
  unfold cost
  rw [sum_symm]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  field_simp [len_ne K hK]

lemma cov_symm_of_ne (t : Fin d) (K : List (Fin n)) (hK : K ≠ []) (hKt : ∀ k ∈ K, τ k = t)
    (L : List (Multiset (Fin n) × ℝ)) {l : Fin n} (hl : τ l ≠ t) :
    cov (symm τ t K L) l = cov L l := by
  unfold cov
  rw [sum_symm]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [List.map_congr_left (fun k hk => by rw [count_mv_of_ne τ (hKt k hk) hl])]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  field_simp [len_ne K hK]

lemma cov_symm_of_mem (t : Fin d) (K : List (Fin n)) (hKnd : K.Nodup)
    (hKt : ∀ k ∈ K, τ k = t) (L : List (Multiset (Fin n) × ℝ)) {l : Fin n} (hl : l ∈ K) :
    cov (symm τ t K L) l = acov τ L t / K.length := by
  classical
  unfold cov acov
  rw [sum_symm, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p _
  have : (K.map fun k => (mv τ t k p.1, p.2 / (K.length : ℝ)).2 *
      (((mv τ t k p.1, p.2 / (K.length : ℝ)).1.count l : ℕ) : ℝ)) =
      K.map fun k => if l = k then p.2 * (occ τ t p.1 : ℝ) * (K.length : ℝ)⁻¹ else 0 := by
    apply List.map_congr_left
    intro k hk
    split_ifs with hkl
    · subst hkl; rw [count_mv_self τ (hKt l hk)]; ring
    · rw [count_mv_other τ (hKt k hk) (hKt l hl) hkl]; simp
  rw [this, ← List.sum_toFinset _ hKnd, Finset.sum_ite_eq K.toFinset l]
  rw [if_pos (List.mem_toFinset.mpr hl)]

/-! ## From the type LP to the label LP -/

/-- The labels of type `t`. -/
noncomputable def lab (t : Fin d) : List (Fin n) := (univ.filter fun i => τ i = t).toList

lemma mem_lab {t : Fin d} {l : Fin n} : l ∈ lab τ t ↔ τ l = t := by simp [lab]

lemma occ_eq_nat (t : Fin d) (P : Multiset (Fin n)) :
    occ τ t P = ∑ l ∈ univ.filter (fun i => τ i = t), P.count l := by
  classical
  unfold occ
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    rw [Multiset.filter_cons]
    simp only [Multiset.count_cons]
    rw [Finset.sum_add_distrib, ← ih]
    have : ∑ l ∈ univ.filter (fun i => τ i = t), (if l = a then 1 else 0) =
        if τ a = t then 1 else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [this]
    split_ifs <;> simp [add_comm]

lemma acov_eq (t : Fin d) (L : List (Multiset (Fin n) × ℝ)) :
    acov τ L t = ∑ l ∈ univ.filter (fun i => τ i = t), cov L l := by
  unfold acov cov
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [occ_eq_nat] at ih
    simp only [List.map_cons, List.sum_cons, occ_eq_nat]
    rw [ih, Finset.sum_add_distrib]
    push_cast
    rw [Finset.mul_sum]

lemma length_lab (t : Fin d) : ((lab τ t).length : ℝ) = #(univ.filter fun i => τ i = t) := by
  simp [lab]

/-- Basic properties of a label solution. -/
def Basics (s : Sizes n) (c : ℝ) (L : List (Multiset (Fin n) × ℝ)) : Prop :=
  (∀ p ∈ L, 0 ≤ p.2 ∧ Fits s p.1) ∧ cost L ≤ c

lemma symm_basics {σ : Fin d → ℝ} {c : ℝ} (t : Fin d) (hK : lab τ t ≠ [])
    {L : List (Multiset (Fin n) × ℝ)} (h : Basics (σ ∘ τ) c L) :
    Basics (σ ∘ τ) c (symm τ t (lab τ t) L) := by
  refine ⟨fun q hq => ?_, by rw [cost_symm τ t _ hK]; exact h.2⟩
  unfold symm at hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  refine ⟨div_nonneg (h.1 p hp).1 (Nat.cast_nonneg _), ?_⟩
  unfold Fits
  rw [load_mv τ ((mem_lab τ).1 hk)]
  exact (h.1 p hp).2

lemma symmetrize_all {σ : Fin d → ℝ} {c : ℝ} :
    ∀ ts : List (Fin d), ts.Nodup → ∀ L : List (Multiset (Fin n) × ℝ), Basics (σ ∘ τ) c L →
      (∀ l, τ l ∉ ts → 1 ≤ cov L l) →
      (∀ t ∈ ts, (#(univ.filter fun i => τ i = t) : ℝ) ≤
        ∑ l ∈ univ.filter (fun i => τ i = t), cov L l) →
      ∃ L', Basics (σ ∘ τ) c L' ∧ ∀ l, 1 ≤ cov L' l
  | [], _, L, hb, hdone, _ => ⟨L, hb, fun l => hdone l (by simp)⟩
  | t :: ts, hnd, L, hb, hdone, hund => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hK : lab τ t = []
    · -- no labels of this type
      refine symmetrize_all ts hnd'.2 L hb (fun l hl => hdone l ?_) (fun t' ht' => hund t' (by simp [ht']))
      intro hl'
      rcases List.mem_cons.mp hl' with h | h
      · have : l ∈ lab τ t := (mem_lab τ).2 h
        rw [hK] at this; simp at this
      · exact hl h
    · set L1 := symm τ t (lab τ t) L
      have hKnd : (lab τ t).Nodup := Finset.nodup_toList _
      have hKt : ∀ k ∈ lab τ t, τ k = t := fun k hk => (mem_lab τ).1 hk
      refine symmetrize_all ts hnd'.2 L1 (symm_basics τ t hK hb) (fun l hl => ?_) (fun t' ht' => ?_)
      · by_cases hlt : τ l = t
        · rw [cov_symm_of_mem τ t _ hKnd hKt L ((mem_lab τ).2 hlt), acov_eq, length_lab]
          have := hund t (by simp)
          have hpos : (0 : ℝ) < #(univ.filter fun i => τ i = t) := by
            rw [← length_lab]; have := List.length_pos_iff.mpr hK; positivity
          rw [le_div_iff₀ hpos, one_mul]
          exact this
        · rw [cov_symm_of_ne τ t _ hK hKt L hlt]
          exact hdone l (by simp [hlt, hl])
      · have htt : t' ≠ t := fun h => hnd'.1 (h ▸ ht')
        have : ∑ l ∈ univ.filter (fun i => τ i = t'), cov L1 l =
            ∑ l ∈ univ.filter (fun i => τ i = t'), cov L l :=
          Finset.sum_congr rfl fun l hl => cov_symm_of_ne τ t _ hK hKt L
            (by rw [(Finset.mem_filter.mp hl).2]; exact htt)
        rw [this]; exact hund t' (by simp [ht'])

/-- **Type and label LPs (type to label).** A type solution of cost `c` yields a label solution of cost
`c`. -/
theorem lple_of_typeLPle {σ : Fin d → ℝ} (hσ : ∀ t, 0 ≤ σ t) {τ : Fin n → Fin d} {c : ℝ}
    (h : TypeLPle σ τ c) : LPle (σ ∘ τ) c := by
  classical
  obtain ⟨m, Q, x, hx, hfit, hc, hcov⟩ := h
  -- a representative label for each type that has labels
  let rep : Fin d → Multiset (Fin n) := fun t =>
    if hK : lab τ t ≠ [] then {(lab τ t).head hK} else 0
  let P0 : Fin m → Multiset (Fin n) := fun j => ∑ t, Q j t • rep t
  let L0 : List (Multiset (Fin n) × ℝ) := (List.finRange m).map fun j => (P0 j, x j)
  have hrep : ∀ t (hK : lab τ t ≠ []), τ ((lab τ t).head hK) = t := fun t hK =>
    (mem_lab τ).1 (List.head_mem hK)
  have hocc : ∀ j t, lab τ t ≠ [] → (Q j t : ℝ) ≤ occ τ t (P0 j) := by
    intro j t hK
    have hsub : Q j t • rep t ≤ P0 j :=
      Finset.single_le_sum (f := fun t => Q j t • rep t) (fun _ _ => Multiset.zero_le _) (mem_univ t)
    have h1 : occ τ t (Q j t • rep t) = Q j t := by
      simp only [rep, dif_pos hK, Multiset.nsmul_singleton, occ]
      rw [Multiset.filter_eq_self.mpr (fun a ha => by
        rw [Multiset.eq_of_mem_replicate ha]; exact hrep t hK)]
      simp
    have h2 : occ τ t (Q j t • rep t) ≤ occ τ t (P0 j) :=
      Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
    exact_mod_cast h1 ▸ h2
  have hload : ∀ j, load (σ ∘ τ) (P0 j) ≤ ∑ t, (Q j t : ℝ) * σ t := by
    intro j
    have hl : ∀ t, load (σ ∘ τ) (rep t) ≤ σ t := by
      intro t
      by_cases hK : lab τ t ≠ []
      · show load (σ ∘ τ) (if hK : lab τ t ≠ [] then {(lab τ t).head hK} else 0) ≤ σ t
        rw [dif_pos hK]; simp [load, hrep t hK]
      · show load (σ ∘ τ) (if hK : lab τ t ≠ [] then {(lab τ t).head hK} else 0) ≤ σ t
        rw [dif_neg hK]; simp [load, hσ t]
    rw [load_eq_sum_count]
    calc ∑ i, ((P0 j).count i : ℝ) * (σ ∘ τ) i
        = ∑ t, (Q j t : ℝ) * load (σ ∘ τ) (rep t) := by
          simp only [P0, Multiset.count_sum', Multiset.count_nsmul, load_eq_sum_count]
          push_cast
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ t, (Q j t : ℝ) * σ t :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hl t) (Nat.cast_nonneg _)
  have hb : Basics (σ ∘ τ) c L0 := by
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨hx j, (hload j).trans (hfit j)⟩
    · unfold cost
      simp only [L0, List.map_map]
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      exact hc
  have hacov : ∀ t, lab τ t ≠ [] →
      (#(univ.filter fun i => τ i = t) : ℝ) ≤ ∑ l ∈ univ.filter (fun i => τ i = t), cov L0 l := by
    intro t hK
    rw [← acov_eq]
    refine (hcov t).trans ?_
    unfold acov
    simp only [L0, List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hocc j t hK) (hx j)
  obtain ⟨L', hL', hcov'⟩ := symmetrize_all τ (List.finRange d) (List.nodup_finRange d) L0 hb
    (fun l hl => absurd (List.mem_finRange _) hl)
    (fun t _ => by
      by_cases hK : lab τ t ≠ []
      · exact hacov t hK
      · push Not at hK
        have : univ.filter (fun i => τ i = t) = ∅ := by
          ext l; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hl; have := (mem_lab τ).2 hl; rw [hK] at this; simp at this
        simp [this])
  exact lple_of_list L' (fun p hp => (hL'.1 p hp).1) (fun p hp => (hL'.1 p hp).2) hL'.2 hcov'

/-- **Type and label LPs (label to type).** Projecting a label solution onto types. -/
theorem typeLPle_of_lple {σ : Fin d → ℝ} {τ : Fin n → Fin d} {c : ℝ}
    (h : LPle (σ ∘ τ) c) : TypeLPle σ τ c := by
  classical
  obtain ⟨m, P, x, hx, hfit, hc, hcov⟩ := h
  refine ⟨m, fun j t => occ τ t (P j), x, hx, fun j => ?_, hc, fun t => ?_⟩
  · have := hfit j
    unfold Fits at this
    rw [load_eq_sum_count] at this
    calc ∑ t, ((occ τ t (P j) : ℕ) : ℝ) * σ t
        = ∑ t, ∑ i ∈ univ.filter (fun i => τ i = t), ((P j).count i : ℝ) * (σ ∘ τ) i := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [occ_eq_nat]; push_cast; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by
            simp [(Finset.mem_filter.mp hi).2]
      _ = ∑ i, ((P j).count i : ℝ) * (σ ∘ τ) i := by
          rw [← Finset.sum_fiberwise univ τ]
      _ ≤ 1 := this
  · calc (#(univ.filter fun i => τ i = t) : ℝ)
        = ∑ i ∈ univ.filter (fun i => τ i = t), (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ univ.filter (fun i => τ i = t), ∑ j, x j * ((P j).count i : ℝ) :=
          Finset.sum_le_sum fun i _ => hcov i
      _ = ∑ j, x j * ((occ τ t (P j) : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [occ_eq_nat]; push_cast; rw [Finset.mul_sum]

/-- **Type and label LPs.** The type LP and the label LP have the same feasible costs. -/
theorem typeLPle_iff {σ : Fin d → ℝ} (hσ : ∀ t, 0 ≤ σ t) {τ : Fin n → Fin d} {c : ℝ} :
    TypeLPle σ τ c ↔ LPle (σ ∘ τ) c :=
  ⟨lple_of_typeLPle hσ, typeLPle_of_lple⟩

end Mirup
