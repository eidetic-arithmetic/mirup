import Mirup.Sizes
import Mirup.Profile.Triple

/-!
# Exact-volume triples: the fractional remainder

Types `Fin t` have sizes `σ`, strictly decreasing. The remainder consists of `3 h` items whose
type counts are `∑ j, x j * Q j`, where the `r ≤ 14` columns `Q j` are linearly independent full
triples and `x j ∈ (0, 1)`. It packs into `h + 1` bins: for `h ≤ 7` by the LP bound, otherwise by
`Π(3, 5)` and `Π(3, 6)`.
-/

open Finset

namespace Mirup.ExactVolume

variable {n t r : ℕ}

/-- The number of items of type `i`. -/
def cnt (τ : Fin n → Fin t) (i : Fin t) : ℕ := #(univ.filter fun a => τ a = i)

lemma sum_cnt (τ : Fin n → Fin t) : ∑ i, cnt τ i = n := by
  unfold cnt
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]; simp

lemma prefix_eq (τ : Fin n → Fin t) (i : Fin t) :
    #(univ.filter fun a => τ a ≤ i) = ∑ j ∈ univ.filter (· ≤ i), cnt τ j := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := τ) (t := univ.filter (· ≤ i))
    (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.mp hj).2, h⟩⟩

/-- A remainder of full triples. -/
structure Rem (σ : Fin t → ℝ) (τ : Fin n → Fin t) (Q : Fin r → Fin t → ℕ) (x : Fin r → ℝ)
    (h : ℕ) : Prop where
  anti : StrictAnti σ
  pos : ∀ i, 0 < σ i
  le1 : ∀ i, σ i ≤ 1
  card : ∀ j, ∑ i, Q j i = 3
  full : ∀ j, ∑ i, (Q j i : ℝ) * σ i = 1
  x0 : ∀ j, 0 < x j
  x1 : ∀ j, x j < 1
  cover : ∀ i, (cnt τ i : ℝ) = ∑ j, x j * Q j i
  size : n = 3 * h
  indep : LinearIndependent ℝ (fun j i => (Q j i : ℝ))

variable {σ : Fin t → ℝ} {τ : Fin n → Fin t} {Q : Fin r → Fin t → ℕ} {x : Fin r → ℝ} {h : ℕ}

lemma Rem.sum_x (H : Rem σ τ Q x h) : ∑ j, x j = h := by
  have h1 : ((∑ i, cnt τ i : ℕ) : ℝ) = 3 * ∑ j, x j := by
    push_cast
    simp_rw [H.cover]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    have : ∑ i, (Q j i : ℝ) = 3 := by exact_mod_cast H.card j
    rw [this]; ring
  rw [sum_cnt, H.size] at h1; push_cast at h1; linarith

/-- The types that occur in some column. -/
def used (Q : Fin r → Fin t → ℕ) : Finset (Fin t) := univ.filter fun i => ∃ j, Q j i ≠ 0

lemma zero_of_not_used {i : Fin t} (hi : i ∉ used Q) (j : Fin r) : Q j i = 0 := by
  by_contra hc; exact hi (by simp only [used, mem_filter, mem_univ, true_and]; exact ⟨j, hc⟩)

/-- The surplus is at least one in every used type. -/
lemma Rem.used_le (H : Rem σ τ Q x h) : #(used Q) + 3 * h ≤ 3 * r := by
  have h1 : ∀ i ∈ used Q, cnt τ i + 1 ≤ ∑ j, Q j i := by
    intro i hi
    simp only [used, mem_filter, mem_univ, true_and] at hi
    obtain ⟨j0, hj0⟩ := hi
    have : (cnt τ i : ℝ) < ∑ j, (Q j i : ℝ) := by
      rw [H.cover]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩
      · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (H.x1 j).le
      · exact mul_lt_of_lt_one_left (by exact_mod_cast Nat.pos_of_ne_zero hj0) (H.x1 j0)
    exact_mod_cast this
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ i ∈ used Q, cnt τ i = 3 * h := by
    rw [Finset.sum_subset (Finset.subset_univ _), sum_cnt, H.size]
    intro i _ hi
    have := H.cover i
    simp only [zero_of_not_used hi, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at this
    exact_mod_cast this
  have h4 : ∑ i ∈ used Q, ∑ j, Q j i = 3 * r := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [zero_of_not_used hi]),
      Finset.sum_comm]
    simp [H.card, mul_comm]
  simp at h2
  omega

/-- The columns stay independent when restricted to the used types. -/
lemma Rem.indep_used (H : Rem σ τ Q x h) (g : Fin r → ℝ)
    (hg : ∀ i ∈ used Q, ∑ j, g j * (Q j i : ℝ) = 0) : ∀ j, g j = 0 := by
  refine Fintype.linearIndependent_iff.mp H.indep g ?_
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hi : i ∈ used Q
  · exact hg i hi
  · simp [zero_of_not_used hi]

/-- Unless all used sizes are `1/3`, the columns span a space of dimension below the number of
used types. -/
lemma Rem.rank (H : Rem σ τ Q x h) (hβ : ∃ i ∈ used Q, σ i ≠ 1 / 3) : r + 1 ≤ #(used Q) := by
  classical
  let w : Option (Fin r) → (used Q → ℝ) := fun o i => match o with
    | none => σ i - 1 / 3
    | some j => Q j i
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ i ∈ used Q, g none * (σ i - 1 / 3) + ∑ j, g (some j) * (Q j i : ℝ) = 0 := by
      intro i hi
      have := congrFun hg ⟨i, hi⟩
      simpa [Fintype.sum_option, w] using this
    have horth : ∀ j, ∑ i ∈ used Q, (Q j i : ℝ) * (σ i - 1 / 3) = 0 := by
      intro j
      rw [Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by simp [zero_of_not_used hi])]
      have h3 : ∑ i, (Q j i : ℝ) = 3 := by exact_mod_cast H.card j
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, H.full, ← Finset.sum_mul, h3]; norm_num
    have h0 : g none = 0 := by
      have h1 : ∑ i ∈ used Q,
          (g none * (σ i - 1 / 3) + ∑ j, g (some j) * (Q j i : ℝ)) * (σ i - 1 / 3) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hg' i hi, zero_mul]
      have h2 : ∑ i ∈ used Q,
          (g none * (σ i - 1 / 3) + ∑ j, g (some j) * (Q j i : ℝ)) * (σ i - 1 / 3) =
          g none * ∑ i ∈ used Q, (σ i - 1 / 3) ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := used Q)]
        have : ∑ j, ∑ i ∈ used Q, g (some j) * (Q j i : ℝ) * (σ i - 1 / 3) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            simp_rw [mul_assoc]; rw [← Finset.mul_sum, horth, mul_zero]
        rw [this, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2] at h1
      obtain ⟨i0, hi0, hne⟩ := hβ
      have hpos : 0 < ∑ i ∈ used Q, (σ i - 1 / 3) ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨i0, hi0, by have : σ i0 - 1 / 3 ≠ 0 := sub_ne_zero.mpr hne; positivity⟩
      exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
    have hs := H.indep_used (fun j => g (some j)) (fun i hi => by
      have := hg' i hi; rwa [h0, zero_mul, zero_add] at this)
    intro o; cases o with
    | none => exact h0
    | some j => exact hs j
  have := hw.fintype_card_le_finrank
  simpa using this

lemma Rem.rank_le (H : Rem σ τ Q x h) : r ≤ #(used Q) := by
  classical
  have hw : LinearIndependent ℝ (fun (j : Fin r) (i : used Q) => (Q j i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine H.indep_used g fun i hi => ?_
    have := congrFun hg ⟨i, hi⟩
    simpa using this
  have := hw.fintype_card_le_finrank
  simpa using this

/-- **Bound on the remainder.** Either there are no columns, or `3 h ≤ 2 r - 1`. -/
lemma Rem.height (H : Rem σ τ Q x h) : r = 0 ∨ 3 * h + 1 ≤ 2 * r := by
  by_cases hβ : ∃ i ∈ used Q, σ i ≠ 1 / 3
  · right; have := H.rank hβ; have := H.used_le; omega
  · push Not at hβ
    have h1 : #(used Q) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      H.anti.injective ((hβ a ha).trans (hβ b hb).symm)
    have h2 := H.rank_le
    rcases (by omega : r = 0 ∨ r = 1) with h0 | h0
    · exact Or.inl h0
    · subst h0
      have hs := H.sum_x
      have h3 := H.x0 0
      have h4 := H.x1 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
      rw [hs] at h3 h4
      have h5 : 0 < h := by exact_mod_cast h3
      have h6 : h < 1 := by exact_mod_cast h4
      omega

/-- **The remainder packs into `h + 1` bins.** -/
theorem Rem.packs (H : Rem σ τ Q x h) (hr : r ≤ 14) : Packs (σ ∘ τ) (h + 1) := by
  classical
  have hsx := H.sum_x
  by_cases h7 : h ≤ 7
  · have hlp : LPle (σ ∘ τ) (h : ℝ) := by
      refine lple_of_typeLPle (fun i => (H.pos i).le)
        ⟨r, Q, x, fun j => (H.x0 j).le, fun j => (H.full j).le, hsx.le, fun i => ?_⟩
      exact (H.cover i).le
    have := mirup_of_le_seven (σ ∘ τ) (fun a => H.pos _) (fun a => H.le1 _)
      (by exact_mod_cast h7) hlp
    simpa using this
  push Not at h7
  have hh := H.height
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 : (h : ℝ) = 0 := by simpa using hsx.symm
    have h1 : h = 0 := by exact_mod_cast h0
    omega
  have hq : r - h = 5 ∨ r - h = 6 := by omega
  have hPi : Profile.Pi 3 (r - h) := by
    rcases hq with e | e <;> rw [e]
    · exact Profile.pi_three_five
    · exact Profile.pi_three_six
  -- prefix counts of the columns
  let B : Fin t → Fin r → ℕ := fun i j => ∑ i' ∈ univ.filter (· ≤ i), Q j i'
  let D : Fin t → ℕ := fun i => #(univ.filter fun a => τ a ≤ i)
  have hD : ∀ i, (D i : ℝ) = ∑ j, x j * (B i j : ℝ) := by
    intro i
    simp only [D, B]; rw [prefix_eq]; push_cast
    simp_rw [H.cover, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hDB : ∀ i, D i ≤ ∑ j, B i j := by
    intro i
    have : (D i : ℝ) ≤ ∑ j, (B i j : ℝ) := by
      rw [hD]
      exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (H.x1 j).le
    exact_mod_cast this
  obtain ⟨J, hJ, hJE⟩ := Profile.compress hPi B
    (fun j a b hab => Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.trans hab)
      (fun _ _ _ => Nat.zero_le _))
    (fun i j => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)).trans (H.card j).le)
    (fun j => 1 - x j) (fun j => by linarith [H.x1 j]) (fun j => by linarith [H.x0 j])
    (by
      rw [Finset.sum_sub_distrib, hsx, Nat.cast_sub (by omega)]; simp)
    (fun i => ∑ j, B i j - D i) (fun i => by
      rw [Nat.cast_sub (hDB i), hD]; push_cast
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun _ _ => by ring).le)
  -- the remaining columns
  set R := univ \ J
  have hR : #R = h + 1 := by
    simp only [R]; rw [Finset.card_univ_sdiff, Fintype.card_fin, hJ]; omega
  let e : Fin (h + 1) ≃ R := ((R.equivFin).trans (finCongr hR)).symm
  refine Slots.packs_of_accom σ (fun i => (H.pos i).le) H.anti.antitone τ (fun c => Q (e c))
    (fun c => (H.full _).le) ((Slots.accom_iff _ _).2 fun i => ?_)
  have h1 : ∑ c, ∑ i' ∈ univ.filter (· ≤ i), Q (e c) i' = ∑ j ∈ R, B i j := by
    rw [← Finset.sum_coe_sort R]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [h1]
  have h2 : ∑ j ∈ R, B i j + ∑ j ∈ J, B i j = ∑ j, B i j :=
    Finset.sum_sdiff (Finset.subset_univ J)
  have h3 := hJE i
  have h4 := hDB i
  change D i ≤ _
  omega

end Mirup.ExactVolume
