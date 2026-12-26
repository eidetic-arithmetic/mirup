import Mirup.Deficiency.CaseOne
import Mirup.Deficiency.CaseTwo
import Mirup.Deficiency.CaseFour
import Mirup.Sizes

/-!
# The deficiency theorem and the bound on the number of large items

Let `k ≥ 7` and `LP ≤ k`. If the number `n` of items larger than `1/k` satisfies
`0 ≤ q = k(k-1) - n ≤ ⌊(k+1)/3⌋`, the instance packs into `k + 1` bins.
-/

open Finset

namespace Mirup.Deficiency

variable {n k q : ℕ} {s : Sizes n} {Lf : List (Multiset (Fin n) × ℝ)}

/-- Trial `t` succeeds: the heavy items and some `k - q - t - a` light labels fit in a bin of
`k - q - t` items. -/
def Succ (k q : ℕ) (s : Sizes n) (t : ℕ) : Prop :=
  t ≤ #(Hv k s) + 1 ∧ ∃ J ⊆ Lt k s, #J + q + t + #(Hv k s) = k ∧
    ∑ i ∈ Hv k s, wt k s i + ∑ i ∈ J, wt k s i ≤ q + t

/-- Case (iii): some trial succeeds unless we are at the exceptional boundary. -/
lemma exists_succ (H : Hyp k q s Lf)
    (hnb : ¬ (k + 1 = 3 * q ∧ #(Hv k s) = q ∧ (2 * q : ℝ) - 1 < ∑ i ∈ Hv k s, wt k s i)) :
    ∃ t, Succ k q s t := by
  classical
  have hk := H.hk
  have hn := H.hn
  have hq := H.hq
  set a := #(Hv k s) with ha
  set w := wt k s with hw
  set h := ∑ i ∈ Hv k s, w i with hh
  have haq : a ≤ q := card_Hv_le H
  have hLtc : #(Lt k s) + a = n := card_Lt
  have hhq : h ≤ q + a := heavy_le H
  by_cases hgen : q + 2 * a + 1 ≤ k
  · -- trial `a + 1` succeeds by averaging
    set j := k - q - 2 * a - 1 with hj
    have hjn : j * (k + q) ≤ #(Lt k s) := by
      have hn' : (n : ℤ) + q = k * (k - 1) := by
        have := congrArg (Nat.cast (R := ℤ)) hn; push_cast [(by omega : 1 ≤ k)] at this; exact this
      have hj' : (j : ℤ) = k - q - 2 * a - 1 := by
        rw [hj]; push_cast [(by omega : q + 2 * a + 1 ≤ k), (by omega : q ≤ k),
          (by omega : q + 2 * a ≤ k)]
        omega
      have hL' : (#(Lt k s) : ℤ) + a = n := by exact_mod_cast hLtc
      have : (j : ℤ) * (k + q) ≤ #(Lt k s) := by
        rw [hj']
        have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg _
        have : (0 : ℤ) ≤ a * (2 * k + 2 * q - 1) + q ^ 2 := by
          have : (1 : ℤ) ≤ 2 * k + 2 * q - 1 := by
            have : (7 : ℤ) ≤ k := by exact_mod_cast hk
            have : (0 : ℤ) ≤ q := Nat.cast_nonneg _
            linarith
          positivity
        nlinarith
      exact_mod_cast this
    have hjL : j ≤ #(Lt k s) := by
      have : j ≤ j * (k + q) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    obtain ⟨J, hJL, hJc, hJl⟩ := exists_lightest w (Lt k s) hjL
    have havg := avg_lightest w (Lt k s) J hJL hJl
    rw [hJc] at havg
    have hWL : ∑ i ∈ Lt k s, w i ≤ k + q := by
      have := H.hW
      rw [sum_split (k := k) (s := s)] at this
      have : 0 ≤ h := le_trans (Nat.cast_nonneg _) (heavy_ge H)
      linarith
    have hLpos : 0 < #(Lt k s) := by
      have : 0 < j * (k + q) ∨ j = 0 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · exact Or.inr h0
        · exact Or.inl (Nat.mul_pos h0 (by omega))
      rcases this with h1 | h1
      · omega
      · have : #(Lt k s) + a = n := hLtc
        have : k ≤ n := by
          have : k + q ≤ k * (k - 1) := by
            have : 2 ≤ k - 1 := by omega
            nlinarith
          omega
        omega
    have hJw : ∑ i ∈ J, w i ≤ 1 := by
      have hL : (0 : ℝ) < #(Lt k s) := by exact_mod_cast hLpos
      have h1 : (#(Lt k s) : ℝ) * ∑ i ∈ J, w i ≤ j * (k + q) := by
        calc _ ≤ (j : ℝ) * ∑ i ∈ Lt k s, w i := havg
          _ ≤ j * (k + q) := mul_le_mul_of_nonneg_left hWL (Nat.cast_nonneg _)
      have h2 : ((j * (k + q) : ℕ) : ℝ) ≤ #(Lt k s) := by exact_mod_cast hjn
      push_cast at h2
      have : (#(Lt k s) : ℝ) * ∑ i ∈ J, w i ≤ #(Lt k s) * 1 := by linarith
      exact le_of_mul_le_mul_left this hL
    refine ⟨a + 1, le_rfl, J, hJL, by omega, ?_⟩
    push_cast
    linarith
  · push Not at hgen
    have haq' : a = q := by omega
    by_cases hk3 : k = 3 * q
    · refine ⟨q, by omega, ∅, Finset.empty_subset _, by simp; omega, ?_⟩
      simp only [Finset.sum_empty, add_zero]
      rw [haq'] at hhq
      linarith
    · have hk1 : k + 1 = 3 * q := by omega
      have hh2 : h ≤ 2 * q - 1 := by
        by_contra hcon
        push Not at hcon
        exact hnb ⟨hk1, haq', hcon⟩
      refine ⟨q - 1, by omega, ∅, Finset.empty_subset _, by simp; omega, ?_⟩
      simp only [Finset.sum_empty, add_zero]
      have : ((q - 1 : ℕ) : ℝ) = q - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]
      linarith

/-- **Deficiency theorem, normal-form version.** -/
theorem packs_of_hyp (H : Hyp k q s Lf) : Packs s (k + 1) := by
  classical
  by_cases hb : k + 1 = 3 * q ∧ #(Hv k s) = q ∧ (2 * q : ℝ) - 1 < ∑ i ∈ Hv k s, wt k s i
  · exact case_four H hb.1 hb.2.1 hb.2.2
  have hex := exists_succ H hb
  let t := Nat.find hex
  obtain ⟨hta, J, hJ, hJc, hJfit⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hJc hJfit
    exact case_two H J hJ (by omega) (by simpa using hJfit)
  · refine case_one H hpos hta J hJ hJc hJfit fun J' hJ' hJ'c => ?_
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    by_contra hcon
    push Not at hcon
    apply hmin
    refine ⟨by omega, J', hJ', by omega, ?_⟩
    have : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    linarith

/-- **Deficiency theorem, large items.** -/
theorem deficiency_large (hk : 7 ≤ k) (hs : ∀ i, 1 / (k : ℝ) < s i) (hlp : LPle s k)
    (hn : n + q = k * (k - 1)) (hq : 3 * q ≤ k + 1) : Packs s (k + 1) := by
  have hk0 : 0 < k := by omega
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    have := hs i; have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  obtain ⟨Lf, h0, hc, hw, hl, hcov, hF⟩ := full_patterns (by omega) hs hlp hn
  exact packs_of_hyp (Lf := Lf)
    { hk := hk, hn := hn, hq := hq, hs0 := hs0, hw0 := wt_pos hk0 hs,
      hW := total_weight hs0 hn (by omega) hlp, hex := deficiency_ineq (by omega) hs hlp hn,
      hex0 := ex_nonneg hk0 hs, hexn := ex_nat hk0 hs, hL0 := h0, hLc := hc, hLw := hw,
      hLl := hl, hLcov := hcov, hLF := hF }

/-- **Deficiency theorem.** If `LP ≤ k`, `k ≥ 7`, and the number `N` of items
larger than `1/k` satisfies `N ≤ k(k-1) ≤ N + ⌊(k+1)/3⌋`, the instance packs into `k + 1`
bins. -/
theorem deficiency (hk : 7 ≤ k) (hpos : ∀ i, 0 < s i) (hlp : LPle s k)
    (hN : k * (k - 1) ≤ #(univ.filter fun i => 1 / (k : ℝ) < s i) + (k + 1) / 3)
    (hN' : #(univ.filter fun i => 1 / (k : ℝ) < s i) ≤ k * (k - 1)) : Packs s (k + 1) := by
  classical
  have hk0 : 0 < k := by omega
  set S := univ.filter fun i => 1 / (k : ℝ) < s i with hS
  refine packs_of_large hpos hk0 hlp S (fun i => by simp [hS]) ?_
  let ef : Fin #S → Fin n := fun i => (S.equivFin.symm i).1
  have hef : Function.Injective ef := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
  let e : Fin #S ↪ Fin n := ⟨ef, hef⟩
  have heS : ∀ i', e i' ∈ S := fun i' => (S.equivFin.symm i').2
  have hmapS : univ.map e = S := by
    ext i; simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i', rfl⟩; exact heS i'
    · intro hi; exact ⟨S.equivFin ⟨i, hi⟩, by simp [e, ef]⟩
  have hpack : Packs (s ∘ e) (k + 1) := by
    refine deficiency_large (q := k * (k - 1) - #S) hk (fun i => ?_)
      (hlp.comap (fun i => (hpos i).le) e) (by omega) (by omega)
    have := heS i; simp only [hS, mem_filter, mem_univ, true_and] at this; exact this
  have := packsOn_of_comp (by omega) s e hpack
  rwa [hmapS] at this

/-- **Cardinality.** With `LP ≤ k`, at most `k(k-1)` items exceed `1/k`. -/
theorem card_large_le (hk : 1 ≤ k) (hpos : ∀ i, 0 < s i) (hlp : LPle s k) :
    #(univ.filter fun i => 1 / (k : ℝ) < s i) ≤ k * (k - 1) := by
  classical
  set S := univ.filter fun i => 1 / (k : ℝ) < s i with hS
  let ef : Fin #S → Fin n := fun i => (S.equivFin.symm i).1
  have hef : Function.Injective ef := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
  let e : Fin #S ↪ Fin n := ⟨ef, hef⟩
  have heS : ∀ i', e i' ∈ S := fun i' => (S.equivFin.symm i').2
  have hlpS := hlp.comap (fun i => (hpos i).le) e
  have hsS : ∀ i, 1 / (k : ℝ) < (s ∘ e) i := fun i => by
    have := heS i; simp only [hS, mem_filter, mem_univ, true_and] at this; exact this
  obtain ⟨L, h0, hfit, hc, hcov⟩ := list_of_lple hlpS
  have h1 : (#S : ℝ) ≤ ∑ i, cov L i := by
    calc (#S : ℝ) = ∑ _i : Fin #S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcov i
  rw [sum_cov] at h1
  have h2 : (L.map fun p => p.2 * (p.1.card : ℝ)).sum ≤ (L.map fun p => p.2 * ((k : ℝ) - 1)).sum :=
    list_sum_le fun p hp => by
      have := (pattern_ex (by omega) hsS p.1 (hfit p hp)).2
      have : (p.1.card : ℝ) ≤ k - 1 := by
        have : ((p.1.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hk] at this; simpa using this
      exact mul_le_mul_of_nonneg_left this (h0 p hp)
  have h3 : (L.map fun p => p.2 * ((k : ℝ) - 1)).sum = cost L * (k - 1) := by
    unfold cost; rw [List.sum_map_mul_right]
  have hk1 : (0 : ℝ) ≤ k - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have : (#S : ℝ) ≤ k * (k - 1) := by nlinarith
  have : ((#S : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hk]; linarith
  exact_mod_cast this

/-- **Large-item bound.** A counterexample to MIRUP with LP ceiling `k ≥ 8` has at most
`k(k-1) - ⌊(k+1)/3⌋ - 1` items larger than `1/k`. -/
theorem large_items_bound (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1) (c : ℝ) (hc : LPle s c)
    (hk : 8 ≤ ⌈c⌉₊) (hfail : ¬ Packs s (⌈c⌉₊ + 1)) :
    #(univ.filter fun i => 1 / (⌈c⌉₊ : ℝ) < s i) + (⌈c⌉₊ + 1) / 3 + 1 ≤ ⌈c⌉₊ * (⌈c⌉₊ - 1) := by
  set k := ⌈c⌉₊ with hkdef
  have hlp : LPle s k := hc.mono (Nat.le_ceil c)
  by_contra hcon
  push Not at hcon
  -- at most `k(k-1)` items exceed `1/k` (cardinality)
  have hcard := card_large_le (by omega) hpos hlp
  exact hfail (deficiency (by omega) hpos hlp (by omega) hcard)

end Mirup.Deficiency
