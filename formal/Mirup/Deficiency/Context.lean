import Mirup.Deficiency.Setup

/-!
# The normal form and the deficiency inequality

For an instance of items larger than `1/k` with `LP ≤ k` and `n = k(k-1) - q` items:
* the total weight `∑ (k sᵢ - 1)` is at most `k + q`;
* `∑ᵢ (⌈wᵢ⌉ - 1) ≤ q` (the deficiency inequality);
* full patterns (`k - 1` labels) of an exact cover carry mass at least `k - q`, weigh at most
  `1`, and contain only items of weight at most `1`.
-/

open Finset

namespace Mirup.Deficiency

variable {n : ℕ}

/-- An LP solution as a weighted list of patterns. -/
lemma list_of_lple {s : Sizes n} {c : ℝ} (h : LPle s c) :
    ∃ L : List (Multiset (Fin n) × ℝ), (∀ p ∈ L, 0 ≤ p.2) ∧ (∀ p ∈ L, Fits s p.1) ∧
      cost L ≤ c ∧ ∀ i, 1 ≤ cov L i := by
  obtain ⟨m, P, x, hx, hP, hc, hcov⟩ := h
  refine ⟨List.ofFn fun j => (P j, x j), ?_, ?_, ?_, fun i => ?_⟩
  · intro p hp; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hx j
  · intro p hp; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hP j
  · unfold cost; rw [List.map_ofFn, List.sum_ofFn]; exact hc
  · unfold cov; rw [List.map_ofFn, List.sum_ofFn]; exact hcov i

variable {k : ℕ} {s : Sizes n}

lemma wt_pos (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (i : Fin n) : 0 < wt k s i := by
  have := hs i
  rw [div_lt_iff₀ (by positivity)] at this
  unfold wt; linarith [mul_comm (s i) (k : ℝ)]

lemma total_weight (hs0 : ∀ i, 0 ≤ s i) {q : ℕ} (hn : n + q = k * (k - 1)) (hk : 1 ≤ k)
    (hlp : LPle s k) : ∑ i, wt k s i ≤ k + q := by
  have hv := volume_le s hs0 hlp
  have hnq : (n : ℝ) + q = k * (k - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hn; push_cast [Nat.cast_sub hk] at this; linarith
  unfold wt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

/-- The integer part counted by the deficiency inequality. -/
noncomputable def ex (k : ℕ) (s : Sizes n) (i : Fin n) : ℝ := (⌈wt k s i⌉₊ : ℝ) - 1

lemma ex_nonneg (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (i : Fin n) : 0 ≤ ex k s i := by
  have : 1 ≤ ⌈wt k s i⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact wt_pos hk hs i)
  unfold ex; have : (1 : ℝ) ≤ ⌈wt k s i⌉₊ := by exact_mod_cast this
  linarith

lemma ex_lt (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (i : Fin n) : ex k s i < wt k s i := by
  unfold ex; have := Nat.ceil_lt_add_one (wt_pos hk hs i).le; linarith

lemma ex_nat (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (i : Fin n) :
    ex k s i = ((⌈wt k s i⌉₊ - 1 : ℕ) : ℝ) := by
  have : 1 ≤ ⌈wt k s i⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact wt_pos hk hs i)
  unfold ex; push_cast [this]; ring

lemma load_ex_nat (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (P : Multiset (Fin n)) :
    ∃ N : ℕ, load (ex k s) P = N := by
  unfold load
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a P ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + (⌈wt k s a⌉₊ - 1), ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, hN, ex_nat hk hs]
    push_cast; ring

/-- Per pattern: `∑_{i ∈ P} (⌈wᵢ⌉ - 1) ≤ k - 1 - |P|`, and `|P| ≤ k - 1`. -/
lemma pattern_ex (hk : 0 < k) (hs : ∀ i, 1 / (k : ℝ) < s i) (P : Multiset (Fin n))
    (hP : Fits s P) : load (ex k s) P ≤ (k : ℝ) - 1 - P.card ∧ P.card ≤ k - 1 := by
  have hw : load (wt k s) P ≤ k - P.card := by
    rw [load_wt]; unfold Fits at hP; nlinarith
  obtain ⟨N, hN⟩ := load_ex_nat hk hs P
  rcases Multiset.empty_or_exists_mem P with rfl | ⟨i, hi⟩
  · simp [load]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk.ne'
  · have hlt : load (ex k s) P < load (wt k s) P := by
      unfold load
      obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hi
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have h1 := ex_lt hk hs i
      have h2 : (P'.map (ex k s)).sum ≤ (P'.map (wt k s)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun j _ => (ex_lt hk hs j).le
      linarith
    have hN' : (N : ℝ) < k - P.card := by rw [← hN]; linarith
    have hcard : P.card < k := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      exact_mod_cast (show (P.card : ℝ) < k by linarith)
    have : N < k - P.card := by
      have : (N : ℝ) < ((k - P.card : ℕ) : ℝ) := by push_cast [hcard.le]; exact hN'
      exact_mod_cast this
    refine ⟨?_, by omega⟩
    rw [hN]
    have : (N : ℝ) ≤ ((k - P.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k - P.card - 1)
    push_cast [show 1 ≤ k - P.card by omega, hcard.le] at this
    linarith

lemma sum_def_eq (L : List (Multiset (Fin n) × ℝ)) :
    (L.map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum =
      ((k : ℝ) - 1) * cost L - (L.map fun p => p.2 * (p.1.card : ℝ)).sum := by
  unfold cost
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `∑ x_P (k - 1 - |P|) ≤ q` for a cover of cost at most `k`. -/
lemma sum_deficiency {q : ℕ} (hk : 1 ≤ k) (hn : n + q = k * (k - 1))
    (L : List (Multiset (Fin n) × ℝ)) (hcost : cost L ≤ k) (hcov : ∀ i, 1 ≤ cov L i) :
    (L.map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum ≤ q := by
  have hnq : (n : ℝ) + q = k * (k - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hn; push_cast [Nat.cast_sub hk] at this; linarith
  rw [sum_def_eq, ← sum_cov]
  have h1 : (n : ℝ) ≤ ∑ i, cov L i := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i, cov L i := Finset.sum_le_sum fun i _ => hcov i
  have hk1 : (0 : ℝ) ≤ k - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  nlinarith

lemma sum_filter_add (L : List (Multiset (Fin n) × ℝ)) (f : Multiset (Fin n) × ℝ → Bool)
    (g : Multiset (Fin n) × ℝ → ℝ) :
    ((L.filter f).map g).sum + ((L.filter fun p => !f p).map g).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    cases h : f p <;> simp [List.filter_cons, h] <;> linarith

lemma list_sum_le' {L : List (Multiset (Fin n) × ℝ)} {f g : Multiset (Fin n) × ℝ → ℝ}
    (h : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum := list_sum_le h

/-- **Deficiency inequality.** `∑ᵢ (⌈wᵢ⌉ - 1) ≤ q`. -/
theorem deficiency_ineq {q : ℕ} (hk : 1 ≤ k) (hs : ∀ i, 1 / (k : ℝ) < s i) (hlp : LPle s k)
    (hn : n + q = k * (k - 1)) : ∑ i, ex k s i ≤ q := by
  obtain ⟨L, h0, hfit, hc, hcov⟩ := list_of_lple hlp
  calc ∑ i, ex k s i ≤ ∑ i, cov L i * ex k s i := Finset.sum_le_sum fun i _ =>
        le_mul_of_one_le_left (ex_nonneg hk hs i) (hcov i)
    _ = (L.map fun p => p.2 * load (ex k s) p.1).sum := sum_cov_mul L _
    _ ≤ (L.map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum := list_sum_le fun p hp =>
        mul_le_mul_of_nonneg_left (pattern_ex hk hs p.1 (hfit p hp)).1 (h0 p hp)
    _ ≤ q := sum_deficiency hk hn L hc hcov

/-- **Full patterns** of an exact cover. -/
theorem full_patterns {q : ℕ} (hk : 2 ≤ k) (hs : ∀ i, 1 / (k : ℝ) < s i) (hlp : LPle s k)
    (hn : n + q = k * (k - 1)) :
    ∃ Lf : List (Multiset (Fin n) × ℝ), (∀ p ∈ Lf, 0 ≤ p.2) ∧ (∀ p ∈ Lf, p.1.card = k - 1) ∧
      (∀ p ∈ Lf, load (wt k s) p.1 ≤ 1) ∧ (∀ p ∈ Lf, ∀ i ∈ p.1, wt k s i ≤ 1) ∧
      (∀ i, cov Lf i ≤ 1) ∧ (k : ℝ) - q ≤ cost Lf := by
  have hk0 : 0 < k := by omega
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    have := hs i; have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  obtain ⟨L0, h00, hfit0, hc0, hcov0⟩ := list_of_lple hlp
  obtain ⟨L, h0, hfit, hcL, hcov, -⟩ := exact_cover hs0 L0 h00 hfit0 hcov0
  have hc : cost L ≤ k := hcL ▸ hc0
  let f : Multiset (Fin n) × ℝ → Bool := fun p => decide (p.1.card = k - 1)
  refine ⟨L.filter f, fun p hp => h0 p (List.mem_of_mem_filter hp), fun p hp => ?_,
    fun p hp => ?_, fun p hp i hi => ?_, fun i => ?_, ?_⟩
  · simpa [f] using (List.mem_filter.mp hp).2
  · have hpL := List.mem_of_mem_filter hp
    have hcard : p.1.card = k - 1 := by simpa [f] using (List.mem_filter.mp hp).2
    rw [load_wt, hcard]
    have := hfit p hpL; unfold Fits at this
    push_cast [show 1 ≤ k by omega]
    nlinarith
  · have hpL := List.mem_of_mem_filter hp
    have hcard : p.1.card = k - 1 := by simpa [f] using (List.mem_filter.mp hp).2
    have h1 := (pattern_ex hk0 hs p.1 (hfit p hpL)).1
    rw [hcard] at h1
    push_cast [show 1 ≤ k by omega] at h1
    have h2 : ex k s i ≤ load (ex k s) p.1 := by
      unfold load
      exact Multiset.single_le_sum (fun x hx => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact ex_nonneg hk0 hs j)
        _ (Multiset.mem_map_of_mem _ hi)
    have h3 : ex k s i ≤ 0 := by linarith
    have h4 : ⌈wt k s i⌉₊ ≤ 1 := by
      unfold ex at h3
      exact_mod_cast (show (⌈wt k s i⌉₊ : ℝ) ≤ 1 by linarith)
    exact (Nat.ceil_le.mp h4).trans (by norm_num)
  · exact (cov_filter_le h0 f i).trans (hcov i).le
  · -- mass of the non-full patterns
    have hsplit := sum_filter_add L f (fun p => p.2)
    have hNF : ((L.filter fun p => !f p).map fun p => p.2).sum ≤
        (L.map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum := by
      have hsplit2 := sum_filter_add L f (fun p => p.2 * ((k : ℝ) - 1 - p.1.card))
      have hF : 0 ≤ ((L.filter f).map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum :=
        List.sum_nonneg fun y hy => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
          have hpL := List.mem_of_mem_filter hp
          have := (pattern_ex hk0 hs p.1 (hfit p hpL)).2
          have : (p.1.card : ℝ) ≤ k - 1 := by
            have : ((p.1.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
            push_cast [show 1 ≤ k by omega] at this; exact this
          exact mul_nonneg (h0 p hpL) (by linarith)
      have hle : ((L.filter fun p => !f p).map fun p => p.2).sum ≤
          ((L.filter fun p => !f p).map fun p => p.2 * ((k : ℝ) - 1 - p.1.card)).sum :=
        list_sum_le fun p hp => by
          have hpL := List.mem_of_mem_filter hp
          have hnf : p.1.card ≠ k - 1 := by simpa [f] using (List.mem_filter.mp hp).2
          have := (pattern_ex hk0 hs p.1 (hfit p hpL)).2
          have : (p.1.card : ℝ) ≤ k - 2 := by
            have : ((p.1.card : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            push_cast [show 2 ≤ k by omega] at this; exact this
          have := h0 p hpL
          nlinarith
      linarith
    rw [sum_def_eq, ← sum_cov] at hNF
    have hcovsum : ∑ i, cov L i = n := by simp [hcov]
    rw [hcovsum] at hNF
    unfold cost at hc hNF ⊢
    have hnq : (n : ℝ) + q = k * (k - 1) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hn; push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
      linarith
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ k - 2 by linarith)
    nlinarith

end Mirup.Deficiency
