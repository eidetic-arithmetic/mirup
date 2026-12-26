import Mirup.Deficiency.Theorem

/-!
# Attainment of `LP*`

`CE c` says that some instance has an LP solution of cost at most `c` but does not pack into
`⌈c⌉ + 1` bins. If such a `c` exists, there is a least one, and it exceeds `7`. The least such
`c` is the least LP value of a counterexample.

Proof: pass to the least ceiling `k₀`, delete items of size at most `1/k₀`, and note that the
LP of an instance with all items above `1/k₀` depends only on its finite family of fitting count
vectors; each such LP attains its minimum by compactness.
-/

open Finset

namespace Mirup

/-- `c` certifies a counterexample to MIRUP. -/
def CE (c : ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ LPle s c ∧ ¬ Packs s (⌈c⌉₊ + 1)

namespace Attain

variable {n K : ℕ}

/-- The LP over a finite family `F` of count vectors. -/
def LPF (F : Finset (Fin n → Fin K)) (c : ℝ) : Prop :=
  ∃ x : (Fin n → Fin K) → ℝ, (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ F → x v = 0) ∧ ∑ v, x v ≤ c ∧
    ∀ i, 1 ≤ ∑ v, x v * ((v i : ℕ) : ℝ)

/-- **A finite LP attains its minimum.** -/
lemma lpf_min (F : Finset (Fin n → Fin K)) {c : ℝ} (h : LPF F c) :
    ∃ c0, LPF F c0 ∧ ∀ c', LPF F c' → c0 ≤ c' := by
  classical
  obtain ⟨x1, hx10, hx1F, hx1c, hx1cov⟩ := h
  set S : Set ((Fin n → Fin K) → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ F → x v = 0) ∧ ∑ v, x v ≤ c ∧
      ∀ i, 1 ≤ ∑ v, x v * ((v i : ℕ) : ℝ)} with hS
  have hsub : S ⊆ Set.pi Set.univ fun _ => Set.Icc 0 c := by
    intro x hx v _
    refine ⟨hx.1 v, ?_⟩
    calc x v ≤ ∑ w, x w := Finset.single_le_sum (fun w _ => hx.1 w) (mem_univ v)
      _ ≤ c := hx.2.2.1
  have hclosed : IsClosed S := by
    have h1 : IsClosed {x : (Fin n → Fin K) → ℝ | ∀ v, 0 ≤ x v} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {x : (Fin n → Fin K) → ℝ | ∀ v, v ∉ F → x v = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
    have h3 : IsClosed {x : (Fin n → Fin K) → ℝ | ∑ v, x v ≤ c} :=
      isClosed_le (by fun_prop) continuous_const
    have h4 : IsClosed {x : (Fin n → Fin K) → ℝ | ∀ i, 1 ≤ ∑ v, x v * ((v i : ℕ) : ℝ)} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    have : S = {x | ∀ v, 0 ≤ x v} ∩ ({x | ∀ v, v ∉ F → x v = 0} ∩
        ({x | ∑ v, x v ≤ c} ∩ {x | ∀ i, 1 ≤ ∑ v, x v * ((v i : ℕ) : ℝ)})) := by
      ext x; simp [hS]
    rw [this]
    exact h1.inter (h2.inter (h3.inter h4))
  have hcomp : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := ⟨x1, hx10, hx1F, hx1c, hx1cov⟩
  obtain ⟨x0, hx0S, hx0min⟩ := hcomp.exists_isMinOn hne
    (by fun_prop : Continuous fun x : (Fin n → Fin K) → ℝ => ∑ v, x v).continuousOn
  refine ⟨∑ v, x0 v, ⟨x0, hx0S.1, hx0S.2.1, le_rfl, hx0S.2.2.2⟩, fun c' ⟨x', hx'0, hx'F, hx'c, hx'cov⟩ => ?_⟩
  by_cases hle : ∑ v, x' v ≤ c
  · exact (hx0min ⟨hx'0, hx'F, hle, hx'cov⟩).trans hx'c
  · push Not at hle
    linarith [hx0S.2.2.1]

/-! ## Count vectors of fitting patterns -/

/-- Fitting count vectors of an instance. -/
noncomputable def fam (K : ℕ) (s : Fin n → ℝ) : Finset (Fin n → Fin K) :=
  by classical exact univ.filter fun v => ∑ i, ((v i : ℕ) : ℝ) * s i ≤ 1

lemma mem_fam {s : Fin n → ℝ} {v : Fin n → Fin K} :
    v ∈ fam K s ↔ ∑ i, ((v i : ℕ) : ℝ) * s i ≤ 1 := by
  classical
  unfold fam; simp

/-- The multiset with count vector `v`. -/
def pat (v : Fin n → Fin K) : Multiset (Fin n) := ∑ i, (v i : ℕ) • ({i} : Multiset (Fin n))

lemma count_pat (v : Fin n → Fin K) (i : Fin n) : (pat v).count i = v i := by
  classical
  unfold pat
  rw [Multiset.count_sum']
  simp [Multiset.count_singleton]

/-- LP over the family gives the LP of the instance. -/
lemma lple_of_lpf {s : Fin n → ℝ} {c : ℝ} (h : LPF (fam K s) c) : LPle s c := by
  classical
  obtain ⟨x, hx0, hxF, hxc, hxcov⟩ := h
  set F := fam K s
  let e : Fin #F ≃ F := F.equivFin.symm
  have hsumF : ∀ g : (Fin n → Fin K) → ℝ, (∀ v, v ∉ F → g v = 0) →
      ∑ j, g (e j).1 = ∑ v, g v := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun v _ hv => hg v hv),
      ← Finset.sum_coe_sort F]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨#F, fun j => pat (e j).1, fun j => x (e j).1,
    fun j => hx0 _, fun j => ?_, ?_, fun i => ?_⟩
  · unfold Fits
    rw [load_eq_sum_count]
    have hv := (e j).2
    rw [mem_fam] at hv
    simpa [count_pat] using hv
  · rw [hsumF x (fun v hv => hxF v hv)]; exact hxc
  · have := hsumF (fun v => x v * ((v i : ℕ) : ℝ)) (fun v hv => by simp [hxF v hv])
    simp only [count_pat]
    rw [this]; exact hxcov i

/-- The count vector of a pattern with fewer than `K` labels. -/
def vec (P : Multiset (Fin n)) (h : P.card < K) : Fin n → Fin K :=
  fun i => ⟨P.count i, lt_of_le_of_lt (Multiset.count_le_card _ _) h⟩

/-- For items above `1/K`, the LP of the instance gives the LP over the family. -/
lemma lpf_of_lple {s : Fin n → ℝ} (hK : 0 < K) (hs : ∀ i, 1 / (K : ℝ) < s i) {c : ℝ}
    (h : LPle s c) : LPF (fam K s) c := by
  classical
  obtain ⟨m, P, x, hx0, hP, hc, hcov⟩ := h
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    have := hs i; have : 0 < 1 / (K : ℝ) := by positivity
    linarith
  -- fitting patterns have fewer than `K` labels
  have hcard : ∀ j, (P j).card < K := by
    intro j
    have hfit := hP j
    unfold Fits at hfit
    rcases Multiset.empty_or_exists_mem (P j) with h0 | ⟨i, hi⟩
    · rw [h0]; simpa using hK
    · have : ((P j).card : ℝ) * (1 / K) < load s (P j) := by
        unfold load
        obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hi
        rw [hQ, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        have h2 : (Q.card : ℝ) * (1 / K) ≤ (Q.map s).sum := by
          have := Multiset.card_nsmul_le_sum (s := Q.map s) (a := 1 / (K : ℝ))
            (fun y hy => by
              obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy; exact (hs j).le)
          simpa [nsmul_eq_mul] using this
        push_cast
        linarith [hs i]
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have : ((P j).card : ℝ) < K := by
        have h3 : ((P j).card : ℝ) * (1 / K) < 1 := lt_of_lt_of_le this hfit
        rwa [mul_one_div, div_lt_one hK'] at h3
      exact_mod_cast this
  let V : Fin m → (Fin n → Fin K) := fun j => vec (P j) (hcard j)
  have hVF : ∀ j, V j ∈ fam K s := fun j => by
    rw [mem_fam]
    have := hP j
    unfold Fits at this
    rw [load_eq_sum_count] at this
    simpa [V, vec] using this
  refine ⟨fun v => ∑ j ∈ univ.filter (fun j => V j = v), x j, fun v =>
    Finset.sum_nonneg fun j _ => hx0 j, fun v hv => Finset.sum_eq_zero fun j hj => ?_, ?_,
    fun i => ?_⟩
  · exact absurd ((Finset.mem_filter.mp hj).2 ▸ hVF j) hv
  · rw [Finset.sum_fiberwise]; exact hc
  · calc (1 : ℝ) ≤ ∑ j, x j * ((P j).count i : ℝ) := hcov i
      _ = ∑ v, (∑ j ∈ univ.filter (fun j => V j = v), x j) * ((v i : ℕ) : ℝ) := by
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise univ V (fun j => x j * ((P j).count i : ℝ))]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j hj => ?_
        have : V j = v := (Finset.mem_filter.mp hj).2
        rw [← this]; rfl

end Attain

open Attain

/-- The LP of an instance whose items all exceed `1/K` attains its minimum. -/
theorem lp_attained_large {n K : ℕ} (hK : 0 < K) {s : Fin n → ℝ} (hs : ∀ i, 1 / (K : ℝ) < s i)
    {c : ℝ} (h : LPle s c) : ∃ c0, LPle s c0 ∧ ∀ c', LPle s c' → c0 ≤ c' := by
  obtain ⟨c0, h0, hmin⟩ := lpf_min (fam K s) (lpf_of_lple hK hs h)
  exact ⟨c0, lple_of_lpf h0, fun c' hc' => hmin c' (lpf_of_lple hK hs hc')⟩

lemma CE.not_mirup {n : ℕ} {s : Fin n → ℝ} {c : ℝ} (hc : LPle s c)
    (hf : ¬ Packs s (⌈c⌉₊ + 1)) : ¬ MIRUP s := fun h => hf (h c hc)

lemma CE.gt_seven {c : ℝ} (h : CE c) : 7 < c := by
  obtain ⟨n, s, hpos, hle, hc, hf⟩ := h
  exact lp_gt_seven_of_counterexample s hpos hle (CE.not_mirup hc hf) hc

/-- Large-item reduction: a certificate `c` of least ceiling `k` is a certificate for an
instance of at most `k (k - 1)` items, all above `1/k`. -/
lemma reduce_large {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hceil : ⌈c⌉₊ = k) (h : CE c) :
    ∃ (n' : ℕ) (s' : Fin n' → ℝ), n' ≤ k * (k - 1) ∧ (∀ i, 1 / (k : ℝ) < s' i) ∧
      (∀ i, s' i ≤ 1) ∧ LPle s' c ∧ ¬ Packs s' (k + 1) := by
  classical
  obtain ⟨n, s, hpos, hle, hc, hf⟩ := h
  rw [hceil] at hf
  have hlpk : LPle s k := hc.mono (hceil ▸ Nat.le_ceil c)
  set S := univ.filter fun i => 1 / (k : ℝ) < s i with hS
  let ef : Fin #S → Fin n := fun i => (S.equivFin.symm i).1
  have hef : Function.Injective ef := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
  let e : Fin #S ↪ Fin n := ⟨ef, hef⟩
  have heS : ∀ i', e i' ∈ S := fun i' => (S.equivFin.symm i').2
  have hmapS : univ.map e = S := by
    ext i; simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i', rfl⟩; exact heS i'
    · intro hi; exact ⟨S.equivFin ⟨i, hi⟩, by simp [e, ef]⟩
  refine ⟨#S, s ∘ e, Deficiency.card_large_le hk hpos hlpk, fun i => ?_, fun i => hle _,
    hc.comap (fun i => (hpos i).le) e, fun hp => hf ?_⟩
  · have := heS i; simp only [hS, mem_filter, mem_univ, true_and] at this; exact this
  · refine packs_of_large hpos (by omega) hlpk S (fun i => by simp [hS]) ?_
    have := packsOn_of_comp (by omega) s e hp
    rwa [hmapS] at this

/-- **Attainment.** If some `c` certifies a counterexample, there is a least
such `c`, and it exceeds `7`. -/
theorem lp_star_attained (hex : ∃ c, CE c) :
    ∃ c0, CE c0 ∧ 7 < c0 ∧ ∀ c, CE c → c0 ≤ c := by
  classical
  have hk : ∃ k, ∃ c, CE c ∧ ⌈c⌉₊ = k := by
    obtain ⟨c, hc⟩ := hex; exact ⟨_, c, hc, rfl⟩
  set k0 := Nat.find hk with hk0def
  obtain ⟨c1, hc1, hceil1⟩ := Nat.find_spec hk
  have hk8 : 8 ≤ k0 := by
    have := hc1.gt_seven
    have : 7 < ⌈c1⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast this)
    omega
  set N0 := k0 * (k0 - 1)
  let T := Σ m : Fin (N0 + 1), Finset (Fin m → Fin k0)
  let Good : T → Prop := fun t => ∃ s : Fin t.1 → ℝ, (∀ i, 1 / (k0 : ℝ) < s i) ∧
    (∀ i, s i ≤ 1) ∧ fam k0 s = t.2 ∧ ¬ Packs s (k0 + 1) ∧ ∃ c, ⌈c⌉₊ = k0 ∧ LPle s c
  let G : Finset T := univ.filter Good
  have hpos_of : ∀ {m : ℕ} {s : Fin m → ℝ}, (∀ i, 1 / (k0 : ℝ) < s i) → ∀ i, 0 < s i :=
    fun h i => lt_trans (by positivity) (h i)
  -- every certificate of ceiling `k0` lies in some class
  have hclass : ∀ c, CE c → ⌈c⌉₊ = k0 → ∃ t ∈ G, LPF t.2 c := by
    intro c hc hceil
    obtain ⟨n', s', hn', hlarge, hle', hlp', hf'⟩ := reduce_large (by omega) hceil hc
    refine ⟨⟨⟨n', by omega⟩, fam k0 s'⟩, ?_, lpf_of_lple (by omega) hlarge hlp'⟩
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s', hlarge, hle', rfl, hf', c, hceil, hlp'⟩
  -- the minimum of each class
  have hmin : ∀ t ∈ G, ∃ c0, LPF t.2 c0 ∧ ∀ c', LPF t.2 c' → c0 ≤ c' := by
    intro t ht
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨s, hlarge, -, hfam, -, c, -, hlp⟩ := ht
    have := lpf_of_lple (by omega) hlarge hlp
    rw [hfam] at this
    exact lpf_min _ this
  choose cm hcm using hmin
  obtain ⟨t1, ht1, hLP1⟩ := hclass c1 hc1 hceil1
  have hGne : G.attach.Nonempty := ⟨⟨t1, ht1⟩, mem_attach _ _⟩
  set c0 := G.attach.inf' hGne (fun t => cm t.1 t.2) with hc0
  have hc0le : ∀ t (ht : t ∈ G), c0 ≤ cm t ht := fun t ht =>
    Finset.inf'_le (f := fun t : G => cm t.1 t.2) (mem_attach _ ⟨t, ht⟩)
  have hc0k : c0 ≤ k0 := by
    calc c0 ≤ cm t1 ht1 := hc0le t1 ht1
      _ ≤ c1 := (hcm t1 ht1).2 c1 hLP1
      _ ≤ ⌈c1⌉₊ := Nat.le_ceil c1
      _ = k0 := by rw [hceil1]
  -- `c0` is a certificate
  have hCE0 : CE c0 := by
    obtain ⟨⟨t, ht⟩, -, heq⟩ := Finset.exists_mem_eq_inf' hGne (fun t : G => cm t.1 t.2)
    have hLP0 := (hcm t ht).1
    have hc0eq : c0 = cm t ht := heq
    have ht' := ht
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    obtain ⟨s, hlarge, hle, hfam, hf, c, hceil, hlp⟩ := ht'
    refine ⟨t.1, s, hpos_of hlarge, hle, ?_, fun hp => hf (hp.mono ?_)⟩
    · rw [hc0eq]; apply lple_of_lpf (K := k0); rw [hfam]; exact hLP0
    · have hLPc : LPF t.2 c := by
        have := lpf_of_lple (by omega) hlarge hlp
        rwa [hfam] at this
      have : c0 ≤ c := by
        rw [hc0eq]; exact (hcm t ht).2 c hLPc
      have : ⌈c0⌉₊ ≤ ⌈c⌉₊ := Nat.ceil_le_ceil this
      omega
  refine ⟨c0, hCE0, hCE0.gt_seven, fun c hc => ?_⟩
  have hkc : k0 ≤ ⌈c⌉₊ := Nat.find_min' hk ⟨c, hc, rfl⟩
  rcases hkc.lt_or_eq with hlt | heq
  · have : (k0 : ℝ) < c := Nat.lt_ceil.mp hlt
    linarith
  · obtain ⟨t, ht, hLP⟩ := hclass c hc heq.symm
    exact (hc0le t ht).trans ((hcm t ht).2 c hLP)

end Mirup
