import Mirup.Paper.Corollaries
import Mirup.Profile.One
import Mirup.Profile.Two
import Mirup.Slots
import Mirup.TypeLP
import Mirup.Support
import Mirup.Deficiency.Normal

/-!
# Every counterexample has at least twelve sizes
-/

open Finset

namespace Mirup

variable {n : ℕ}

/-! ## Packing glue -/

lemma packsOn_of_comp {n' H : ℕ} (hH : 0 < H) (s : Sizes n) (e : Fin n' ↪ Fin n)
    (h : Packs (s ∘ e) H) :
    PacksOn s H (univ.map e) := by
  classical
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i => if hi : ∃ j, e j = i then g hi.choose else ⟨0, hH⟩, fun b => ?_⟩
  calc ∑ i ∈ (univ.map e).filter (fun i => (if hi : ∃ j, e j = i then g hi.choose else ⟨0, hH⟩) = b), s i
      = ∑ j ∈ univ.filter (fun j => g j = b), (s ∘ e) j := by
        rw [Finset.filter_map, Finset.sum_map]
        apply Finset.sum_congr
        · ext j
          simp only [mem_filter, mem_univ, true_and, Function.comp]
          have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
          rw [dif_pos hex]
          have : hex.choose = j := e.injective hex.choose_spec
          rw [this]
        · intro j _; rfl
    _ ≤ 1 := hg b

/-- Add one bin holding everything outside `T`. -/
lemma packs_add_bin {H : ℕ} (s : Sizes n) {T : Finset (Fin n)} (h : PacksOn s H T)
    (hR : ∑ i ∈ univ \ T, s i ≤ 1) : Packs s (H + 1) := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => if i ∈ T then (f i).castSucc else Fin.last H, fun b => ?_⟩
  by_cases hb : b = Fin.last H
  · subst hb
    convert hR using 2
    ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    split_ifs with hi
    · simp [hi, Fin.castSucc_ne_last]
    · simp [hi]
  · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
    convert hf b' using 2
    ext i; simp only [mem_filter, mem_univ, true_and]
    split_ifs with hi
    · simp [hi, Fin.castSucc_inj]
    · simp [hi, (Fin.castSucc_ne_last b').symm]

/-- The distinct sizes, in decreasing order, as types. -/
lemma exists_types (s : Sizes n) :
    ∃ (σ : Fin #(univ.image s) → ℝ) (τ : Fin n → Fin #(univ.image s)),
      StrictAnti σ ∧ s = σ ∘ τ ∧ ∀ t, ∃ i, τ i = t := by
  classical
  set S := univ.image s
  let e := S.orderIsoOfFin rfl
  have hmem : ∀ i, s i ∈ S := fun i => mem_image_of_mem s (mem_univ i)
  refine ⟨fun t => (e t.rev).1, fun i => (e.symm ⟨s i, hmem i⟩).rev, ?_, ?_, ?_⟩
  · intro a b hab
    exact e.strictMono (Fin.rev_lt_rev.mpr hab)
  · funext i; simp
  · intro t
    obtain ⟨i, -, hi⟩ := mem_image.mp (e t.rev).2
    refine ⟨i, ?_⟩
    show (e.symm ⟨s i, hmem i⟩).rev = t
    have : e.symm ⟨s i, hmem i⟩ = t.rev := by
      rw [OrderIso.symm_apply_eq]; ext; exact hi
    rw [this, Fin.rev_rev]

/-- A label solution gives a type solution of no larger cost that meets every demand exactly: make
the label cover exact, then project to types. -/
lemma exact_type_cover {d : ℕ} {σ : Fin d → ℝ} {τ : Fin n → Fin d} {c : ℝ}
    (h0 : ∀ i, 0 ≤ (σ ∘ τ) i) (h : LPle (σ ∘ τ) c) :
    ∃ (m : ℕ) (Q : Fin m → Fin d → ℕ) (x : Fin m → ℝ), (∀ j, 0 ≤ x j) ∧
      (∀ j, ∑ t, (Q j t : ℝ) * σ t ≤ 1) ∧ ∑ j, x j ≤ c ∧
      ∀ t, (#(univ.filter fun i => τ i = t) : ℝ) = ∑ j, x j * Q j t := by
  classical
  obtain ⟨m, P, x, hx, hP, hc, hcov⟩ := h
  obtain ⟨L, hL0, hLfit, hLcost, hLcov, -⟩ := Deficiency.exact_cover h0
    (List.ofFn fun j => (P j, x j))
    (fun p hp => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hx j)
    (fun p hp => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hP j)
    (fun i => by unfold cov; rw [List.map_ofFn, List.sum_ofFn]; exact hcov i)
  have hcost : cost L ≤ c := by
    rw [hLcost]; unfold cost; rw [List.map_ofFn, List.sum_ofFn]; exact hc
  refine ⟨L.length, fun j t => occ τ t L[(j : ℕ)].1, fun j => L[(j : ℕ)].2,
    fun j => hL0 _ (List.getElem_mem _), fun j => ?_, ?_, fun t => ?_⟩
  · have := hLfit _ (List.getElem_mem j.2)
    unfold Fits at this
    rw [load_eq_sum_count] at this
    calc ∑ t, ((occ τ t L[(j : ℕ)].1 : ℕ) : ℝ) * σ t
        = ∑ t, ∑ i ∈ univ.filter (fun i => τ i = t),
            (L[(j : ℕ)].1.count i : ℝ) * (σ ∘ τ) i := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [occ_eq_nat]; push_cast; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      _ = ∑ i, (L[(j : ℕ)].1.count i : ℝ) * (σ ∘ τ) i := by rw [← Finset.sum_fiberwise univ τ]
      _ ≤ 1 := this
  · rw [Fin.sum_univ_fun_getElem L (fun p => p.2)]; exact hcost
  · calc (#(univ.filter fun i => τ i = t) : ℝ)
        = ∑ i ∈ univ.filter (fun i => τ i = t), (1 : ℝ) := by simp
      _ = ∑ i ∈ univ.filter (fun i => τ i = t),
            ∑ j : Fin L.length, L[(j : ℕ)].2 * (L[(j : ℕ)].1.count i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_fun_getElem L (fun p => p.2 * ((p.1.count i : ℕ) : ℝ))]
          exact (hLcov i).symm
      _ = ∑ j : Fin L.length, L[(j : ℕ)].2 * ((occ τ t L[(j : ℕ)].1 : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [occ_eq_nat]; push_cast; rw [Finset.mul_sum]

/-- Induction hypothesis: MIRUP for instances with fewer items and at most `D` sizes. -/
def IHD (D n : ℕ) : Prop :=
  ∀ n' < n, ∀ s' : Sizes n', (∀ i, 0 < s' i) → (∀ i, s' i ≤ 1) → #(univ.image s') ≤ D →
    MIRUP s'

/-- A basic solution certifying failure of the rounding: `m'` linearly independent columns with
coefficients in `(0,1)` that meet every demand exactly, at least `k + 2` of them, whose profiles may violate `Π(k - 1, m' - k)`. -/
def Support (s : Sizes n) (c : ℝ) (D : ℕ) : Prop :=
  ∃ (d m' : ℕ) (σ : Fin d → ℝ) (τ : Fin n → Fin d) (Q : Fin m' → Fin d → ℕ) (x : Fin m' → ℝ),
    s = σ ∘ τ ∧ StrictAnti σ ∧ (∀ t, ∃ i, τ i = t) ∧
    LinearIndependent ℝ (fun i t => (Q i t : ℝ)) ∧
    (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ i, ∑ t, (Q i t : ℝ) * σ t ≤ 1) ∧
    ∑ i, x i ≤ c ∧ (∀ t, ∑ i, x i * Q i t = #(univ.filter fun j => τ j = t)) ∧
    m' ≤ D ∧ ⌈c⌉₊ + 2 ≤ m' ∧ ¬ Profile.PiN (⌈c⌉₊ - 1) (m' - ⌈c⌉₊) m'

/-- **Main case** of the size bounds: all items exceed `1 / ⌈c⌉`. Either the
instance packs into `⌈c⌉ + 1` bins, or a basic support of at most `D` columns, all
coefficients in `(0,1)`, violates the profile implication. -/
theorem main_large_gen (D : ℕ) (s : Sizes n) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hd : #(univ.image s) ≤ D) (ih : IHD D n) {c : ℝ} (hc : LPle s c) (hc7 : 7 < c)
    (hlarge : ∀ i, 1 / (⌈c⌉₊ : ℝ) < s i) : Packs s (⌈c⌉₊ + 1) ∨ Support s c D := by
  classical
  set k := ⌈c⌉₊ with hkdef
  have hk8 : 8 ≤ k := by have : 7 < k := Nat.lt_ceil.mpr (by exact_mod_cast hc7); omega
  have hck : c ≤ k := Nat.le_ceil c
  set d := #(univ.image s)
  obtain ⟨σ, τ, hσs, hsστ, hsurj⟩ := exists_types s
  have hσ : Antitone σ := hσs.antitone
  have hσpos : ∀ t, 0 < σ t := fun t => by
    obtain ⟨i, rfl⟩ := hsurj t; have := hpos i; rwa [hsστ] at this
  have hσlarge : ∀ t, 1 / (k : ℝ) < σ t := fun t => by
    obtain ⟨i, rfl⟩ := hsurj t; have := hlarge i; rwa [hsστ] at this
  have hbpos : ∀ t, 0 < #(univ.filter fun i => τ i = t) := fun t => by
    obtain ⟨i, hi⟩ := hsurj t; exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  -- the type LP, with empty patterns removed
  obtain ⟨m, Q, x, hx, hfit, hcost, hcov⟩ := exact_type_cover (σ := σ) (τ := τ)
    (fun i => (hσpos _).le) (hsστ ▸ hc)
  let x0 : Fin m → ℝ := fun j => if ∀ t, Q j t = 0 then 0 else x j
  have hx0 : ∀ j, 0 ≤ x0 j := fun j => by simp only [x0]; split_ifs <;> simp [hx j]
  let A : Fin m → Fin d → ℝ := fun j t => (Q j t : ℝ)
  obtain ⟨x', hx', hsum', hcost', hsupp', hli⟩ := reduce_support A _ x0 rfl hx0
  have hcov' : ∀ t, (#(univ.filter fun i => τ i = t) : ℝ) = ∑ j, x' j * Q j t := by
    intro t
    have h1 := congrFun hsum' t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A] at h1
    rw [h1]
    refine (hcov t).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x0]; split_ifs with h
    · simp [h t]
    · rfl
  have hcost'' : ∑ j, x' j ≤ c := by
    refine hcost'.trans (le_trans ?_ hcost)
    exact Finset.sum_le_sum fun j _ => by simp only [x0]; split_ifs <;> simp [hx j]
  have hnz : ∀ j ∈ supp x', ¬ ∀ t, Q j t = 0 := by
    intro j hj h0
    have := hsupp' hj
    simp [supp, x0, h0] at this
  have hm' : #(supp x') ≤ d := card_supp_le hli
  -- reindex the support
  set P := supp x'
  set m' := #P
  let ej : Fin m' → Fin m := fun i => (P.equivFin.symm i).1
  have hej : ∀ i, ej i ∈ P := fun i => (P.equivFin.symm i).2
  have hsumej : ∀ g : Fin m → ℝ, ∑ i, g (ej i) = ∑ j ∈ P, g j := by
    intro g
    rw [← Finset.sum_coe_sort P]
    exact Fintype.sum_equiv P.equivFin.symm _ _ (fun _ => rfl)
  let Qs : Fin m' → Fin d → ℕ := fun i => Q (ej i)
  let xs : Fin m' → ℝ := fun i => x' (ej i)
  have hxs0 : ∀ i, 0 < xs i := fun i => by
    have h1 := hx' (ej i)
    have h2 : x' (ej i) ≠ 0 := by have := hej i; simpa [P, supp] using this
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hsumP : ∀ g : Fin m → ℝ, (∀ j, j ∉ P → x' j * g j = 0) →
      ∑ i, xs i * g (ej i) = ∑ j, x' j * g j := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun j _ hj => hg j hj)]
    exact hsumej (fun j => x' j * g j)
  have hoff : ∀ j, j ∉ P → x' j = 0 := fun j hj => by simpa [P, supp] using hj
  have hlis : LinearIndependent ℝ (fun i t => (Qs i t : ℝ)) :=
    hli.comp (fun i => P.equivFin.symm i) P.equivFin.symm.injective
  have hcovsE : ∀ t, (#(univ.filter fun i => τ i = t) : ℝ) = ∑ i, xs i * Qs i t := by
    intro t
    rw [hsumP (fun j => (Q j t : ℝ)) (fun j hj => by simp [hoff j hj])]
    exact hcov' t
  have hcovs : ∀ t, (#(univ.filter fun i => τ i = t) : ℝ) ≤ ∑ i, xs i * Qs i t :=
    fun t => (hcovsE t).le
  have hcosts : ∑ i, xs i ≤ c := by
    have := hsumP (fun _ => (1 : ℝ)) (fun j hj => by simp [hoff j hj])
    simp only [mul_one] at this; rw [this]; exact hcost''
  have hfits : ∀ i, ∑ t, (Qs i t : ℝ) * σ t ≤ 1 := fun i => hfit (ej i)
  have hnzs : ∀ i, ¬ ∀ t, Qs i t = 0 := fun i => hnz (ej i) (hej i)
  have hsσ : σ ∘ τ = s := hsστ.symm
  -- column lengths are below `k`
  have hlen : ∀ i, ∑ t, Qs i t ≤ k - 1 := by
    intro i
    have h1 : (∑ t, (Qs i t : ℝ)) * (1 / k) ≤ ∑ t, (Qs i t : ℝ) * σ t := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hσlarge t).le (Nat.cast_nonneg _)
    have h2 : (∑ t, (Qs i t : ℝ)) * (1 / k) < 1 ∨ ∑ t, Qs i t = 0 := by
      by_cases h0 : ∑ t, Qs i t = 0
      · exact Or.inr h0
      · left
        obtain ⟨t0, -, ht0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        have : (∑ t, (Qs i t : ℝ)) * (1 / k) < ∑ t, (Qs i t : ℝ) * σ t := by
          rw [Finset.sum_mul]
          apply Finset.sum_lt_sum
          · intro t _; exact mul_le_mul_of_nonneg_left (hσlarge t).le (Nat.cast_nonneg _)
          · exact ⟨t0, mem_univ _, mul_lt_mul_of_pos_left (hσlarge t0)
              (by exact_mod_cast Nat.pos_of_ne_zero ht0)⟩
        linarith [hfits i]
    rcases h2 with h2 | h2
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [mul_one_div, div_lt_one hk0] at h2
      have : ∑ t, Qs i t < k := by
        have h3 : ((∑ t, Qs i t : ℕ) : ℝ) < k := by push_cast; exact h2
        exact_mod_cast h3
      omega
    · omega
  by_cases hbig : ∃ i0, 1 ≤ xs i0
  · -- remove one copy of a pattern of weight at least one
    obtain ⟨i0, hi0⟩ := hbig
    let b : Fin d → ℕ := fun t => #(univ.filter fun i => τ i = t)
    have hex : ∀ t, ∃ R ⊆ univ.filter (fun i => τ i = t), #R = min (Qs i0 t) (b t) :=
      fun t => Finset.exists_subset_card_eq (min_le_right _ _)
    choose Rf hRf hRfc using hex
    let R := univ.biUnion Rf
    let T := univ \ R
    have hRtype : ∀ t, ∀ i ∈ Rf t, τ i = t := fun t i hi => by
      have := hRf t hi; simpa using this
    have hdisj : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint Rf := by
      intro t _ t' _ htt
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      exact htt ((hRtype t i hi).symm.trans (hRtype t' i hi'))
    have hRne : R.Nonempty := by
      obtain ⟨t0, ht0⟩ : ∃ t, Qs i0 t ≠ 0 := by
        by_contra h; push Not at h; exact hnzs i0 h
      have : 0 < #(Rf t0) := by
        rw [hRfc]; exact lt_min (Nat.pos_of_ne_zero ht0) (hbpos t0)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp this
      exact ⟨i, Finset.mem_biUnion.mpr ⟨t0, mem_univ _, hi⟩⟩
    have hTlt : #T < n := by
      have : #T = n - #R := by simp [T, Finset.card_univ_diff]
      have : 0 < #R := Finset.card_pos.mpr hRne
      have : #R ≤ n := by simpa using Finset.card_le_univ R
      omega
    let ef : Fin #T → Fin n := fun i => (T.equivFin.symm i).1
    have hef : Function.Injective ef := fun a b h =>
      T.equivFin.symm.injective (Subtype.ext h)
    let e : Fin #T ↪ Fin n := ⟨ef, hef⟩
    have heT : ∀ i', e i' ∈ T := fun i' => (T.equivFin.symm i').2
    have hTe : ∀ i ∈ T, ∃ i', e i' = i := fun i hi => ⟨T.equivFin ⟨i, hi⟩, by simp [e, ef]⟩
    have hmapT : univ.map e = T := by
      ext i; simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i', rfl⟩; exact heT i'
      · intro hi; exact hTe i hi
    -- the remaining instance has LP at most `c - 1`
    have hsub : LPle (s ∘ e) (c - 1) := by
      have hτe : s ∘ e = σ ∘ (τ ∘ e) := by
        funext i; exact congrFun hsστ (e i)
      rw [hτe]
      apply lple_of_typeLPle (fun t => (hσpos t).le)
      refine ⟨m', Qs, fun i => xs i - if i = i0 then 1 else 0, fun i => ?_, hfits, ?_,
        fun t => ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; linarith
        · simp [(hxs0 i).le]
      · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp only [mem_univ, if_true]
        linarith
      · -- demand of the remaining instance
        have hcard : #(univ.filter fun i' => (τ ∘ e) i' = t) =
            b t - min (Qs i0 t) (b t) := by
          have h1 : (univ.filter fun i' => (τ ∘ e) i' = t).map e =
              (univ.filter fun i => τ i = t) \ Rf t := by
            ext i
            simp only [mem_map, mem_filter, mem_univ, true_and, Function.comp, mem_sdiff]
            constructor
            · rintro ⟨i', hi', rfl⟩
              refine ⟨hi', fun hR => ?_⟩
              have := heT i'
              simp only [T, mem_sdiff, mem_univ, true_and] at this
              exact this (Finset.mem_biUnion.mpr ⟨t, mem_univ _, hR⟩)
            · rintro ⟨hi, hR⟩
              have hiT : i ∈ T := by
                simp only [T, R, mem_sdiff, mem_univ, true_and, Finset.mem_biUnion, not_exists,
                  not_and]
                intro t' hi'
                have htt : t' = t := (hRtype t' i hi').symm.trans hi
                exact hR (htt ▸ hi')
              obtain ⟨i', rfl⟩ := hTe i hiT
              exact ⟨i', hi, rfl⟩
          rw [← Finset.card_map e, h1, Finset.card_sdiff_of_subset (hRf t), hRfc]
        rw [hcard]
        have hnn : 0 ≤ ∑ i, (xs i - if i = i0 then 1 else 0) * (Qs i t : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (by
            split_ifs with h
            · subst h; linarith
            · simp [(hxs0 i).le]) (Nat.cast_nonneg _)
        have hge : (b t : ℝ) - Qs i0 t ≤ ∑ i, (xs i - if i = i0 then 1 else 0) * (Qs i t : ℝ) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', mem_univ, if_true]
          linarith [hcovs t]
        rcases le_total (Qs i0 t) (b t) with h | h
        · rw [min_eq_left h, Nat.cast_sub (by omega)]; linarith
        · rw [min_eq_right h, Nat.sub_self]; simpa using hnn
    have hcard' : #(univ.image (s ∘ e)) ≤ D := by
      refine (Finset.card_le_card fun v hv => ?_).trans hd
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem s (mem_univ _)
    have hpack := ih #T hTlt (s ∘ e) (fun i => hpos _) (fun i => hle _) hcard' (c - 1) hsub
    rw [Nat.ceil_sub_one, ← hkdef, Nat.sub_add_cancel (by omega)] at hpack
    have hT := packsOn_of_comp (by omega) s e hpack
    rw [hmapT] at hT
    refine Or.inl (packs_add_bin s hT ?_)
    have hUT : univ \ T = R := by simp [T]
    rw [hUT, Finset.sum_biUnion hdisj]
    calc ∑ t, ∑ i ∈ Rf t, s i = ∑ t, (#(Rf t) : ℝ) * σ t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_congr rfl (fun i hi => show s i = σ t by
            rw [congrFun hsστ i]; simp [hRtype t i hi])]
          simp
      _ ≤ ∑ t, (Qs i0 t : ℝ) * σ t := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (by rw [hRfc]; exact_mod_cast min_le_left _ _)
            (hσpos t).le
      _ ≤ 1 := hfits i0
  push Not at hbig
  -- prefix counts and demands
  let Bm : Fin d → Fin m' → ℕ := fun r i => ∑ t ∈ univ.filter (· ≤ r), Qs i t
  let Dm : Fin d → ℕ := fun r => #(univ.filter fun x => τ x ≤ r)
  have hDcov : ∀ r, (Dm r : ℝ) ≤ ∑ i, xs i * Bm r i := by
    intro r
    have hD : Dm r = ∑ t ∈ univ.filter (· ≤ r), #(univ.filter fun x => τ x = t) := by
      simp only [Dm]
      rw [Finset.card_eq_sum_card_fiberwise (f := τ) (t := univ.filter (· ≤ r))
        (fun x hx => by simpa using hx)]
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h ▸ (mem_filter.mp ht).2, h⟩
    rw [hD]; push_cast
    calc ∑ t ∈ univ.filter (· ≤ r), (#(univ.filter fun x => τ x = t) : ℝ)
        ≤ ∑ t ∈ univ.filter (· ≤ r), ∑ i, xs i * Qs i t :=
          Finset.sum_le_sum fun t _ => hcovs t
      _ = ∑ i, xs i * Bm r i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Bm]; push_cast; rw [Finset.mul_sum]
  have hBD : ∀ r, Dm r ≤ ∑ i, Bm r i := by
    intro r
    have : (Dm r : ℝ) ≤ ∑ i, (Bm r i : ℝ) :=
      (hDcov r).trans (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (Nat.cast_nonneg _) (hbig i).le)
    exact_mod_cast this
  have hpref : ∀ {m'' : ℕ} (C : Fin m'' → Fin m'), (∀ r, Dm r ≤ ∑ j, Bm r (C j)) →
      Packs s m'' := by
    intro m'' C hC
    have := Slots.packs_of_accom σ (fun t => (hσpos t).le) hσ τ (fun j => Qs (C j))
      (fun j => hfits (C j)) ((Slots.accom_iff _ _).2 fun r => hC r)
    rwa [hsσ] at this
  by_cases hmk : m' ≤ k + 1
  · exact Or.inl ((hpref id hBD).mono hmk)
  push Not at hmk
  set r := m' - k with hr
  have hmD : m' ≤ D := hm'.trans hd
  by_cases hPiN : Profile.PiN (k - 1) r m'
  swap
  · exact Or.inr ⟨d, m', σ, τ, Qs, xs, hsστ, hσs, hsurj, hlis, fun i => ⟨hxs0 i, hbig i⟩, hfits,
      hcosts, fun t => (hcovsE t).symm, hmD, by omega, hPiN⟩
  let y : Fin m' → ℝ := fun i => 1 - xs i
  let E : Fin d → ℕ := fun r' => ∑ i, Bm r' i - Dm r'
  obtain ⟨D', hD'card, hD'⟩ := Profile.compressN hPiN Bm
    (fun i a b hab => Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.trans hab)
      (fun _ _ _ => Nat.zero_le _))
    (fun r' i => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)).trans (hlen i))
    y (fun i => by simp only [y]; linarith [hbig i]) (fun i => by simp only [y]; linarith [hxs0 i])
    (by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have : (r : ℝ) = m' - k := by rw [hr]; push_cast [show k ≤ m' by omega]; ring
      rw [this]; linarith)
    E (fun r' => by
      simp only [y, E]
      rw [Nat.cast_sub (hBD r')]; push_cast
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      linarith [hDcov r'])
  set Rm := univ \ D'
  have hRm : #Rm = k + 1 := by
    simp only [Rm]
    rw [Finset.card_univ_diff, Fintype.card_fin, hD'card]
    omega
  let e2 : Fin (k + 1) ≃ Rm := ((Rm.equivFin).trans (finCongr hRm)).symm
  refine Or.inl (hpref (fun j => (e2 j).1) fun r' => ?_)
  have hsplit : ∑ j, Bm r' (e2 j).1 = ∑ i ∈ Rm, Bm r' i := by
    rw [← Finset.sum_coe_sort Rm]
    exact Fintype.sum_equiv e2 _ _ (fun _ => rfl)
  rw [hsplit]
  have h1 : ∑ i ∈ Rm, Bm r' i + ∑ i ∈ D', Bm r' i = ∑ i, Bm r' i :=
    Finset.sum_sdiff (Finset.subset_univ D')
  have h2 : ∑ i ∈ D', Bm r' i ≤ ∑ i, Bm r' i - Dm r' := hD' r'
  have h3 := hBD r'
  omega

/-- If the profile implication holds wherever a basic support of at most `D` columns could
force it, every instance with at most `D` distinct sizes satisfies MIRUP. -/
theorem mirup_of_sizes_le (D : ℕ)
    (hPi : ∀ k m, 8 ≤ k → k + 2 ≤ m → m ≤ D → Profile.PiN (k - 1) (m - k) m) :
    ∀ (n : ℕ) (s : Sizes n), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) → #(univ.image s) ≤ D →
      MIRUP s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hpos hle hd c hc
  classical
  by_cases hc7 : c ≤ 7
  · exact mirup_of_le_seven s hpos hle hc7 hc
  push Not at hc7
  set k := ⌈c⌉₊ with hkdef
  have hk8 : 8 ≤ k := by have : 7 < k := Nat.lt_ceil.mpr (by exact_mod_cast hc7); omega
  have hk0 : 0 < k := by omega
  have hlpk : LPle s k := hc.mono (Nat.le_ceil c)
  -- the large items
  let S := univ.filter fun i => 1 / (k : ℝ) < s i
  refine packs_of_large hpos hk0 hlpk S (fun i => by simp [S]) ?_
  let ef : Fin #S → Fin n := fun i => (S.equivFin.symm i).1
  have hef : Function.Injective ef := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
  let e : Fin #S ↪ Fin n := ⟨ef, hef⟩
  have heS : ∀ i', e i' ∈ S := fun i' => (S.equivFin.symm i').2
  have hmapS : univ.map e = S := by
    ext i; simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i', rfl⟩; exact heS i'
    · intro hi; exact ⟨S.equivFin ⟨i, hi⟩, by simp [e, ef]⟩
  have hSn : #S ≤ n := by simpa using Finset.card_le_univ S
  have ihS : IHD D #S := fun n' hn' => ih n' (by omega)
  have hpack : Packs (s ∘ e) (⌈c⌉₊ + 1) := by
    rcases main_large_gen D (s ∘ e) (fun i => hpos _) (fun i => hle _)
      ((Finset.card_le_card fun v hv => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact mem_image_of_mem s (mem_univ _)).trans hd)
      ihS (hc.comap (fun i => (hpos i).le) e) hc7
      (fun i => by have := heS i; simp only [S, mem_filter, mem_univ, true_and] at this; exact this)
      with h | ⟨-, m', -, -, -, -, -, -, -, -, -, -, -, -, hmD, hkm, hnot⟩
    · exact h
    · exact absurd (hPi k m' hk8 hkm hmD) hnot
  have := packsOn_of_comp (by omega) s e hpack
  rwa [hmapS] at this

/-- **Twelve sizes.** Every instance with at most eleven distinct sizes satisfies MIRUP.
Equivalently, every counterexample has at least twelve distinct sizes. -/
theorem mirup_of_card_sizes_le_eleven :
    ∀ (n : ℕ) (s : Sizes n), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) → #(univ.image s) ≤ 11 →
      MIRUP s := by
  refine mirup_of_sizes_le 11 fun k m hk hkm hm => ?_
  rcases (by omega : m - k = 2 ∨ m - k = 3) with h | h
  · rw [h]; exact (Profile.pi_two_of_le (by omega)).toN m
  · rw [h]; exact (Profile.pi_three_of_le (by omega)).toN m

end Mirup
