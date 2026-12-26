import Mirup.Upper.Forest

/-!
# The number of distinct sizes
-/

open Finset

namespace Mirup.Upper

section Tree

variable {L : ℕ → ℕ} {β : ℕ} (hL : Grow L β)
include hL

/-- A coordinate `f` of the slots (start or end) that avoids all child windows takes distinct
values on the slots of a subtree. -/
lemma nodup_map (f : ℕ × ℕ → ℕ)
    (hf : ∀ (h z C base a m : ℕ), m < 6 * C → 0 < C →
      f (st L h z C base a m, len L (h + 1) z C base) = st L h z C base a m ∨
      f (st L h z C base a m, len L (h + 1) z C base)
        = st L h z C base a m + len L (h + 1) z C base)
    (hin : ∀ q, q.1 ≤ f q ∧ f q ≤ q.1 + q.2) (hinj : ∀ a b c, f (a, c) = f (b, c) → a = b)
    (h : ℕ) : ∀ {z C base a : ℕ}, Bd β h C → ∀ x, ((sl L h z C base a).map f).count x ≤ 1 := by
  classical
  induction h with
  | zero => intro z C base a _ x; simp [sl]
  | succ h ih =>
    intro z C base a hb x
    have hC := hb.1
    have hsum : (∑ i ∈ range (6 * C), sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map f
        = ∑ i ∈ range (6 * C), (sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map f :=
      map_sum (Multiset.mapAddMonoidHom f) _ _
    rw [sl, Multiset.map_add, hsum, Multiset.count_add, Multiset.count_sum', Multiset.map_map]
    -- a child contributes only inside its window
    have hch : ∀ i < 6 * C, ((sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)
        (ca L h z C base a i)).map f).count x ≠ 0 →
        ca L h z C base a i ≤ x ∧ x ≤ ca L h z C base a i + cw L h z C base i := by
      intro i hi hne
      have hx := Multiset.count_ne_zero.1 hne
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      have h1 := mem_sl hL (hb.child hi) hq
      have h2 := hin q
      unfold cw; omega
    have hown : ∀ m < 6 * C, ∀ i < 6 * C, ca L h z C base a i ≤ x →
        x ≤ ca L h z C base a i + cw L h z C base i →
        f (st L h z C base a m, len L (h + 1) z C base) ≠ x := by
      intro m hm i hi h1 h2 h3
      have c1 := st_lt_ca (L := L) h z C base a i
      have c2 := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
      have c3 := hf h z C base a m hm hC
      rcases lt_trichotomy m i with h4 | h4 | h4
      · have := st_lt (L := L) h z C base a h4; omega
      · subst h4; omega
      · have := st_lt (L := L) h z C base a h4; omega
    by_cases hex : ∃ i < 6 * C, ca L h z C base a i ≤ x ∧
        x ≤ ca L h z C base a i + cw L h z C base i
    · obtain ⟨i, hi, h1, h2⟩ := hex
      rw [Multiset.count_eq_zero_of_notMem, zero_add, Finset.sum_eq_single i]
      · exact ih (hb.child hi) x
      · intro m hm hmi
        by_contra hne
        have h3 := hch m (mem_range.1 hm) hne
        rcases lt_or_gt_of_ne hmi with h4 | h4
        · have := child_before hL (z := z) (base := base) (a := a) hb (mem_range.1 hm) h4
          have := st_lt_ca (L := L) h z C base a i
          omega
        · have := child_before hL (z := z) (base := base) (a := a) hb hi h4
          have := st_lt_ca (L := L) h z C base a m
          omega
      · intro hn; exact absurd (mem_range.2 hi) hn
      · intro hx
        obtain ⟨m, hm, h3⟩ := Multiset.mem_map.1 hx
        exact hown m (Multiset.mem_range.1 hm) i hi h1 h2 h3
    · rw [Finset.sum_eq_zero, add_zero]
      · refine Multiset.nodup_iff_count_le_one.1 ?_ x
        refine Multiset.Nodup.map_on ?_ (Multiset.nodup_range _)
        intro m _ n _ hmn
        have h3 := hinj _ _ _ hmn
        rcases lt_trichotomy m n with h4 | h4 | h4
        · have := st_lt (L := L) h z C base a h4; omega
        · exact h4
        · have := st_lt (L := L) h z C base a h4; omega
      · intro i hi
        by_contra hne
        exact hex ⟨i, mem_range.1 hi, hch i (mem_range.1 hi) hne⟩

omit hL in
lemma exists_child (h z C base r n : ℕ) (h0 : base ≤ r) (h1 : r < cbase h z C base n) :
    ∃ i < n, cbase h z C base i ≤ r ∧ r < cbase h z C base (i + 1) := by
  induction n with
  | zero => simp [cbase] at h1; omega
  | succ n ih =>
    by_cases h2 : r < cbase h z C base n
    · obtain ⟨i, hi, h3⟩ := ih h2; exact ⟨i, by omega, h3⟩
    · exact ⟨n, by omega, by omega, h1⟩

omit hL in
/-- The duration values of a subtree are `L r` for its postorder ranks `r`. -/
lemma mem_du_iff (h : ℕ) : ∀ {z C base : ℕ}, Bd β h C → ∀ x, (x ∈ du L h z C base ↔
    ∃ r, base ≤ r ∧ r < base + nn h z C ∧ L r = x) := by
  induction h with
  | zero => intro z C base _ x; simp [du, nn]; omega
  | succ h ih =>
    intro z C base hb x
    have hlast := cbase_last h z C base
    rw [du, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨i, hi, hx⟩)
      · have := nn_pos h z C
        exact ⟨_, by omega, by omega, rfl⟩
      · rw [mem_range] at hi
        obtain ⟨r, h1, h2, h3⟩ := (ih (hb.child hi) x).1 hx
        have h4 := cbase_mono h z C base (show i + 1 ≤ 6 * C by omega)
        rw [cbase_succ] at h4
        have h5 : base ≤ cbase h z C base i := by unfold cbase; omega
        exact ⟨r, by omega, by omega, h3⟩
    · rintro ⟨r, h1, h2, rfl⟩
      by_cases h3 : r < cbase h z C base (6 * C)
      · obtain ⟨i, hi, h4, h5⟩ := exists_child h z C base r _ h1 h3
        rw [cbase_succ] at h5
        exact Or.inr ⟨i, mem_range.2 hi, (ih (hb.child hi) _).2 ⟨r, h4, h5, rfl⟩⟩
      · have := hb.1
        refine Or.inl ⟨by omega, ?_⟩
        unfold len; congr 1; omega

end Tree

attribute [local irreducible] kk nn sl du wd len AS ES DS

lemma Enum.inj {T : Multiset ℕ} {n : ℕ} {g : ℕ → ℕ} (H : Enum T n g) (hT : ∀ x, T.count x ≤ 1)
    {i j : ℕ} (hi : i < n) (hj : j < n) (h : g i = g j) : i = j := by
  have h1 : T.Nodup := Multiset.nodup_iff_count_le_one.2 hT
  rw [← H.map] at h1
  exact Multiset.inj_on_of_nodup_map h1 i (Multiset.mem_range.2 hi) j (Multiset.mem_range.2 hj) h

lemma SM_count_le (j : Fin 3) (x : ℕ) : (SM j).count x ≤ 1 := by
  unfold SM SL
  exact nodup_map grow Prod.fst (fun _ _ _ _ _ _ _ _ => Or.inl rfl)
    (fun q => ⟨le_rfl, Nat.le_add_right _ _⟩) (fun _ _ _ h => h) 7 (bd j) x

lemma EM_count_le (j : Fin 3) (x : ℕ) : (EM j).count x ≤ 1 := by
  unfold EM SL
  exact nodup_map grow (fun q => q.1 + q.2) (fun _ _ _ _ _ _ _ _ => Or.inr rfl)
    (fun q => ⟨Nat.le_add_right _ _, le_rfl⟩) (fun _ _ _ h => Nat.add_right_cancel h) 7 (bd j) x

lemma sv_inj {l m : Lab kj} (hj : l.1 = m.1) (h : sv l = sv m) : l = m := by
  obtain ⟨j, g⟩ := l; obtain ⟨j', g'⟩ := m
  dsimp only at hj; subst hj
  refine lab_ext rfl ?_
  have := (enS j).inj (SM_count_le j) (i := 6 * g) (j := 6 * g') (by omega) (by omega) h
  dsimp only; omega

lemma ev_inj {l m : Lab kj} (hj : l.1 = m.1) (h : ev l = ev m) : l = m := by
  obtain ⟨j, g⟩ := l; obtain ⟨j', g'⟩ := m
  dsimp only at hj; subst hj
  refine lab_ext rfl ?_
  have := (enE j).inj (EM_count_le j) (i := 6 * g + 5) (j := 6 * g' + 5) (by omega) (by omega) h
  dsimp only; omega

lemma psum_cover (n : Fin 3 → ℕ) (r : ℕ) (h : r < ∑ j, n j) :
    ∃ j, psum n j ≤ r ∧ r < psum n j + n j := by
  rw [Fin.sum_univ_three] at h
  by_cases h0 : r < n 0
  · exact ⟨0, by simp [psum], by simpa [psum] using h0⟩
  by_cases h1 : r < n 0 + n 1
  · exact ⟨1, by simp [psum]; omega, by simpa [psum] using h1⟩
  · exact ⟨2, by simp [psum]; omega, by simp [psum]; omega⟩

lemma psum_le_sum (n : Fin 3 → ℕ) (j : Fin 3) : psum n j + n j ≤ ∑ j, n j := by
  refine (psum_top n j).trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]; simp [psum]

lemma bs_eq (j : Fin 3) : bs j = psum nj j := by unfold bs; rfl

/-- The duration values are the first `N` slot lengths. -/
lemma image_dv : (univ : Finset (Lab kj)).image dv = (range (∑ j, nj j)).image Lf := by
  ext x
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨l, _, rfl⟩
    have h1 : dv l ∈ DU l.1 := (enD l.1).mem l.2.2
    unfold DU at h1
    obtain ⟨r, h2, h3, h4⟩ := (mem_du_iff 7 (bd l.1) _).1 h1
    have h5 := psum_le_sum nj l.1
    rw [← bs_eq] at h5
    unfold nj at h5 ⊢
    exact ⟨r, mem_range.2 (by omega), h4⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨j, h1, h2⟩ := psum_cover nj r (mem_range.1 hr)
    rw [← bs_eq] at h1 h2
    have h3 : Lf r ∈ DU j := by
      unfold DU
      exact (mem_du_iff 7 (bd j) _).2 ⟨r, h1, by unfold nj at h2; exact h2, rfl⟩
    rw [← (enD j).map, Multiset.mem_map] at h3
    obtain ⟨g, hg, h4⟩ := h3
    exact ⟨⟨j, ⟨g, Multiset.mem_range.1 hg⟩⟩, mem_univ _, h4⟩

/-- Equal sizes have equal weights, and coordinates that agree. -/
lemma size_inj {x y : Item kj} (h : sz x = sz y) :
    wt x = wt y ∧ (ofs x = ofs y → crd dv sv ev x = crd dv sv ev y) := by
  have bound : ∀ x : Item kj, |((ofs x : ℝ) + crd dv sv ev x / (100 * (MM + 1))) / 100| ≤ 9 / 100 := by
    intro x
    have h1 := crd_scaled dv sv ev MM dv_le sv_le ev_le {x}
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at h1
    have h2 : (wt x : ℝ) ≤ 8 := by
      have : wt x ≤ 8 := by rcases x with l | l | l <;> simp only [wt] <;> omega
      exact_mod_cast this
    have h3 : |(ofs x : ℝ)| ≤ 2 := by rcases x with l | l <;> simp [ofs]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    have := abs_add_le (ofs x : ℝ) (crd dv sv ev x / (100 * (MM + 1)))
    linarith
  have h1 : (wt x : ℝ) + (ofs x + crd dv sv ev x / (100 * (MM + 1))) / 100
      = wt y + (ofs y + crd dv sv ev y / (100 * (MM + 1))) / 100 := by
    unfold sz size at h; linarith
  have hw : wt x = wt y := by
    have b1 := abs_le.1 (bound x)
    have b2 := abs_le.1 (bound y)
    have c1 : (wt x : ℝ) < wt y + 1 := by linarith
    have c2 : (wt y : ℝ) < wt x + 1 := by linarith
    have c1 : wt x < wt y + 1 := by exact_mod_cast c1
    have c2 : wt y < wt x + 1 := by exact_mod_cast c2
    omega
  refine ⟨hw, fun ho => ?_⟩
  rw [hw, ho] at h1
  have hM : (0 : ℝ) < 100 * (MM + 1) := by positivity
  have h2 : (crd dv sv ev x : ℝ) / (100 * (MM + 1)) = crd dv sv ev y / (100 * (MM + 1)) := by linarith
  rw [div_left_inj₀ hM.ne'] at h2
  exact_mod_cast h2

/-- **Exactly `2 K + N` sizes are distinct.** -/
theorem card_sizes : #((univ : Finset (Item kj)).image sz) = 2 * ∑ j, kj j + ∑ j, nj j := by
  classical
  have hu : (univ : Finset (Item kj)) = (univ : Finset (Lab kj)).image dur
      ∪ (univ : Finset (Lab kj ⊕ Lab kj)).image Sum.inr := by
    ext x; rcases x with l | l <;> simp [dur]
  rw [hu, Finset.image_union, Finset.card_union_of_disjoint, Finset.image_image,
    Finset.image_image, add_comm]
  · congr 1
    · -- starts and ends
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_sum, Fintype.card_sigma]
      · simp only [Fintype.card_fin]; ring
      · intro x y hxy
        obtain ⟨h1, h2⟩ := size_inj hxy
        have h2 := h2 rfl
        rcases x with l | l <;> rcases y with m | m <;> simp only [wt, crd] at h1 h2
        · exact congrArg _ (sv_inj (Fin.ext (by omega)) (by omega))
        · omega
        · omega
        · exact congrArg _ (ev_inj (Fin.ext (by omega)) (by omega))
    · -- durations
      have h1 : ∀ l m : Lab kj, sz (dur l) = sz (dur m) ↔ dv l = dv m := by
        intro l m
        constructor
        · intro h
          have := (size_inj h).2 rfl
          simp only [crd] at this; omega
        · intro h; simp only [sz, size, wt, ofs, crd, h]
      have h2 : #((univ : Finset (Lab kj)).image (sz ∘ dur)) = #((univ : Finset (Lab kj)).image dv) := by
        have h3 : (univ : Finset (Lab kj)).image (sz ∘ dur)
            = ((univ : Finset (Lab kj)).image dv).image
              (fun x : ℕ => ((8 : ℝ) + (-2 + (x : ℝ) / (100 * (MM + 1))) / 100) / 15) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun l _ => ?_
          simp [sz, size, wt, ofs, crd]
        rw [h3, Finset.card_image_of_injective]
        intro x y hxy
        have hM : (0 : ℝ) < 100 * (MM + 1) := by positivity
        have h4 : (x : ℝ) / (100 * (MM + 1)) = y / (100 * (MM + 1)) := by
          simp only at hxy; linarith
        rw [div_left_inj₀ hM.ne'] at h4
        exact_mod_cast h4
      rw [h2, image_dv, Finset.card_image_of_injective _ Lf_mono.injective, card_range]
  · rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := h1
    obtain ⟨_, ⟨y, rfl⟩, h3⟩ := h2
    have h4 := (size_inj h3).1
    rcases y with m | m <;> simp only [wt] at h4 <;> omega

end Mirup.Upper
