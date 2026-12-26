import Mirup.Upper.Forest
import Mirup.Upper.Request

/-!
# `LP = K` and a packing into `K + 2` bins
-/

open Finset

namespace Mirup.Upper

attribute [local irreducible] kk nn sl du wd len AS ES DS rq RS RE

/-- A cover of the items by fitting patterns indexed by a finite type gives `LPle`. -/
lemma LPle_of {ι σ : Type*} [Fintype σ] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (s : ι → ℝ)
    (P : σ → Multiset ι) (x : σ → ℝ) (hx : ∀ j, 0 ≤ x j) (hP : ∀ j, ((P j).map s).sum ≤ 1) {c : ℝ}
    (hc : ∑ j, x j ≤ c) (hcov : ∀ i, 1 ≤ ∑ j, x j * ((P j).count i : ℝ)) :
    LPle (s ∘ e.symm) c := by
  classical
  let u := (Fintype.equivFin σ).symm
  refine ⟨_, fun j => (P (u j)).map e, fun j => x (u j), fun j => hx _, fun j => ?_, ?_, fun i => ?_⟩
  · unfold Fits load
    rw [Multiset.map_map]
    simpa [Function.comp_def] using hP (u j)
  · rwa [Equiv.sum_comp u x]
  · have h := hcov (e.symm i)
    rw [← Equiv.sum_comp u] at h
    refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    congr 2
    rw [← Multiset.count_map_eq_count' e _ e.injective, Equiv.apply_symm_apply]

/-- A cover of the items by fitting sets gives a packing. -/
lemma Packs_of {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] {n H : ℕ} (e : ι ≃ Fin n)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (B : τ → Finset ι) (hB : ∀ b, ∑ i ∈ B b, s i ≤ 1)
    (hcov : ∀ i, ∃ b, i ∈ B b) (hH : Fintype.card τ ≤ H) : Packs (s ∘ e.symm) H := by
  classical
  choose g hg using hcov
  let u := Fintype.equivFin τ
  refine ⟨fun i => Fin.castLE hH (u (g (e.symm i))), fun b => ?_⟩
  by_cases hb : ∃ t, Fin.castLE hH (u t) = b
  · obtain ⟨t, rfl⟩ := hb
    refine le_trans ?_ (hB t)
    have h1 : ∑ i ∈ (univ.filter fun i => Fin.castLE hH (u (g (e.symm i))) = Fin.castLE hH (u t)),
        (s ∘ e.symm) i = ∑ i ∈ ((univ.filter fun i =>
          Fin.castLE hH (u (g (e.symm i))) = Fin.castLE hH (u t)).map e.symm.toEmbedding), s i := by
      rw [Finset.sum_map]; rfl
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hs i
    intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    rw [mem_filter] at ha
    have := u.injective (Fin.castLE_injective hH ha.2)
    rw [← this]; exact hg _
  · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
    · norm_num
    · intro i _ h; exact hb ⟨_, h⟩

lemma range_sixth (g : ℕ → ℕ) (k : ℕ) :
    (Multiset.range (6 * k)).map (fun r => g (r / 6)) = 6 • (Multiset.range k).map g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Multiset.range_succ, Multiset.map_cons, ih, Multiset.nsmul_cons]
    rw [show (6 * k + 1 + 1 + 1 + 1 + 1) / 6 = k by omega, show (6 * k + 1 + 1 + 1 + 1) / 6 = k by omega,
      show (6 * k + 1 + 1 + 1) / 6 = k by omega, show (6 * k + 1 + 1) / 6 = k by omega,
      show (6 * k + 1) / 6 = k by omega, show 6 * k / 6 = k by omega]
    rw [show (6 : ℕ) • ({g k} : Multiset ℕ) = {g k, g k, g k, g k, g k, g k} from rfl]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

lemma perm_sixth {k : ℕ} (π : Equiv.Perm (Fin (6 * k))) {g : ℕ} (hg : g < k) :
    #(univ.filter fun r => (π r : ℕ) / 6 = g) = 6 := by
  have h1 : #(univ.filter fun r => (π r : ℕ) / 6 = g)
      = #((univ : Finset (Fin (6 * k))).filter fun r : Fin (6 * k) => (r : ℕ) / 6 = g) := by
    refine Finset.card_bij (fun r _ => π r) ?_ ?_ ?_
    · intro r hr; simpa using hr
    · intro a _ b _ h; exact π.injective h
    · intro b hb; exact ⟨π.symm b, by simpa using hb, by simp⟩
  rw [h1, card_fin_range (6 * k) (fun r => r / 6 = g)]
  have : (range (6 * k)).filter (fun r => r / 6 = g) = Ico (6 * g) (6 * g + 6) := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

section LP

lemma exists_slots (j : Fin 3) : ∃ (q : ℕ → ℕ × ℕ) (πD πS πE : Equiv.Perm (Fin (6 * kj j))),
    (∀ r, gD j ((πD r : ℕ) / 6) = (q r).2) ∧ (∀ r, gS j (πS r) = (q r).1) ∧
    (∀ r, gE j (πE r) = (q r).1 + (q r).2) := by
  obtain ⟨q, hq⟩ := exists_list (SL j)
  rw [card_SL] at hq
  have h1 : (Multiset.range (6 * kj j)).map (fun r => (q r).2)
      = (Multiset.range (6 * kj j)).map (fun r => gD j (r / 6)) := by
    rw [range_sixth, (enD j).map, DU, ← map_snd_sl Lf 7 0 (CC j) (bs j) 0]
    change _ = (SL j).map Prod.snd
    rw [← hq, Multiset.map_map]; rfl
  have h2 : (Multiset.range (6 * kj j)).map (fun r => (q r).1)
      = (Multiset.range (6 * kj j)).map (gS j) := by
    rw [(enS j).map, SM, ← hq, Multiset.map_map]; rfl
  have h3 : (Multiset.range (6 * kj j)).map (fun r => (q r).1 + (q r).2)
      = (Multiset.range (6 * kj j)).map (gE j) := by
    rw [(enE j).map, EM, ← hq, Multiset.map_map]; rfl
  obtain ⟨πD, hD⟩ := exists_perm _ _ h1
  obtain ⟨πS, hS⟩ := exists_perm _ _ h2
  obtain ⟨πE, hE⟩ := exists_perm _ _ h3
  exact ⟨q, πD, πS, πE, hD, hS, hE⟩

lemma div6_lt {k : ℕ} (r : Fin (6 * k)) : (r : ℕ) / 6 < k := by have := r.2; omega

/-- **The fractional plan of cost `K`.** -/
theorem lp_le {n : ℕ} (e : Item kj ≃ Fin n) : LPle (sz ∘ e.symm) ((∑ j, kj j : ℕ) : ℝ) := by
  classical
  choose q πD πS πE hD hS hE using exists_slots
  let D : (Σ j, Fin (6 * kj j)) → Lab kj := fun r => ⟨r.1, ⟨_, div6_lt (πD r.1 r.2)⟩⟩
  let S : (Σ j, Fin (6 * kj j)) → Lab kj := fun r => ⟨r.1, ⟨_, div6_lt (πS r.1 r.2)⟩⟩
  let E : (Σ j, Fin (6 * kj j)) → Lab kj := fun r => ⟨r.1, ⟨_, div6_lt (πE r.1 r.2)⟩⟩
  refine LPle_of e sz (fun r => {dur (D r), sta (S r), Upper.fin (E r)}) (fun _ => 1 / 6)
    (fun _ => by norm_num) ?_ ?_ ?_
  · intro r
    refine fits_of_job dv sv ev MM rfl ?_
    have h1 := (enS r.1).mono (6 * ((πS r.1 r.2 : ℕ) / 6)) (πS r.1 r.2) (by omega) (πS r.1 r.2).2
    have h2 := (enE r.1).mono (πE r.1 r.2) (6 * ((πE r.1 r.2 : ℕ) / 6) + 5) (by omega)
      (by have := div6_lt (πE r.1 r.2); omega)
    have h3 := hD r.1 r.2
    have h4 := hS r.1 r.2
    have h5 := hE r.1 r.2
    simp only [dv, sv, ev, D, S, E]
    omega
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
    push_cast; linarith
  · -- each label is covered six times
    have key : ∀ (π : ∀ j, Equiv.Perm (Fin (6 * kj j))) (l : Lab kj) (x : Item kj)
        (T : (Σ j, Fin (6 * kj j)) → Multiset (Item kj)),
        (∀ r : Fin (6 * kj l.1), (π l.1 r : ℕ) / 6 = l.2 → x ∈ T ⟨l.1, r⟩) →
        (1 : ℝ) ≤ ∑ r, 1 / 6 * ((T r).count x : ℝ) := by
      intro π l x T hT
      rw [Fintype.sum_sigma]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ r : Fin (6 * kj j),
        1 / 6 * ((T ⟨j, r⟩).count x : ℝ)) (fun j _ => Finset.sum_nonneg fun r _ => by positivity)
        (mem_univ l.1))
      calc (1 : ℝ) = ∑ r ∈ univ.filter (fun r => (π l.1 r : ℕ) / 6 = l.2), 1 / 6 := by
            rw [Finset.sum_const, perm_sixth (π l.1) l.2.2]; norm_num
        _ ≤ ∑ r ∈ univ.filter (fun r => (π l.1 r : ℕ) / 6 = l.2),
              1 / 6 * ((T ⟨l.1, r⟩).count x : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have h1 : 1 ≤ (T ⟨l.1, r⟩).count x :=
              Multiset.one_le_count_iff_mem.2 (hT r (mem_filter.1 hr).2)
            have h2 : (1 : ℝ) ≤ (T ⟨l.1, r⟩).count x := by exact_mod_cast h1
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun r _ _ => by positivity
    intro x
    rcases x with l | l | l
    · refine key πD l _ _ fun r hr => ?_
      have : D ⟨l.1, r⟩ = l := lab_ext rfl hr
      simp [this]
    · refine key πS l _ _ fun r hr => ?_
      have : S ⟨l.1, r⟩ = l := lab_ext rfl hr
      simp [this]
    · refine key πE l _ _ fun r hr => ?_
      have : E ⟨l.1, r⟩ = l := lab_ext rfl hr
      simp [this]

/-- **No plan is cheaper.** -/
theorem le_lp {n : ℕ} (e : Item kj ≃ Fin n) {c : ℝ} (h : LPle (sz ∘ e.symm) c) :
    ((∑ j, kj j : ℕ) : ℝ) ≤ c := by
  have h1 := price_bound (sz ∘ e.symm) (M := 1) zero_le_one (fun i => (wt (e.symm i) : ℝ) / 15)
    (fun i => by positivity) (fun P hP => ?_) h
  · rw [Equiv.sum_comp e.symm (fun x => (wt x : ℝ) / 15), ← Finset.sum_div, ← Nat.cast_sum,
      sum_wt] at h1
    push_cast at h1 ⊢; linarith
  · unfold Fits load at hP
    have h2 := wt_le_of_fits dv sv ev MM dv_le sv_le ev_le (P.map e.symm)
      (by rw [Multiset.map_map]; exact hP)
    have h3 : load (fun i => (wt (e.symm i) : ℝ) / 15) P = (((P.map e.symm).map wt).sum : ℕ) / 15 := by
      unfold load
      rw [Multiset.map_map]
      clear hP h2
      induction P using Multiset.induction_on with
      | empty => simp
      | cons x P ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, Function.comp]; push_cast; ring
    rw [h3, div_le_one (by norm_num)]
    exact_mod_cast h2

end LP

section Pack

noncomputable def RQ (j : Fin 3) : Multiset (ℕ × ℕ) := rq Lf 7 0 (CC j) (bs j) 0

lemma card_RQ (j : Fin 3) : (RQ j).card = kj j := by
  unfold RQ kj; exact card_rq _ _ _ _ _ _

lemma five_le_kj (j : Fin 3) : 5 ≤ kj j := by
  unfold kj; rw [kk_eq, CC_eq]; omega

/-- The requests of tree `j` with the ranks of their durations, starts and ends. Request `r`
may use start label `ρS r` and, unless it is among the last five, end label `ρE r + 5`. -/
lemma exists_requests (j : Fin 3) : ∃ ρD ρS ρE : Equiv.Perm (Fin (kj j)),
    ∀ r, (ρE r : ℕ) + 5 < kj j →
      gS j (6 * ρS r) + gD j (ρD r) ≤ gE j (6 * (ρE r + 5) + 5) := by
  obtain ⟨q, hq⟩ := exists_list (RQ j)
  rw [card_RQ] at hq
  obtain ⟨hS, eS⟩ := exists_enum' (T := (RQ j).map Prod.fst) (n := kj j)
    (by rw [Multiset.card_map, card_RQ])
  obtain ⟨hE, eE⟩ := exists_enum' (T := (RQ j).map fun q => q.1 + q.2) (n := kj j)
    (by rw [Multiset.card_map, card_RQ])
  have h1 : (Multiset.range (kj j)).map (fun r => (q r).2) = (Multiset.range (kj j)).map (gD j) := by
    rw [(enD j).map, DU, ← map_snd_rq Lf 7 0 (CC j) (bs j) 0]
    change _ = (RQ j).map Prod.snd
    rw [← hq, Multiset.map_map]; rfl
  have h2 : (Multiset.range (kj j)).map (fun r => (q r).1) = (Multiset.range (kj j)).map hS := by
    rw [eS.map, ← hq, Multiset.map_map]; rfl
  have h3 : (Multiset.range (kj j)).map (fun r => (q r).1 + (q r).2)
      = (Multiset.range (kj j)).map hE := by
    rw [eE.map, ← hq, Multiset.map_map]; rfl
  obtain ⟨ρD, hD⟩ := exists_perm _ _ h1
  obtain ⟨ρS, hS'⟩ := exists_perm _ _ h2
  obtain ⟨ρE, hE'⟩ := exists_perm _ _ h3
  refine ⟨ρD, ρS, ρE, fun r hr => ?_⟩
  have a1 : gS j (6 * ρS r) < (q r).1 + 1 := by
    have b1 := (eS.lt_iff (ρS r).2 ((q r).1 + 1)).1 (by rw [hS']; omega)
    rw [countP_map'] at b1
    have b2 := RS_le Lf 7 0 (CC j) (bs j) 0 ((q r).1 + 1)
    rw [← SM_count] at b2
    unfold RS at b2
    change _ < Multiset.countP _ (rq Lf 7 0 (CC j) (bs j) 0) at b1
    exact ((enS j).lt_iff (by have := (ρS r).2; omega) _).2 (by omega)
  have a2 : ¬ gE j (6 * (ρE r + 5) + 5) < (q r).1 + (q r).2 := by
    have b1 := (not_congr (eE.lt_iff (ρE r).2 ((q r).1 + (q r).2))).1 (by rw [hE']; omega)
    rw [countP_map'] at b1
    have b2 := ES_le grow 7 (z := 0) (base := bs j) (a := 0) (x := (q r).1 + (q r).2) (bd j)
    rw [← EM_count] at b2
    unfold RE at b2
    change ¬ _ < Multiset.countP _ (rq Lf 7 0 (CC j) (bs j) 0) at b1
    rw [(enE j).lt_iff (by omega)]
    omega
  have a3 := hD r
  omega

/-- Weights of the leftover items: kind (duration, start, end), tree. -/
def lw (x : Fin 3 × Fin 3 × Fin 5) : ℕ :=
  if x.1 = 0 then 8 else if x.1 = 1 then x.2.1 + 1 else 6 - x.2.1

/-- Bins of the leftover items: `(8,6)`, `(8,5,1)`, `(8,4,2)`, five each, `(3,3,3)`, `(3,3)`. -/
def lb (x : Fin 3 × Fin 3 × Fin 5) : Fin 17 :=
  if x.1 = 1 then
    (if x.2.1 = 2 then Fin.ofNat 17 (15 + x.2.2 / 3) else Fin.ofNat 17 (5 * (x.2.1 + 1) + x.2.2))
  else Fin.ofNat 17 (5 * x.2.1 + x.2.2)

lemma lb_ok : ∀ b, ∑ x ∈ univ.filter (fun x => lb x = b), lw x ≤ 14 := by decide +kernel

/-- **A packing into `K + 2` bins.** -/
theorem packs_two {n : ℕ} (e : Item kj ≃ Fin n) : Packs (sz ∘ e.symm) ((∑ j, kj j) + 2) := by
  classical
  choose ρD ρS ρE hρ using exists_requests
  have h5 := five_le_kj
  -- leftover items
  let top : ∀ j, Fin 5 → Fin (kj j) := fun j t => ⟨kj j - 5 + t, by have := h5 j; omega⟩
  let φ : Fin 3 × Fin 3 × Fin 5 → Item kj := fun x =>
    if x.1 = 0 then dur ⟨x.2.1, ρD _ ((ρE _).symm (top _ x.2.2))⟩
    else if x.1 = 1 then sta ⟨x.2.1, ρS _ ((ρE _).symm (top _ x.2.2))⟩
    else Upper.fin ⟨x.2.1, ⟨x.2.2, by have := h5 x.2.1; omega⟩⟩
  have hφ : ∀ x, wt (φ x) = lw x := by
    rintro ⟨κ, j, t⟩
    simp only [φ, lw]
    split_ifs <;> rfl
  let τ := (Σ j, {r : Fin (kj j) // (ρE j r : ℕ) + 5 < kj j}) ⊕ Fin 17
  let B : τ → Finset (Item kj) := fun b => match b with
    | Sum.inl ⟨j, r⟩ => {dur ⟨j, ρD j r⟩, sta ⟨j, ρS j r⟩, Upper.fin ⟨j, ⟨ρE j r + 5, r.2⟩⟩}
    | Sum.inr b => (univ.filter fun x => lb x = b).image φ
  have hpos : ∀ x, 0 ≤ sz x := fun x => (size_pos dv sv ev MM dv_le sv_le ev_le x).le
  refine Packs_of e sz hpos B ?_ ?_ ?_
  · rintro (⟨j, r⟩ | b)
    · have h1 := fits_of_job dv sv ev MM (d := ⟨j, ρD j r⟩) (s := ⟨j, ρS j r⟩)
        (e := ⟨j, ⟨ρE j r + 5, r.2⟩⟩) rfl (hρ j r r.2)
      refine le_trans (le_of_eq ?_) h1
      simp only [B]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [sz]
    · refine fits_of_wt_le dv sv ev MM dv_le sv_le ev_le _ ?_
      change ∑ x ∈ (univ.filter fun x => lb x = b).image φ, wt x ≤ 14
      refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) ?_
      simp only [hφ]
      exact lb_ok b
  · -- every item is covered
    have split : ∀ j (r : Fin (kj j)), (ρE j r : ℕ) + 5 < kj j ∨ ∃ t, (ρE j).symm (top j t) = r := by
      intro j r
      by_cases h : (ρE j r : ℕ) + 5 < kj j
      · exact Or.inl h
      · refine Or.inr ⟨⟨ρE j r - (kj j - 5), by have := (ρE j r).2; omega⟩, ?_⟩
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by simp only [top]; omega)
    have mem : ∀ x, φ x ∈ B (Sum.inr (lb x)) := fun x =>
      Finset.mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, rfl⟩)
    rintro (⟨j, g⟩ | ⟨j, g⟩ | ⟨j, g⟩)
    · rcases split j ((ρD j).symm g) with h | ⟨t, ht⟩
      · exact ⟨Sum.inl ⟨j, ⟨_, h⟩⟩, by simp [B]⟩
      · refine ⟨Sum.inr (lb (0, j, t)), ?_⟩
        convert mem (0, j, t) using 1
        simp [φ, ht]
    · rcases split j ((ρS j).symm g) with h | ⟨t, ht⟩
      · exact ⟨Sum.inl ⟨j, ⟨_, h⟩⟩, by simp [B]⟩
      · refine ⟨Sum.inr (lb (1, j, t)), ?_⟩
        convert mem (1, j, t) using 1
        simp [φ, ht]
    · by_cases hg : (g : ℕ) < 5
      · refine ⟨Sum.inr (lb (2, j, ⟨g, hg⟩)), ?_⟩
        exact mem (2, j, ⟨g, hg⟩)
      · have h6 : (g : ℕ) - 5 < kj j := by omega
        refine ⟨Sum.inl ⟨j, ⟨(ρE j).symm ⟨g - 5, h6⟩, by simp; omega⟩⟩, ?_⟩
        have : g = ⟨(g : ℕ) - 5 + 5, by omega⟩ := Fin.ext (by simp; omega)
        simp only [B, Finset.mem_insert, Finset.mem_singleton]
        right; right
        congr 3
        simpa using this
  · have h7 : ∀ j, Fintype.card {r : Fin (kj j) // (ρE j r : ℕ) + 5 < kj j} + 5 = kj j := by
      intro j
      have h8 : #(univ.filter fun r : Fin (kj j) => (ρE j r : ℕ) + 5 < kj j)
          = #((univ : Finset (Fin (kj j))).filter fun r : Fin (kj j) => (r : ℕ) + 5 < kj j) := by
        refine Finset.card_bij (fun r _ => ρE j r) ?_ ?_ ?_
        · intro r hr; simpa using hr
        · intro a _ b _ h; exact (ρE j).injective h
        · intro b hb; exact ⟨(ρE j).symm b, by simpa using hb, by simp⟩
      rw [Fintype.card_subtype, h8, card_fin_range (kj j) (fun r => r + 5 < kj j)]
      have : (range (kj j)).filter (fun r => r + 5 < kj j) = range (kj j - 5) := by
        ext r; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
      have := h5 j; omega
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have := h7 0; have := h7 1; have := h7 2
    omega

end Pack

end Mirup.Upper
