import Mirup.Upper.Descent
import Mirup.Upper.Enum
import Mirup.Upper.Encode

/-!
# Three trees, and why `K + 1` bins do not suffice
-/

open Finset

namespace Mirup.Upper

attribute [local irreducible] kk nn sl du wd len AS ES DS

/-- Bound for all parameters. -/
def bet : ℕ := 15 * 61 ^ 7

/-- Slot lengths by postorder rank. -/
def Lf : ℕ → ℕ
  | 0 => 6 * bet * 3 + 1
  | r + 1 => 6 * bet * (6 * bet * (Lf r + 1) + 1) + 1

lemma grow : Grow Lf bet := ⟨le_rfl, fun _ => le_rfl⟩

lemma bet_pos : 0 < bet := by unfold bet; positivity

attribute [irreducible] Lf bet

lemma Lf_mono : StrictMono Lf := grow.strictMono bet_pos

/-- Root parameters `5, 10, 15`. They are chosen by `Classical.choice` so that neither the
elaborator nor the kernel can start to evaluate the astronomically large trees. -/
noncomputable def CCs : {C : Fin 3 → ℕ // ∀ j, C j = 5 * (j + 1)} :=
  Classical.choice ⟨⟨_, fun _ => rfl⟩⟩

/-- Root parameters. -/
noncomputable def CC : Fin 3 → ℕ := CCs.1

lemma CC_eq (j : Fin 3) : CC j = 5 * (j + 1) := CCs.2 j

lemma bd (j : Fin 3) : Bd bet 7 (CC j) := by
  have h : CC j ≤ 15 := by rw [CC_eq]; omega
  refine ⟨by rw [CC_eq]; omega, le_rfl, ?_⟩
  unfold bet
  exact Nat.mul_le_mul_right _ h

/-- Number of labels of each kind in tree `j`. -/
noncomputable def kj (j : Fin 3) : ℕ := kk 7 0 (CC j)

/-- Number of internal nodes of tree `j`. -/
noncomputable def nj (j : Fin 3) : ℕ := nn 7 0 (CC j)

/-- Partial sums of three numbers. -/
def psum (n : Fin 3 → ℕ) : Fin 3 → ℕ := ![0, n 0, n 0 + n 1]

lemma psum_le (n : Fin 3 → ℕ) {l j : Fin 3} (h : l < j) : psum n l + n l ≤ psum n j := by
  fin_cases l <;> fin_cases j <;> simp [psum] at h ⊢

lemma psum_top (n : Fin 3 → ℕ) (l : Fin 3) : psum n l + n l ≤ psum n 2 + n 2 := by
  fin_cases l <;> simp [psum]
  omega

/-- Nodes visited before tree `j`. -/
noncomputable def bs : Fin 3 → ℕ := psum nj

attribute [irreducible] kj nj

lemma bs_le {l j : Fin 3} (h : l < j) : bs l + nj l ≤ bs j := psum_le nj h

lemma bs_top (l : Fin 3) : bs l + nj l ≤ bs 2 + nj 2 := psum_top nj l

attribute [irreducible] bs

noncomputable def SL (j : Fin 3) : Multiset (ℕ × ℕ) := sl Lf 7 0 (CC j) (bs j) 0
noncomputable def DU (j : Fin 3) : Multiset ℕ := du Lf 7 0 (CC j) (bs j)
noncomputable def SM (j : Fin 3) : Multiset ℕ := (SL j).map Prod.fst
noncomputable def EM (j : Fin 3) : Multiset ℕ := (SL j).map fun q => q.1 + q.2

lemma card_SL (j : Fin 3) : (SL j).card = 6 * kj j := by
  unfold SL kj; exact card_sl _ _ _ _ _ _
lemma card_SM (j : Fin 3) : (SM j).card = 6 * kj j := by rw [SM, Multiset.card_map, card_SL]
lemma card_EM (j : Fin 3) : (EM j).card = 6 * kj j := by rw [EM, Multiset.card_map, card_SL]
lemma card_DU (j : Fin 3) : (DU j).card = kj j := by
  unfold DU kj; exact card_du _ _ _ _ _

lemma countP_map' {α γ : Type*} (f : α → γ) (p : γ → Prop) [DecidablePred p] (s : Multiset α) :
    (s.map f).countP p = s.countP (fun a => p (f a)) := by
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]

lemma SM_count (j : Fin 3) (x : ℕ) : (SM j).countP (· < x) = AS Lf 7 0 (CC j) (bs j) 0 x := by
  unfold AS SM; exact countP_map' _ _ _
lemma EM_count (j : Fin 3) (x : ℕ) : (EM j).countP (· < x) = ES Lf 7 0 (CC j) (bs j) 0 x := by
  unfold ES EM; exact countP_map' _ _ _
lemma DU_count (j : Fin 3) (x : ℕ) : (DU j).countP (· < x) = DS Lf 7 0 (CC j) (bs j) x := by
  unfold DS; rfl

lemma exists_enum' {T : Multiset ℕ} {n : ℕ} (h : T.card = n) : ∃ g, Enum T n g :=
  h ▸ exists_enum T

/-- Sorted starts, ends and durations. -/
noncomputable def gS (j : Fin 3) : ℕ → ℕ := (exists_enum' (card_SM j)).choose
noncomputable def gE (j : Fin 3) : ℕ → ℕ := (exists_enum' (card_EM j)).choose
noncomputable def gD (j : Fin 3) : ℕ → ℕ := (exists_enum' (card_DU j)).choose

lemma enS (j : Fin 3) : Enum (SM j) (6 * kj j) (gS j) := (exists_enum' (card_SM j)).choose_spec
lemma enE (j : Fin 3) : Enum (EM j) (6 * kj j) (gE j) := (exists_enum' (card_EM j)).choose_spec
lemma enD (j : Fin 3) : Enum (DU j) (kj j) (gD j) := (exists_enum' (card_DU j)).choose_spec

/-- Values of the labels: in each group of six the first start and the last end are retained. -/
noncomputable def sv (l : Lab kj) : ℕ := gS l.1 (6 * l.2)
noncomputable def ev (l : Lab kj) : ℕ := gE l.1 (6 * l.2 + 5)
noncomputable def dv (l : Lab kj) : ℕ := gD l.1 l.2

/-- Upper bound for all coordinates. -/
noncomputable def MM : ℕ := Lf (bs 2 + nj 2)

lemma Enum.mem {T : Multiset ℕ} {n : ℕ} {g : ℕ → ℕ} (H : Enum T n g) {r : ℕ} (hr : r < n) :
    g r ∈ T := by
  rw [← H.map]; exact Multiset.mem_map_of_mem g (Multiset.mem_range.2 hr)

lemma wd_root (j : Fin 3) {r : ℕ} (hr : bs j + nj j ≤ r) : wd Lf 7 0 (CC j) (bs j) < Lf r := by
  unfold nj at hr; exact wd_lt grow (bd j) hr

lemma EM_le (j : Fin 3) {x : ℕ} (hx : x ∈ EM j) : x ≤ wd Lf 7 0 (CC j) (bs j) := by
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  have := (mem_sl grow (bd j) hq).2; omega

lemma SM_le (j : Fin 3) {x : ℕ} (hx : x ∈ SM j) : x ≤ wd Lf 7 0 (CC j) (bs j) := by
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  have := (mem_sl grow (bd j) hq).2; omega

lemma ev_le' (l : Lab kj) : ev l ≤ wd Lf 7 0 (CC l.1) (bs l.1) :=
  EM_le _ ((enE l.1).mem (by have := l.2.2; omega))

lemma ev_le (l : Lab kj) : ev l ≤ MM := (ev_le' l).trans (wd_root _ (bs_top _)).le

lemma sv_le (l : Lab kj) : sv l ≤ MM :=
  (SM_le _ ((enS l.1).mem (by have := l.2.2; omega))).trans (wd_root _ (bs_top _)).le

lemma dv_le (l : Lab kj) : dv l ≤ MM :=
  (mem_du grow (bd l.1) ((enD l.1).mem l.2.2)).2.trans (Lf_mono.monotone (by
    have := bs_top l.1; unfold nj at *; omega))

/-- Item sizes of the instance. -/
noncomputable def sz : Item kj → ℝ := size dv sv ev MM

lemma lab_ext {k : Fin 3 → ℕ} {l m : Lab k} (h : l.1 = m.1) (h' : (l.2 : ℕ) = m.2) : l = m := by
  obtain ⟨j, g⟩ := l; obtain ⟨j', g'⟩ := m
  dsimp at h; subst h; congr; exact Fin.ext h'

lemma inj_count {ι : Type*} {k : Fin 3 → ℕ} (J : Finset ι) (s : ι → Lab k)
    (hs : Function.Injective s) (j : Fin 3) (hJ : ∀ b ∈ J, (s b).1 = j) (p : ℕ → Prop)
    [DecidablePred p] :
    #(J.filter fun b => p (s b).2) ≤ #((range (k j)).filter p) := by
  refine Finset.card_le_card_of_injOn (fun b => ((s b).2 : ℕ)) ?_ ?_
  · intro b hb
    have hb : b ∈ J.filter fun b => p (s b).2 := hb
    rw [mem_filter] at hb
    have h1 := (s b).2.2
    have h2 : k (s b).1 = k j := by rw [hJ b hb.1]
    exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_range.2 (h1.trans_eq h2), hb.2⟩)
  · intro b hb c hc hbc
    have hb : b ∈ J.filter fun b => p (s b).2 := hb
    have hc : c ∈ J.filter fun b => p (s b).2 := hc
    rw [mem_filter] at hb hc
    exact hs (lab_ext ((hJ b hb.1).trans (hJ c hc.1).symm) hbc)

lemma count_starts (j : Fin 3) {x y : ℕ} (hxy : x ≤ y) :
    #((range (kj j)).filter fun g => x ≤ gS j (6 * g) ∧ gS j (6 * g) < y)
      + (AS Lf 7 0 (CC j) (bs j) 0 x + 5) / 6 = (AS Lf 7 0 (CC j) (bs j) 0 y + 5) / 6 := by
  have key : ∀ x, #((range (kj j)).filter fun g => gS j (6 * g) < x)
      = (AS Lf 7 0 (CC j) (bs j) 0 x + 5) / 6 := by
    intro x
    have h := card_sixth (kj j) ((SM j).countP (· < x)) 0 (by norm_num)
      ((Multiset.countP_le_card _ _).trans (card_SM j).le)
    rw [SM_count] at h
    rw [← Nat.sub_zero (AS _ _ _ _ _ _ _ + 5), ← h]
    congr 1
    refine Finset.filter_congr fun g hg => ?_
    rw [mem_range] at hg
    rw [(enS j).lt_iff (by omega), SM_count, add_zero]
  rw [← key x, ← key y, ← Finset.card_union_of_disjoint]
  · congr 1; ext g; simp only [mem_union, mem_filter]; constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, by omega⟩
    · intro h
      by_cases h' : gS j (6 * g) < x
      · exact Or.inr ⟨h.1, h'⟩
      · exact Or.inl ⟨h.1, by omega, h.2⟩
  · rw [Finset.disjoint_left]; intro g; simp only [mem_filter]; omega

lemma count_ends (j : Fin 3) (x : ℕ) :
    #((range (kj j)).filter fun g => x ≤ gE j (6 * g + 5)) + ES Lf 7 0 (CC j) (bs j) 0 x / 6
      = kj j := by
  have h := card_sixth (kj j) ((EM j).countP (· < x)) 5 (by norm_num)
    ((Multiset.countP_le_card _ _).trans (card_EM j).le)
  rw [EM_count, Nat.add_sub_cancel] at h
  have h2 : (range (kj j)).filter (fun g => 6 * g + 5 < ES Lf 7 0 (CC j) (bs j) 0 x)
      = (range (kj j)).filter fun g => ¬ x ≤ gE j (6 * g + 5) := by
    refine Finset.filter_congr fun g hg => ?_
    rw [mem_range] at hg
    rw [not_le, (enE j).lt_iff (by omega), EM_count]
  rw [← h, h2, Finset.card_filter_add_card_filter_not, card_range]

lemma count_durs (j : Fin 3) (x : ℕ) :
    #((range (kj j)).filter fun g => x ≤ gD j g) + DS Lf 7 0 (CC j) (bs j) x = kj j := by
  have h1 : DS Lf 7 0 (CC j) (bs j) x ≤ kj j := by
    unfold kj; exact DS_le _ _ _ _ _
  have h2 : (range (kj j)).filter (fun g => ¬ x ≤ gD j g) = range (DS Lf 7 0 (CC j) (bs j) x) := by
    ext g; rw [mem_filter, mem_range, mem_range]
    constructor
    · rintro ⟨hg, h⟩; rwa [not_le, (enD j).lt_iff hg, DU_count] at h
    · intro h
      have hg : g < kj j := by omega
      exact ⟨hg, by rwa [not_le, (enD j).lt_iff hg, DU_count]⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := range (kj j)) (fun g => x ≤ gD j g)
  rw [h2, card_range, card_range] at h3
  exact h3

/-- Count a predicate over labels tree by tree. -/
lemma card_lab {k : Fin 3 → ℕ} (p : Lab k → Prop) [DecidablePred p] :
    #(univ.filter p) = ∑ j, #((univ : Finset (Fin (k j))).filter fun g => p ⟨j, g⟩) := by
  simp only [Finset.card_filter, Fintype.sum_sigma]

lemma card_fin_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    #((univ : Finset (Fin n)).filter fun g : Fin n => p (g : ℕ)) = #((range n).filter p) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]

/-- **`K + 1` bins do not suffice.** -/
theorem not_packs {H : ℕ} (hH : H ≤ (∑ j, kj j) + 1) (f : Item kj → Fin H)
    (hf : ∀ b, ∑ x ∈ univ.filter (fun x => f x = b), sz x ≤ 1) : False := by
  classical
  set P : Fin H → Multiset (Item kj) := fun b => (univ.filter fun x => f x = b).val with hP
  have hfit : ∀ b, ((P b).map (size dv sv ev MM)).sum ≤ 1 := hf
  have hmem : ∀ b x, x ∈ P b ↔ f x = b := by intro b x; simp [hP]
  have hle : ∀ b, ((P b).map wt).sum ≤ 15 := fun b =>
    wt_le_of_fits dv sv ev MM dv_le sv_le ev_le _ (hfit b)
  have htot : ∑ b, ((P b).map wt).sum = 15 * ∑ j, kj j := by
    rw [← sum_wt]
    exact Finset.sum_fiberwise univ f wt
  let ι := {b : Fin H // ((P b).map wt).sum = 15}
  have hι : ∑ j, kj j ≤ Fintype.card ι + 14 := by
    have h1 : ∑ b, ((P b).map wt).sum
        ≤ ∑ b : Fin H, (14 + if ((P b).map wt).sum = 15 then 1 else 0) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have := hle b
      split_ifs <;> omega
    rw [htot, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.card_filter, smul_eq_mul] at h1
    rw [Fintype.card_subtype]
    omega
  have hjob : ∀ b : ι, ∃ d s e : Lab kj, s.1 = e.1 ∧ P b.1 = {dur d, sta s, Upper.fin e}
      ∧ sv s + dv d ≤ ev e := fun b =>
    job_of_fits dv sv ev MM dv_le sv_le ev_le _ (hfit b.1) b.2
  choose d s e hse hPb hjob using hjob
  have hfd : ∀ b : ι, f (dur (d b)) = b.1 := fun b => (hmem _ _).1 (by rw [hPb]; simp)
  have hfs : ∀ b : ι, f (sta (s b)) = b.1 := fun b => (hmem _ _).1 (by rw [hPb]; simp)
  have hfe : ∀ b : ι, f (Upper.fin (e b)) = b.1 := fun b => (hmem _ _).1 (by rw [hPb]; simp)
  have hdi : Function.Injective d := fun b c h => Subtype.ext (by rw [← hfd, ← hfd, h])
  have hsi : Function.Injective s := fun b c h => Subtype.ext (by rw [← hfs, ← hfs, h])
  have hei : Function.Injective e := fun b c h => Subtype.ext (by rw [← hfe, ← hfe, h])
  let J : Fin 3 → Finset ι := fun j => univ.filter fun b => (s b).1 = j
  have hJs : ∀ j, ∀ b ∈ J j, (s b).1 = j := fun j b hb => (mem_filter.1 hb).2
  have hJe : ∀ j, ∀ b ∈ J j, (e b).1 = j := fun j b hb => (hse b).symm.trans (hJs j b hb)
  have hJcard : ∀ q : ι → Prop, [DecidablePred q] →
      #(univ.filter q) = ∑ j, #((J j).filter q) := by
    intro q _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => (s b).1) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext b; simp only [J, mem_filter, mem_univ, true_and]; tauto
  have hJle : ∀ j, #(J j) ≤ kj j := by
    intro j
    have := inj_count (J j) s hsi j (hJs j) (fun _ => True)
    simpa using this
  -- each tree loses at least five jobs
  have key : ∀ j, (∀ l, j < l → #(J l) + 5 ≤ kj l) → #(J j) + 5 ≤ kj j := by
    intro j hlater
    by_contra hno
    refine Core.false (J := J j) (s := fun b => sv (s b)) (e := fun b => ev (e b))
      (ℓ := fun b => dv (d b)) (k := kj j) (q := 10 - 5 * j) grow (bd j) (base := bs j)
      ⟨fun b _ => hjob b, ?_, ?_, by omega, ?_, by rw [CC_eq]; omega⟩
    · intro x y hxy
      rw [← count_starts j hxy]
      refine Nat.add_le_add_right ?_ _
      refine le_trans (le_of_eq ?_) (inj_count (J j) s hsi j (hJs j)
        (fun g => x ≤ gS j (6 * g) ∧ gS j (6 * g) < y))
      congr 1
      refine Finset.filter_congr fun b hb => ?_
      simp only [sv, hJs j b hb]
    · intro x
      conv_rhs => rw [← count_ends j x]
      refine Nat.add_le_add_right ?_ _
      refine le_trans (le_of_eq ?_) (inj_count (J j) e hei j (hJe j)
        (fun g => x ≤ gE j (6 * g + 5)))
      congr 1
      refine Finset.filter_congr fun b hb => ?_
      simp only [ev, hJe j b hb]
    · intro lam hl0 hl1
      -- count long duration labels
      have c1 : #(univ.filter fun l : Lab kj => lam ≤ dv l)
          ≤ #(univ.filter fun b : ι => lam ≤ dv (d b)) + 14 := by
        have h1 : #((univ.filter fun l : Lab kj => lam ≤ dv l) ∩ univ.image d)
            ≤ #(univ.filter fun b : ι => lam ≤ dv (d b)) := by
          refine le_trans (Finset.card_le_card ?_)
            (Finset.card_image_le (s := univ.filter fun b : ι => lam ≤ dv (d b)) (f := d))
          intro l hl
          rw [mem_inter, mem_filter, mem_image] at hl
          obtain ⟨⟨_, h2⟩, b, _, rfl⟩ := hl
          exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h2⟩)
        have h2 : #((univ.filter fun l : Lab kj => lam ≤ dv l) \ univ.image d) ≤ 14 := by
          refine le_trans (Finset.card_le_card (t := univ \ univ.image d)
            (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl)) ?_
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_image_of_injective _ hdi, Finset.card_univ, Fintype.card_sigma]
          simp only [Fintype.card_fin]
          omega
        have h3 := Finset.card_inter_add_card_sdiff (univ.filter fun l : Lab kj => lam ≤ dv l)
          (univ.image d)
        omega
      rw [card_lab, hJcard] at c1
      have c2 : ∀ l, #((univ : Finset (Fin (kj l))).filter fun g => lam ≤ dv ⟨l, g⟩)
          + DS Lf 7 0 (CC l) (bs l) lam = kj l := by
        intro l
        exact (congrArg (· + DS Lf 7 0 (CC l) (bs l) lam)
          (card_fin_range (kj l) (fun g => lam ≤ gD l g))).trans (count_durs l lam)
      have c3 : ∀ l, j < l → DS Lf 7 0 (CC l) (bs l) lam = 0 := by
        intro l hl
        rw [DS, Multiset.countP_eq_zero]
        intro x hx
        have h1 := (mem_du grow (bd l) hx).1
        have h2 := bs_le hl
        have h3 : len Lf 7 0 (CC j) (bs j) ≤ Lf (bs l) := by
          unfold len
          exact Lf_mono.monotone (by unfold nj at h2; omega)
        omega
      have c4 : ∀ l, l < j → #((J l).filter fun b => lam ≤ dv (d b)) = 0 := by
        intro l hl
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb
        have h1 := hjob b
        have h2 := ev_le' (e b)
        rw [hJe l b hb] at h2
        have h3 := wd_root l (bs_le hl)
        omega
      have c5 : ∀ l, #((J l).filter fun b => lam ≤ dv (d b)) ≤ #(J l) :=
        fun l => Finset.card_filter_le _ _
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at c1
      have k0 := c2 0; have k1 := c2 1; have k2 := c2 2
      have l0 := c5 0; have l1 := c5 1; have l2 := c5 2
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · have m1 := hlater 1 (by decide); have m2 := hlater 2 (by decide)
        have o1 := c3 1 (by decide); have o2 := c3 2 (by decide)
        simp only [Fin.val_zero]; omega
      · have m2 := hlater 2 (by decide)
        have o0 := c4 0 (by decide); have o2 := c3 2 (by decide)
        simp only [Fin.val_one]; omega
      · have o0 := c4 0 (by decide); have o1 := c4 1 (by decide)
        simp only [Fin.val_two]; omega
  have h2 := key 2 (fun l hl => absurd hl (by omega))
  have h1 := key 1 (fun l hl => by
    obtain rfl : l = 2 := by omega
    exact h2)
  have h0 := key 0 (fun l hl => by
    obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
    · exact h1
    · exact h2)
  have h3 := hJcard (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h3
  rw [Fin.sum_univ_three] at h3 hι
  omega

end Mirup.Upper
