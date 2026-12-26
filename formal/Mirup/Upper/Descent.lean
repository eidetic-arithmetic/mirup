import Mirup.Upper.Count

/-!
# The descent: a tree that loses at most four jobs is contradictory
-/

open Finset

namespace Mirup.Upper

/-- Jobs of one tree in a packing. `A`, `E`, `D` count the original starts, ends and duration
labels of the tree below a threshold; a sixth of the starts and ends are retained. -/
structure Core {ι : Type*} (J : Finset ι) (s e ℓ : ι → ℕ) (A E D : ℕ → ℕ) (k q C0 lam0 lam1 : ℕ) :
    Prop where
  job : ∀ b ∈ J, s b + ℓ b ≤ e b
  starts : ∀ x y, x ≤ y → #(J.filter fun b => x ≤ s b ∧ s b < y) + (A x + 5) / 6 ≤ (A y + 5) / 6
  ends : ∀ x, #(J.filter fun b => x ≤ e b) + E x / 6 ≤ k
  card : k ≤ #J + 4
  long : ∀ lam, lam0 ≤ lam → lam ≤ lam1 → k + q ≤ #(J.filter fun b => lam ≤ ℓ b) + D lam + 14
  root : C0 + q = 15

variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {s e ℓ : ι → ℕ} {A E D : ℕ → ℕ}
  {k q C0 lam0 lam1 : ℕ}

/-- **Cut bound.** -/
lemma Core.cut (H : Core J s e ℓ A E D k q C0 lam0 lam1) (x : ℕ) :
    #(J.filter fun b => s b < x ∧ x ≤ e b) + E x / 6 ≤ (A x + 5) / 6 + 4 := by
  have h1 := H.starts 0 x (Nat.zero_le _)
  have h2 := H.ends x
  have h3 := H.card
  have h4 : #(J.filter fun b => x ≤ e b) + #(J.filter fun b => ¬ x ≤ e b) = #J :=
    Finset.card_filter_add_card_filter_not _
  have h5 : #(J.filter fun b => s b < x ∧ x ≤ e b) + #(J.filter fun b => ¬ x ≤ e b)
      ≤ #(J.filter fun b => 0 ≤ s b ∧ s b < x) := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun b hb => ?_
      simp only [mem_union, mem_filter] at hb ⊢
      rcases hb with hb | hb
      · exact ⟨hb.1, Nat.zero_le _, hb.2.1⟩
      · have := H.job b hb.1
        exact ⟨hb.1, Nat.zero_le _, by omega⟩
    · rw [Finset.disjoint_left]; intro b; simp only [mem_filter]; tauto
  omega

variable {L : ℕ → ℕ} {β : ℕ}

lemma arith_slot {EV p m K a a' : ℕ} (h1 : a = EV + p + (m + 6 * K))
    (h2 : a' = EV + p + (m + 1 + 6 * K + 0)) :
    (a' + 5) / 6 ≤ (a + 5) / 6 + (if 6 ∣ EV % 6 + p + m then 1 else 0) := by
  split_ifs with hd <;> omega

lemma arith_child {EV h m K K' a e : ℕ} (hh : h ≤ 6)
    (h1 : a = EV + (6 - h) + (m + 1 + 6 * K + 6 * K')) (h2 : e = EV + (m + 6 * K + 6 * K')) :
    (a + 5) / 6 + 4 ≤ e / 6 + (6 - h) + cb (h + 1) ((EV % 6 + m) % 6) := by
  unfold cb; rw [show 7 - (h + 1) = 6 - h by omega]
  omega

/-- Long jobs that start before child `i`. -/
lemma Core.charge (H : Core J s e ℓ A E D k q C0 lam0 lam1) (hL : Grow L β)
    {h z C base a EV : ℕ} {Sel : Finset ι} (hb : Bd β (h + 1) C)
    (hA : ∀ x, a ≤ x → x ≤ a + wd L (h + 1) z C base + 1 →
      A x = EV + (6 - h) + AS L (h + 1) z C base a x)
    (hE : ∀ x, a ≤ x → x ≤ a + wd L (h + 1) z C base + 1 →
      E x = EV + ES L (h + 1) z C base a x)
    (hz : EV % 6 = z)
    (h5 : #(J.filter fun b => L base ≤ ℓ b ∧ s b < a) + C0 ≤ C)
    (hS : Sel ⊆ J) (hSc : #Sel = 6 - h)
    (hSe : ∀ b ∈ Sel, s b < a ∧ a + wd L (h + 1) z C base ≤ e b)
    {i : ℕ} (hi : i < 6 * C) (m : ℕ) (hm : m ≤ i) :
    #(J.filter fun b => L (cbase h z C base i) ≤ ℓ b ∧ s b < st L h z C base a m) + C0
      ≤ C + ∑ t ∈ range m, (if 6 ∣ z + (7 - (h + 1)) + t then 1 else 0)
        + ∑ t ∈ range m, cb (h + 1) ((z + t) % 6) := by
  have hmono : StrictMono L := hL.strictMono (hb.1.trans_le hb.le)
  have hh7 := hb.2.1
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card fun b hb' => ?_) _) h5
    simp only [mem_filter, st, zero_mul, add_zero] at hb' ⊢
    have : L base ≤ L (cbase h z C base i) := hmono.monotone (by unfold cbase; omega)
    exact ⟨hb'.1, this.trans hb'.2.1, hb'.2.2⟩
  | succ m ih =>
    have ih := ih (by omega)
    have hmC : m < 6 * C := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set lam := L (cbase h z C base i) with hlam
    set x := ca L h z C base a m + cw L h z C base m + 1 with hx
    have hw := st_window (L := L) (h := h) (z := z) (base := base) (a := a) hb.1 hmC
    have hlast := st_last (L := L) h z C base a hb.1
    have hmon := st_mono (L := L) h z C base a (show m + 1 ≤ 6 * C by omega)
    have hc := st_lt_ca (L := L) h z C base a m
    have hbef := child_before hL (z := z) (base := base) (a := a) hb hmC (show m < m + 1 by omega)
    have hbm := hb.child (z := z) hmC
    have hdm := ca_add_lt hL (z := z) (base := base) (a := a) hb hmC
    -- values of the counts
    have A1 := hA (st L h z C base a m) hw.1 (by omega)
    rw [AS_st hL hb hmC.le] at A1
    have A2 := hA (ca L h z C base a m) (by omega) (by omega)
    rw [AS_child hL hb hmC le_rfl (by omega), AS_low hL hbm le_rfl] at A2
    have A3 := hA x (by omega) (by omega)
    rw [AS_child hL hb hmC (by omega) le_rfl, AS_high hL hbm (by unfold cw at hx; omega)] at A3
    have A4 := hA (st L h z C base a (m + 1)) (by omega) (by omega)
    rw [AS_st hL hb (by omega), Kc_succ] at A4
    have E3 := hE x (by omega) (by omega)
    rw [ES_child hL hb hmC (by omega) le_rfl, ES_high hL hbm (by unfold cw at hx; omega)] at E3
    -- the three new pieces
    have A5 : A (st L h z C base a (m + 1)) = A x := by omega
    have c1 := H.starts (st L h z C base a m) (ca L h z C base a m) (by omega)
    have c3 := H.starts x (st L h z C base a (m + 1)) (by omega)
    have c2 : #(J.filter fun b => lam ≤ ℓ b ∧ (ca L h z C base a m ≤ s b ∧ s b < x)) + #Sel
        ≤ #(J.filter fun b => s b < x ∧ x ≤ e b) := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun b hb' => ?_
        rw [mem_union, mem_filter] at hb'
        rw [mem_filter]
        rcases hb' with hb' | hb'
        · have h1 := H.job b hb'.1
          have h2 : cw L h z C base m < lam := by
            unfold cw
            refine wd_lt hL hbm ?_
            rw [← cbase_succ]
            exact cbase_mono h z C base (by omega)
          have h3 : ca L h z C base a m + cw L h z C base m < s b + ℓ b := by
            have := hb'.2.1; have := hb'.2.2.1; omega
          have h4 := hb'.2.2.2
          exact ⟨hb'.1, h4, by omega⟩
        · have := hSe b hb'
          exact ⟨hS hb', by omega, by omega⟩
      · rw [Finset.disjoint_left]; intro b hb1 hb2
        rw [mem_filter] at hb1
        have := hSe b hb2
        omega
    have c2' := H.cut x
    have hun : (J.filter fun b => lam ≤ ℓ b ∧ s b < st L h z C base a (m + 1))
        ⊆ (J.filter fun b => lam ≤ ℓ b ∧ s b < st L h z C base a m)
          ∪ (J.filter fun b => st L h z C base a m ≤ s b ∧ s b < ca L h z C base a m)
          ∪ (J.filter fun b => lam ≤ ℓ b ∧ (ca L h z C base a m ≤ s b ∧ s b < x))
          ∪ (J.filter fun b => x ≤ s b ∧ s b < st L h z C base a (m + 1)) := by
      intro b hb'
      simp only [mem_union, mem_filter] at hb' ⊢
      obtain ⟨h1, h2, h3⟩ := hb'
      by_cases u1 : s b < st L h z C base a m
      · tauto
      by_cases u2 : s b < ca L h z C base a m
      · exact Or.inl (Or.inl (Or.inr ⟨h1, by omega, u2⟩))
      by_cases u3 : s b < x
      · exact Or.inl (Or.inr ⟨h1, h2, by omega, u3⟩)
      · exact Or.inr ⟨h1, by omega, h3⟩
    have hcard := (Finset.card_le_card hun).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have e1 := arith_slot A1 A2
    have e2 := arith_child (by omega) A3 E3
    rw [hz] at e1 e2
    rw [show 7 - (h + 1) = 6 - h by omega] at ih ⊢
    clear hA hE hbm hb hw hlast hmon hc hbef hdm A1 A2 A3 A4 E3
    omega

/-- **The descent.** -/
theorem Core.descent (H : Core J s e ℓ A E D k q C0 lam0 lam1) (hL : Grow L β) (h : ℕ) :
    ∀ (z C base a EV Cb : ℕ) (Sel : Finset ι), Bd β h C →
    (∀ x, a ≤ x → x ≤ a + wd L h z C base + 1 → A x = EV + (7 - h) + AS L h z C base a x) →
    (∀ x, a ≤ x → x ≤ a + wd L h z C base + 1 → E x = EV + ES L h z C base a x) →
    EV % 6 = z → 6 * Cb ≤ EV → lam0 ≤ L base → (h ≠ 0 → len L h z C base ≤ lam1) →
    (h ≠ 0 → ∀ x ≤ len L h z C base, D x ≤ Cb + DS L h z C base x) →
    #(J.filter fun b => L base ≤ ℓ b ∧ s b < a) + C0 ≤ C →
    Sel ⊆ J → #Sel = 7 - h → (∀ b ∈ Sel, s b < a ∧ a + wd L h z C base ≤ e b) → False := by
  induction h with
  | zero =>
    intro z C base a EV Cb Sel hb hA hE hz h3 hl0 hl1 _ h5 hS hSc hSe
    have h1 := H.cut a
    have h2 : #Sel ≤ #(J.filter fun b => s b < a ∧ a ≤ e b) := by
      refine Finset.card_le_card fun b hb' => ?_
      have := hSe b hb'
      exact mem_filter.2 ⟨hS hb', this.1, by omega⟩
    have h4 := hA a le_rfl (by omega)
    have h6 := hE a le_rfl (by omega)
    rw [AS_low hL hb le_rfl] at h4
    rw [ES_low hL hb le_rfl] at h6
    omega
  | succ h ih =>
    intro z C base a EV Cb Sel hb hA hE hz h3 hl0 hl1 h4 h5 hS hSc hSe
    have hmono : StrictMono L := hL.strictMono (hb.1.trans_le hb.le)
    have hh7 := hb.2.1
    have hz6 : z < 6 := by omega
    have hn := nn_pos h z C
    rw [show 7 - (h + 1) = 6 - h by omega] at hA hSc
    set lam := len L (h + 1) z C base with hlam
    set bb := a + wd L (h + 1) z C base with hbb
    have hlam1 : L base ≤ lam := hmono.monotone (by omega)
    -- a long job inside the window
    obtain ⟨b, hbJ, hb1, hb2, hb3⟩ : ∃ b ∈ J, a ≤ s b ∧ e b ≤ bb ∧ lam ≤ ℓ b := by
      by_contra hno
      push Not at hno
      have l1 := H.long lam (hl0.trans hlam1) (hl1 (by omega))
      have l2 := h4 (by omega) lam le_rfl
      have l3 := DS_len (L := L) h z C base
      rw [← hlam] at l3
      have l4 := H.ends (bb + 1)
      have l5 := hE (bb + 1) (by omega) le_rfl
      rw [ES_high hL hb (by omega)] at l5
      have l6 : #(J.filter fun b => lam ≤ ℓ b)
          ≤ #(J.filter fun b => L base ≤ ℓ b ∧ s b < a) + #(J.filter fun b => bb + 1 ≤ e b) := by
        refine le_trans (Finset.card_le_card fun b hb' => ?_) (Finset.card_union_le _ _)
        rw [mem_filter] at hb'
        rw [mem_union, mem_filter, mem_filter]
        by_cases u1 : s b < a
        · exact Or.inl ⟨hb'.1, by omega, u1⟩
        · by_cases u2 : e b ≤ bb
          · have := hno b hb'.1 (by omega) u2; omega
          · exact Or.inr ⟨hb'.1, by omega⟩
      have := H.root
      omega
    obtain ⟨i, hi, hi1, hi2⟩ := stagger hL hb hb1 hb2
      (by have := H.job b hbJ; omega)
    have hw := st_window (L := L) (h := h) (z := z) (base := base) (a := a) hb.1 hi
    have hc := st_lt_ca (L := L) h z C base a i
    have hd := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
    have hbi := hb.child (z := z) hi
    have hch := H.charge hL hb hA hE hz h5 hS hSc hSe hi i le_rfl
    have hlc : h ≠ 0 → len L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) ≤ lam := by
      intro h0
      refine hmono.monotone ?_
      have h8 := cbase_succ h z C base i
      have h9 := cbase_last h z C base
      have h10 := cbase_mono h z C base (show i + 1 ≤ 6 * C by omega)
      omega
    refine ih ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i)
      (EV + i + 6 * Kc h z C i) (Cb + Kc h z C i) (insert b Sel) hbi ?_ ?_ (by omega) (by omega)
      (hl0.trans (hmono.monotone (by unfold cbase; omega)))
      (fun h0 => (hlc h0).trans (hl1 (by omega))) ?_ ?_ ?_ ?_ ?_
    · intro x hx hx'
      change x ≤ ca L h z C base a i + cw L h z C base i + 1 at hx'
      rw [hA x (by omega) (by omega), AS_child hL hb hi hx hx']
      omega
    · intro x hx hx'
      change x ≤ ca L h z C base a i + cw L h z C base i + 1 at hx'
      rw [hE x (by omega) (by omega), ES_child hL hb hi hx hx']
      omega
    · intro h0 x hx
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      have h6 := DS_child hL hb hi hx
      have h7 := h4 (by omega) x (hx.trans (hlc h0))
      omega
    · -- starts before child `i`
      have A1 := hA (st L h z C base a i) hw.1 (by omega)
      rw [AS_st hL hb hi.le] at A1
      have A2 := hA (ca L h z C base a i) (by omega) (by omega)
      rw [AS_child hL hb hi le_rfl (by omega), AS_low hL hbi le_rfl] at A2
      have c1 := H.starts (st L h z C base a i) (ca L h z C base a i) (by omega)
      have hun : #(J.filter fun b => L (cbase h z C base i) ≤ ℓ b ∧ s b < ca L h z C base a i)
          ≤ #(J.filter fun b => L (cbase h z C base i) ≤ ℓ b ∧ s b < st L h z C base a i)
            + #(J.filter fun b => st L h z C base a i ≤ s b ∧ s b < ca L h z C base a i) := by
        refine le_trans (Finset.card_le_card fun b hb' => ?_) (Finset.card_union_le _ _)
        rw [mem_filter] at hb'
        rw [mem_union, mem_filter, mem_filter]
        by_cases u1 : s b < st L h z C base a i
        · exact Or.inl ⟨hb'.1, hb'.2.1, u1⟩
        · exact Or.inr ⟨hb'.1, by omega, hb'.2.2⟩
      have e1 := arith_slot A1 A2
      rw [hz] at e1
      rw [show 7 - (h + 1) = 6 - h by omega] at hch
      rw [par, Finset.sum_range_succ, show 7 - (h + 1) = 6 - h by omega]
      omega
    · exact Finset.insert_subset hbJ hS
    · rw [Finset.card_insert_of_notMem, hSc]
      · omega
      · intro hbS; have := (hSe b hbS).1; omega
    · intro b' hb'
      change _ ∧ ca L h z C base a i + cw L h z C base i ≤ _
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact ⟨hi1, hi2⟩
      · have := hSe b' hb'
        exact ⟨by omega, by omega⟩

/-- A tree of height seven whose root has parameter `C0` cannot satisfy `Core`. -/
theorem Core.false (hL : Grow L β) {base : ℕ} (hb : Bd β 7 C0)
    (H : Core J s e ℓ (AS L 7 0 C0 base 0) (ES L 7 0 C0 base 0) (DS L 7 0 C0 base) k q C0
      (L base) (len L 7 0 C0 base)) : False := by
  refine H.descent hL 7 0 C0 base 0 0 0 ∅ hb (fun x _ _ => by simp) (fun x _ _ => by simp) rfl
    le_rfl le_rfl (fun _ => le_rfl) (fun _ x _ => by simp) ?_ (Finset.empty_subset _) rfl (by simp)
  simp

end Mirup.Upper
