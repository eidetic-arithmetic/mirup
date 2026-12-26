import Mathlib

/-!
# Slot trees for the explicit counterexample

A subtree of height `h` (depth `p = 7 - h`) is described by its residue `z`, its parameter `C`,
the number `base` of internal nodes visited before it in postorder, and the left end `a` of its
window. Slot lengths are `L r`, where `r` is the postorder rank of the node and `L` grows fast
enough (`Grow`). A leaf is a window of width one.
-/

open Finset

namespace Mirup.Upper

/-- Bound for the jobs that start in one earlier child: `4 - p + ⌈(r + p + 1) / 6⌉`, `p = 7 - h`. -/
def cb (h r : ℕ) : ℕ := (r + (7 - h) + 6) / 6 + h - 3

/-- Parameter of child `i` of a node of height `h` (the parameter recursion of the appendix). -/
def par (h z C i : ℕ) : ℕ :=
  C + ∑ m ∈ range (i + 1), (if 6 ∣ z + (7 - h) + m then 1 else 0)
    + ∑ m ∈ range i, cb h ((z + m) % 6)

/-- Sum of the parameters of the internal nodes. -/
def kk : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, z, C => C + ∑ i ∈ range (6 * C), kk h ((z + i) % 6) (par (h + 1) z C i)

/-- Number of internal nodes. -/
def nn : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, z, C => 1 + ∑ i ∈ range (6 * C), nn h ((z + i) % 6) (par (h + 1) z C i)

/-- `base` of child `i`. -/
def cbase (h z C base i : ℕ) : ℕ :=
  base + ∑ m ∈ range i, nn h ((z + m) % 6) (par (h + 1) z C m)

/-- Slot length of the root of a subtree. -/
def len (L : ℕ → ℕ) (h z C base : ℕ) : ℕ := L (base + nn h z C - 1)

/-- Window width. -/
def wd (L : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | h + 1, z, C, base => 6 * C * (len L (h + 1) z C base + 1) - 1

/-- Width of child `i`. -/
def cw (L : ℕ → ℕ) (h z C base i : ℕ) : ℕ :=
  wd L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)

/-- Start of slot `i`. -/
def st (L : ℕ → ℕ) (h z C base a i : ℕ) : ℕ := a + i * (len L (h + 1) z C base + 1)

/-- Offset of child `i` in its slot. -/
def off (L : ℕ → ℕ) (h z C base i : ℕ) : ℕ :=
  1 + ∑ m ∈ Ico (i + 1) (6 * C), (cw L h z C base m + 2)

/-- Left end of child `i`. -/
def ca (L : ℕ → ℕ) (h z C base a i : ℕ) : ℕ := st L h z C base a i + off L h z C base i

/-- The slots of a subtree, as pairs (start, length). -/
def sl (L : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Multiset (ℕ × ℕ)
  | 0, _, _, _, _ => 0
  | h + 1, z, C, base, a =>
    (Multiset.range (6 * C)).map (fun i => (st L h z C base a i, len L (h + 1) z C base))
    + ∑ i ∈ range (6 * C),
        sl L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i) (ca L h z C base a i)

/-- The duration labels of a subtree. -/
def du (L : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Multiset ℕ
  | 0, _, _, _ => 0
  | h + 1, z, C, base =>
    Multiset.replicate C (len L (h + 1) z C base)
    + ∑ i ∈ range (6 * C), du L h ((z + i) % 6) (par (h + 1) z C i) (cbase h z C base i)

/-- Growth of the slot lengths; `β` bounds all parameters. -/
structure Grow (L : ℕ → ℕ) (β : ℕ) : Prop where
  zero : 6 * β * 3 + 1 ≤ L 0
  succ : ∀ r, 6 * β * (6 * β * (L r + 1) + 1) + 1 ≤ L (r + 1)

lemma le_par (h z C i : ℕ) : C ≤ par h z C i := by unfold par; omega

lemma cb_le (h r : ℕ) (hr : r < 6) (hh : h ≤ 7) : cb h r ≤ 8 := by
  unfold cb; omega

lemma par_le {h z C i : ℕ} (hh : h ≤ 7) (hi : i < 6 * C) :
    par h z C i ≤ 61 * C := by
  unfold par
  have h1 : ∑ m ∈ range (i + 1), (if 6 ∣ z + (7 - h) + m then 1 else 0) ≤ (i + 1) * 1 := by
    calc _ ≤ ∑ m ∈ range (i + 1), 1 := Finset.sum_le_sum fun m _ => by split_ifs <;> simp
      _ = _ := by simp
  have h2 : ∑ m ∈ range i, cb h ((z + m) % 6) ≤ i * 8 := by
    simpa using Finset.sum_le_card_nsmul (range i) _ 8
      (fun m _ => cb_le h _ (Nat.mod_lt _ (by norm_num)) hh)
  omega

lemma nn_pos (h z C : ℕ) : 0 < nn (h + 1) z C := by unfold nn; omega

/-- Parameters stay below `β`. -/
def Bd (β h C : ℕ) : Prop := 0 < C ∧ h ≤ 7 ∧ C * 61 ^ h ≤ β

lemma Bd.child {β h z C i : ℕ} (hb : Bd β (h + 1) C) (hi : i < 6 * C) :
    Bd β h (par (h + 1) z C i) := by
  obtain ⟨h0, h7, hle⟩ := hb
  refine ⟨h0.trans_le (le_par _ _ _ _), by omega, le_trans ?_ hle⟩
  calc _ ≤ 61 * C * 61 ^ h := Nat.mul_le_mul_right _ (par_le h7 hi)
    _ = C * 61 ^ (h + 1) := by ring

lemma Bd.le {β h C : ℕ} (hb : Bd β h C) : C ≤ β :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hb.2.2

section Geometry

variable {L : ℕ → ℕ} {β : ℕ} (hL : Grow L β)
include hL

lemma Grow.lt_succ (r : ℕ) (hβ : 0 < β) : L r < L (r + 1) := by
  have := hL.succ r
  have h1 : L r + 1 ≤ 6 * β * (L r + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 6 * β * (L r + 1) + 1 ≤ 6 * β * (6 * β * (L r + 1) + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma Grow.strictMono (hβ : 0 < β) : StrictMono L := strictMono_nat_of_lt_succ
  fun r => hL.lt_succ r hβ

lemma Grow.four_le (hβ : 0 < β) (r : ℕ) : 4 ≤ L r := by
  have := (hL.strictMono hβ).monotone (Nat.zero_le r)
  have := hL.zero
  omega

/-- A window is shorter than every later slot. -/
lemma wd_lt {h z C base r : ℕ} (hb : Bd β h C) (hr : base + nn h z C ≤ r) :
    wd L h z C base < L r := by
  have hβ : 0 < β := hb.1.trans_le hb.le
  cases h with
  | zero => have := hL.four_le hβ r; simp only [wd]; omega
  | succ h =>
    have hn := nn_pos h z C
    have h1 : L (base + nn (h + 1) z C - 1 + 1) ≤ L r :=
      (hL.strictMono hβ).monotone (by omega)
    have h2 := hL.succ (base + nn (h + 1) z C - 1)
    simp only [wd, len]
    set x := L (base + nn (h + 1) z C - 1) + 1
    have h3 : 6 * C * x ≤ 6 * β * x := Nat.mul_le_mul_right _ (by have := hb.le; omega)
    have h4 : 6 * β * x + 1 ≤ 6 * β * (6 * β * x + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

omit hL in
lemma cbase_mono (h z C base : ℕ) {i j : ℕ} (hij : i ≤ j) :
    cbase h z C base i ≤ cbase h z C base j := by
  unfold cbase
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (range_subset_range.2 hij)) _

omit hL in
lemma cbase_succ (h z C base i : ℕ) : cbase h z C base (i + 1)
    = cbase h z C base i + nn h ((z + i) % 6) (par (h + 1) z C i) := by
  unfold cbase; rw [Finset.sum_range_succ]; omega

omit hL in
lemma cbase_last (h z C base : ℕ) :
    cbase h z C base (6 * C) + 1 = base + nn (h + 1) z C := by
  unfold cbase; rw [nn]; omega

/-- All offsets fit: `1 + ∑ (w + 2) ≤ L_v`. -/
lemma sum_cw_le {h z C base : ℕ} (hb : Bd β (h + 1) C) :
    1 + ∑ m ∈ range (6 * C), (cw L h z C base m + 2) ≤ len L (h + 1) z C base := by
  have hβ : 0 < β := hb.1.trans_le hb.le
  have hCβ := hb.le
  unfold len
  set r := base + nn (h + 1) z C - 1 with hr
  have hlast := cbase_last h z C base
  cases h with
  | zero =>
    have h1 : ∑ m ∈ range (6 * C), (cw L 0 z C base m + 2) = 6 * C * 3 := by
      simp [cw, wd]
    have := (hL.strictMono hβ).monotone (Nat.zero_le r)
    have := hL.zero
    omega
  | succ h =>
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := by
      refine ⟨r - 1, ?_⟩
      have h0 : cbase (h + 1) z C base 1 ≤ cbase (h + 1) z C base (6 * C) :=
        cbase_mono _ _ _ _ (by have := hb.1; omega)
      rw [cbase_succ] at h0
      have := nn_pos h ((z + 0) % 6) (par (h + 1 + 1) z C 0)
      omega
    have h1 : ∀ m ∈ range (6 * C), cw L (h + 1) z C base m + 2 ≤ 6 * β * (L r' + 1) + 1 := by
      intro m hm
      rw [mem_range] at hm
      have hbm := hb.child (z := z) hm
      have hle : cbase (h + 1) z C base (m + 1) ≤ r := by
        have := cbase_mono (h + 1) z C base (show m + 1 ≤ 6 * C by omega)
        omega
      rw [cbase_succ] at hle
      simp only [cw, wd, len]
      set C' := par (h + 1 + 1) z C m
      set b' := cbase (h + 1) z C base m
      have hn := nn_pos h ((z + m) % 6) C'
      have h3 : L (b' + nn (h + 1) ((z + m) % 6) C' - 1) ≤ L r' :=
        (hL.strictMono hβ).monotone (by omega)
      have h4 : 6 * C' * (L (b' + nn (h + 1) ((z + m) % 6) C' - 1) + 1) ≤ 6 * β * (L r' + 1) :=
        Nat.mul_le_mul (by have := hbm.le; omega) (by omega)
      have h5 : 0 < 6 * C' * (L (b' + nn (h + 1) ((z + m) % 6) C' - 1) + 1) := by
        have := hbm.1; positivity
      omega
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [card_range, smul_eq_mul] at h2
    have h3 : 6 * C * (6 * β * (L r' + 1) + 1) ≤ 6 * β * (6 * β * (L r' + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have := hL.succ r'
    rw [hr']; omega

lemma off_add_le {h z C base i : ℕ} (hb : Bd β (h + 1) C) (hi : i < 6 * C) :
    off L h z C base i + cw L h z C base i + 2 ≤ len L (h + 1) z C base := by
  have h1 := sum_cw_le hL (z := z) (base := base) hb
  have h2 : ∑ m ∈ Ico i (6 * C), (cw L h z C base m + 2)
      ≤ ∑ m ∈ range (6 * C), (cw L h z C base m + 2) :=
    Finset.sum_le_sum_of_subset (fun m hm => by simp at hm ⊢; omega)
  rw [Finset.sum_eq_sum_Ico_succ_bot hi] at h2
  unfold off; omega

omit hL in
lemma off_step {h z C base i : ℕ} (hi : i + 1 < 6 * C) :
    off L h z C base i = off L h z C base (i + 1) + cw L h z C base (i + 1) + 2 := by
  unfold off
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]; omega

omit hL in
lemma st_succ (h z C base a i : ℕ) :
    st L h z C base a (i + 1) = st L h z C base a i + len L (h + 1) z C base + 1 := by
  unfold st; ring

omit hL in
lemma st_mono (h z C base a : ℕ) {i j : ℕ} (hij : i ≤ j) :
    st L h z C base a i ≤ st L h z C base a j := by
  unfold st; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit hL in
lemma st_lt (h z C base a : ℕ) {i j : ℕ} (hij : i < j) :
    st L h z C base a i + len L (h + 1) z C base + 1 ≤ st L h z C base a j := by
  rw [← st_succ]; exact st_mono _ _ _ _ _ hij

omit hL in
lemma st_last (h z C base a : ℕ) (hC : 0 < C) :
    st L h z C base a (6 * C) = a + wd L (h + 1) z C base + 1 := by
  simp only [st, wd]
  have : 0 < 6 * C * (len L (h + 1) z C base + 1) := by positivity
  omega

omit hL in
lemma st_lt_ca (h z C base a i : ℕ) : st L h z C base a i < ca L h z C base a i := by
  unfold ca off; omega

lemma ca_add_lt {h z C base a i : ℕ} (hb : Bd β (h + 1) C) (hi : i < 6 * C) :
    ca L h z C base a i + cw L h z C base i + 1 ≤ st L h z C base a i + len L (h + 1) z C base := by
  have := off_add_le hL (z := z) (base := base) hb hi
  unfold ca; omega

/-- Staggering: an interval of length at least `L_v` inside the window of `v` contains a child
window, and starts strictly before it. -/
lemma stagger {h z C base a s e : ℕ} (hb : Bd β (h + 1) C) (hs : a ≤ s)
    (he : e ≤ a + wd L (h + 1) z C base) (hse : s + len L (h + 1) z C base ≤ e) :
    ∃ i < 6 * C, s < ca L h z C base a i ∧ ca L h z C base a i + cw L h z C base i ≤ e := by
  classical
  have hC := hb.1
  have hex : ∃ i, i < 6 * C ∧ s < ca L h z C base a i := by
    refine ⟨6 * C - 1, by omega, lt_of_le_of_lt ?_ (st_lt_ca (L := L) _ _ _ _ _ _)⟩
    have h1 := st_last (L := L) h z C base a hC
    have h2 := st_succ (L := L) h z C base a (6 * C - 1)
    rw [show 6 * C - 1 + 1 = 6 * C by omega] at h2
    omega
  obtain ⟨hi, hsi⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  set i := Nat.find hex
  refine ⟨i, hi, hsi, ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · have := ca_add_lt hL (z := z) (base := base) (a := a) hb hi
    rw [h0] at this ⊢
    simp only [st, zero_mul, add_zero] at this
    omega
  · obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h1 := hmin m (by omega)
    push Not at h1
    have h2 := h1 (by omega)
    have h3 := off_step (L := L) (z := z) (base := base) (h := h) (C := C) (i := m) (by omega)
    have h4 := st_succ (L := L) h z C base a m
    rw [hm]
    unfold ca at h2 ⊢
    omega

end Geometry

end Mirup.Upper
