import Mathlib

/-!
# Cyclic balancing

Deal `m ℓ` values in nonincreasing order cyclically into `m` groups. Every group receives `ℓ`
values, and its sum lies within `(m-1) c / m` of the average, where `c` bounds the values.
-/

open Finset

namespace Mirup.Deficiency

/-- Sum of group `b` when values `v 0 ≥ v 1 ≥ ⋯` are dealt cyclically into `m` groups. -/
def grp (v : ℕ → ℝ) (m ℓ b : ℕ) : ℝ := ∑ r ∈ range ℓ, v (r * m + b)

lemma sum_grp (v : ℕ → ℝ) (m ℓ : ℕ) :
    ∑ b ∈ range m, grp v m ℓ b = ∑ i ∈ range (m * ℓ), v i := by
  unfold grp
  rw [Finset.sum_comm]
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ring

variable {v : ℕ → ℝ} {m ℓ : ℕ} {c : ℝ}

lemma idx_lt {r b m ℓ : ℕ} (hr : r < ℓ) (hb : b < m) : r * m + b < m * ℓ := by
  calc r * m + b < r * m + m := by omega
    _ = (r + 1) * m := by ring
    _ ≤ ℓ * m := Nat.mul_le_mul_right _ hr
    _ = m * ℓ := by ring

/-- Groups dealt later are lighter. -/
lemma grp_anti (hv : ∀ a b, a ≤ b → b < m * ℓ → v b ≤ v a) {a b : ℕ} (hab : a ≤ b)
    (hb : b < m) : grp v m ℓ b ≤ grp v m ℓ a :=
  Finset.sum_le_sum fun r hr => by
    have := Finset.mem_range.mp hr
    exact hv _ _ (by omega) (by nlinarith)

/-- The first group exceeds any other by at most `c`. -/
lemma grp_first_le (hv : ∀ a b, a ≤ b → b < m * ℓ → v b ≤ v a)
    (hc : ∀ i < m * ℓ, v i ≤ c) (h0 : ∀ i < m * ℓ, 0 ≤ v i) (hc0 : 0 ≤ c) {b : ℕ} (hb : b < m) :
    grp v m ℓ 0 ≤ c + grp v m ℓ b := by
  unfold grp
  rcases ℓ with _ | ℓ
  · simp [hc0]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hm : 0 < m := by omega
    have h1 : v (0 * m + 0) ≤ c := hc _ (by simp; positivity)
    have h2 : ∑ r ∈ range ℓ, v ((r + 1) * m + 0) ≤ ∑ r ∈ range ℓ, v (r * m + b) :=
      Finset.sum_le_sum fun r hr => by
        have := Finset.mem_range.mp hr
        exact hv _ _ (by nlinarith) (by nlinarith)
    have h3 : 0 ≤ v (ℓ * m + b) := h0 _ (by nlinarith)
    linarith

/-- The last group falls short of any other by at most `c`. -/
lemma grp_le_last (hv : ∀ a b, a ≤ b → b < m * ℓ → v b ≤ v a)
    (hc : ∀ i < m * ℓ, v i ≤ c) (h0 : ∀ i < m * ℓ, 0 ≤ v i) (hc0 : 0 ≤ c) {b : ℕ} (hb : b < m) :
    grp v m ℓ b ≤ c + grp v m ℓ (m - 1) := by
  unfold grp
  rcases ℓ with _ | ℓ
  · simp [hc0]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : v (0 * m + b) ≤ c := hc _ (by nlinarith)
    have h2 : ∑ r ∈ range ℓ, v ((r + 1) * m + b) ≤ ∑ r ∈ range ℓ, v (r * m + (m - 1)) :=
      Finset.sum_le_sum fun r hr => by
        have := Finset.mem_range.mp hr
        exact hv _ _ (by
          have : r * m + (m - 1) + 1 = (r + 1) * m := by
            have : 1 ≤ m := by omega
            rw [Nat.add_mul, one_mul]; omega
          omega) (by nlinarith)
    have h3 : 0 ≤ v (ℓ * m + (m - 1)) := h0 _ (by
      have : ℓ * m + (m - 1) < (ℓ + 1) * m := by rw [Nat.add_mul, one_mul]; omega
      calc ℓ * m + (m - 1) < (ℓ + 1) * m := this
        _ = m * (ℓ + 1) := by ring)
    linarith

/-- **Cyclic balancing, upper bound.** -/
theorem grp_upper (hv : ∀ a b, a ≤ b → b < m * ℓ → v b ≤ v a)
    (hc : ∀ i < m * ℓ, v i ≤ c) (h0 : ∀ i < m * ℓ, 0 ≤ v i) (hc0 : 0 ≤ c) {b : ℕ} (hb : b < m) :
    m * grp v m ℓ b ≤ ∑ i ∈ range (m * ℓ), v i + (m - 1) * c := by
  have hm : 0 < m := by omega
  rw [← sum_grp]
  have hb0 : grp v m ℓ b ≤ grp v m ℓ 0 := grp_anti hv (Nat.zero_le _) hb
  have key : ∀ b' ∈ (range m).erase 0, grp v m ℓ 0 ≤ c + grp v m ℓ b' := fun b' hb' =>
    grp_first_le hv hc h0 hc0 (Finset.mem_range.mp (Finset.mem_of_mem_erase hb'))
  have hs := Finset.sum_le_sum key
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_range.mpr hm), Finset.card_range, nsmul_eq_mul, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range, nsmul_eq_mul] at hs
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hs
  nlinarith

/-- **Cyclic balancing, lower bound.** -/
theorem grp_lower (hv : ∀ a b, a ≤ b → b < m * ℓ → v b ≤ v a)
    (hc : ∀ i < m * ℓ, v i ≤ c) (h0 : ∀ i < m * ℓ, 0 ≤ v i) (hc0 : 0 ≤ c) {b : ℕ} (hb : b < m) :
    ∑ i ∈ range (m * ℓ), v i - (m - 1) * c ≤ m * grp v m ℓ b := by
  have hm : 0 < m := by omega
  rw [← sum_grp]
  have hb0 : grp v m ℓ (m - 1) ≤ grp v m ℓ b := grp_anti hv (by omega) (by omega)
  have key : ∀ b' ∈ (range m).erase (m - 1), grp v m ℓ b' ≤ c + grp v m ℓ (m - 1) :=
    fun b' hb' => grp_le_last hv hc h0 hc0 (Finset.mem_range.mp (Finset.mem_of_mem_erase hb'))
  have hs := Finset.sum_le_sum key
  have hmem : m - 1 ∈ range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range,
    nsmul_eq_mul, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range,
    nsmul_eq_mul] at hs
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hs
  nlinarith

/-! ## Dealing a finite set -/

/-- **Cyclic balancing, set form.** A set of `m ℓ` elements with values in `[0, c]` splits into `m`
groups of `ℓ` elements whose sums all lie in `[(V - (m-1)c)/m, (V + (m-1)c)/m]`. -/
theorem deal {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) (hm : 0 < m)
    (hS : #S = m * ℓ) (hc0 : 0 ≤ c) (hc : ∀ a ∈ S, f a ≤ c) (h0 : ∀ a ∈ S, 0 ≤ f a) :
    ∃ g : α → ℕ, (∀ a ∈ S, g a < m) ∧
      ∀ b < m, #(S.filter fun a => g a = b) = ℓ ∧
        m * ∑ a ∈ S.filter (fun a => g a = b), f a ≤ ∑ a ∈ S, f a + (m - 1) * c ∧
        ∑ a ∈ S, f a - (m - 1) * c ≤ m * ∑ a ∈ S.filter (fun a => g a = b), f a := by
  classical
  -- enumerate `S` in nonincreasing order of `f`
  set N := m * ℓ
  let e0 : Fin N ≃ S := (S.equivFin.trans (finCongr hS)).symm
  let h : Fin N → ℝ := fun i => -f (e0 i)
  let π := Tuple.sort h
  have hmono : Monotone (h ∘ π) := Tuple.monotone_sort h
  let e : Fin N → α := fun i => (e0 (π i)).1
  have he : Function.Injective e := fun a b hab =>
    π.injective (e0.injective (Subtype.ext hab))
  have heS : ∀ i, e i ∈ S := fun i => (e0 (π i)).2
  have hsurj : ∀ a ∈ S, ∃ i, e i = a := fun a ha =>
    ⟨π.symm (e0.symm ⟨a, ha⟩), by simp [e]⟩
  let v : ℕ → ℝ := fun i => if hi : i < N then f (e ⟨i, hi⟩) else 0
  have hv : ∀ a b, a ≤ b → b < N → v b ≤ v a := by
    intro a b hab hb
    simp only [v, dif_pos hb, dif_pos (lt_of_le_of_lt hab hb)]
    have := hmono (show (⟨a, lt_of_le_of_lt hab hb⟩ : Fin N) ≤ ⟨b, hb⟩ from hab)
    simp only [Function.comp, h] at this
    linarith
  have hvc : ∀ i < N, v i ≤ c := fun i hi => by simp only [v, dif_pos hi]; exact hc _ (heS _)
  have hv0 : ∀ i < N, 0 ≤ v i := fun i hi => by simp only [v, dif_pos hi]; exact h0 _ (heS _)
  -- the index of an element
  let idx : α → ℕ := fun a => if ha : a ∈ S then ((hsurj a ha).choose : ℕ) else 0
  have hidx : ∀ i : Fin N, idx (e i) = i := by
    intro i
    simp only [idx, dif_pos (heS i)]
    exact congrArg Fin.val (he (hsurj _ (heS i)).choose_spec)
  refine ⟨fun a => idx a % m, fun a _ => Nat.mod_lt _ hm, fun b hb => ?_⟩
  -- the group `b` is the image of `r ↦ r m + b`
  have himg : S.filter (fun a => idx a % m = b) =
      (range ℓ).attach.image fun r => e ⟨r.1 * m + b, idx_lt (Finset.mem_range.mp r.2) hb⟩ := by
    ext a
    simp only [mem_filter, mem_image, mem_attach, true_and, Subtype.exists, mem_range]
    constructor
    · rintro ⟨ha, hab⟩
      obtain ⟨i, rfl⟩ := hsurj a ha
      rw [hidx] at hab
      refine ⟨(i : ℕ) / m, ?_, ?_⟩
      · have := i.2; exact Nat.div_lt_of_lt_mul (by simpa [N, mul_comm] using this)
      · congr 1; ext; simp only; rw [← hab]; exact (Nat.div_add_mod' _ _)
    · rintro ⟨r, hr, rfl⟩
      refine ⟨heS _, ?_⟩
      rw [hidx]; simp only
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  have hinj : ∀ r ∈ (range ℓ).attach, ∀ r' ∈ (range ℓ).attach,
      e ⟨r.1 * m + b, idx_lt (Finset.mem_range.mp r.2) hb⟩ =
        e ⟨r'.1 * m + b, idx_lt (Finset.mem_range.mp r'.2) hb⟩ → r = r' := by
    intro r _ r' _ hrr
    have := congrArg Fin.val (he hrr)
    simp only at this
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hm (by omega))
  have hsum : ∑ a ∈ S.filter (fun a => idx a % m = b), f a = grp v m ℓ b := by
    rw [himg, Finset.sum_image hinj, grp, ← Finset.sum_attach (range ℓ)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : r.1 * m + b < N := idx_lt (Finset.mem_range.mp r.2) hb
    simp only [v, dif_pos this]
  have htot : ∑ a ∈ S, f a = ∑ i ∈ range N, v i := by
    have : S = univ.image e := by
      ext a; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ha => hsurj a ha, fun ⟨i, hi⟩ => hi ▸ heS i⟩
    rw [this, Finset.sum_image fun a _ b _ hab => he hab, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, dif_pos i.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [himg, Finset.card_image_of_injOn (fun r hr r' hr' h => hinj r hr r' hr' h)]
    simp
  · rw [hsum, htot]; exact grp_upper hv hvc hv0 hc0 hb
  · rw [hsum, htot]; exact grp_lower hv hvc hv0 hc0 hb

end Mirup.Deficiency
