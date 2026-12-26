import Mirup.Basic

/-!
# The encoding by weights up to fifteen
-/

open Finset

namespace Mirup.Upper

/-- Labels: a tree and an index. -/
abbrev Lab (k : Fin 3 → ℕ) := Σ j, Fin (k j)

/-- Items: durations, starts, ends. -/
abbrev Item (k : Fin 3 → ℕ) := Lab k ⊕ (Lab k ⊕ Lab k)

variable {k : Fin 3 → ℕ}

abbrev dur (l : Lab k) : Item k := Sum.inl l
abbrev sta (l : Lab k) : Item k := Sum.inr (Sum.inl l)
abbrev fin (l : Lab k) : Item k := Sum.inr (Sum.inr l)

/-- Weight. -/
def wt : Item k → ℕ
  | Sum.inl _ => 8
  | Sum.inr (Sum.inl l) => l.1 + 1
  | Sum.inr (Sum.inr l) => 6 - l.1

/-- Offset. -/
def ofs : Item k → ℤ
  | Sum.inl _ => -2
  | Sum.inr _ => 1

/-- Coordinate. -/
def crd (dv sv ev : Lab k → ℕ) : Item k → ℤ
  | Sum.inl l => dv l
  | Sum.inr (Sum.inl l) => sv l
  | Sum.inr (Sum.inr l) => - (ev l : ℤ)

/-- Item size. -/
noncomputable def size (dv sv ev : Lab k → ℕ) (M : ℕ) (x : Item k) : ℝ :=
  (wt x + (ofs x + crd dv sv ev x / (100 * (M + 1))) / 100) / 15

section

variable (dv sv ev : Lab k → ℕ) (M : ℕ)

lemma wt_pos (x : Item k) : 1 ≤ wt x := by
  rcases x with l | l | l <;> simp only [wt] <;> omega

lemma sum_size (P : Multiset (Item k)) : (P.map (size dv sv ev M)).sum
    = ((P.map wt).sum + (((P.map ofs).sum : ℤ)
        + ((P.map (crd dv sv ev)).sum : ℤ) / (100 * (M + 1))) / 100) / 15 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons x P ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, size]
    push_cast; ring

lemma ofs_bound (P : Multiset (Item k)) :
    -((P.map wt).sum : ℤ) ≤ (P.map ofs).sum ∧ (P.map ofs).sum ≤ (P.map wt).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons x P ih =>
    have := wt_pos x
    have h : -(wt x : ℤ) ≤ ofs x ∧ ofs x ≤ wt x := by
      rcases x with l | l | l <;> simp only [wt, ofs] at * <;> omega
    simp only [Multiset.map_cons, Multiset.sum_cons]
    push_cast at *; omega

variable (hd : ∀ l, dv l ≤ M) (hs : ∀ l, sv l ≤ M) (he : ∀ l, ev l ≤ M)
include hd hs he

lemma crd_bound (P : Multiset (Item k)) :
    |((P.map (crd dv sv ev)).sum : ℤ)| ≤ M * (P.map wt).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons x P ih =>
    have h1 : |crd dv sv ev x| ≤ M := by
      rcases x with l | l | l <;> simp only [crd, abs_neg, Nat.abs_cast]
      · exact_mod_cast hd l
      · exact_mod_cast hs l
      · exact_mod_cast he l
    have h2 : (M : ℤ) * 1 ≤ M * wt x :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast wt_pos x) (by positivity)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    push_cast at *
    calc _ ≤ |crd dv sv ev x| + |(P.map (crd dv sv ev)).sum| := abs_add_le _ _
      _ ≤ _ := by nlinarith

/-- The scaled coordinate part is at most a hundredth of the weight. -/
lemma crd_scaled (P : Multiset (Item k)) :
    |((P.map (crd dv sv ev)).sum : ℝ) / (100 * (M + 1))| ≤ (P.map wt).sum / 100 := by
  have h := crd_bound dv sv ev M hd hs he P
  have h' : |((P.map (crd dv sv ev)).sum : ℝ)| ≤ M * (P.map wt).sum := by
    have := (Int.cast_le (R := ℝ)).2 h
    rwa [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
  have hM : (0 : ℝ) < 100 * (M + 1) := by positivity
  rw [abs_div, abs_of_pos hM, div_le_div_iff₀ hM (by norm_num)]
  have : (0 : ℝ) ≤ (P.map wt).sum := by positivity
  nlinarith

/-- Fitting bins weigh at most fifteen. -/
lemma wt_le_of_fits (P : Multiset (Item k)) (h : (P.map (size dv sv ev M)).sum ≤ 1) :
    (P.map wt).sum ≤ 15 := by
  rw [sum_size, div_le_one (by norm_num)] at h
  have h1 := (abs_le.1 (crd_scaled dv sv ev M hd hs he P)).1
  have h2 : -((P.map wt).sum : ℝ) ≤ ((P.map ofs).sum : ℤ) := by exact_mod_cast (ofs_bound P).1
  by_contra h3
  have h4 : (16 : ℝ) ≤ (P.map wt).sum := by exact_mod_cast (not_le.1 h3)
  linarith

/-- Weight at most fourteen fits. -/
lemma fits_of_wt_le (P : Multiset (Item k)) (h : (P.map wt).sum ≤ 14) :
    (P.map (size dv sv ev M)).sum ≤ 1 := by
  rw [sum_size, div_le_one (by norm_num)]
  have h1 := (abs_le.1 (crd_scaled dv sv ev M hd hs he P)).2
  have h2 : (((P.map ofs).sum : ℤ) : ℝ) ≤ (P.map wt).sum := by
    have := (Int.cast_le (R := ℝ)).2 (ofs_bound P).2
    rwa [Int.cast_natCast] at this
  have h4 : ((P.map wt).sum : ℝ) ≤ 14 := by exact_mod_cast h
  linarith

/-- Sizes lie in `(0, 1]`. -/
lemma size_pos (x : Item k) : 0 < size dv sv ev M x := by
  have h1 := (abs_le.1 (crd_scaled dv sv ev M hd hs he {x})).1
  have h2 : -((({x} : Multiset (Item k)).map wt).sum : ℝ) ≤ ((({x} : Multiset _).map ofs).sum : ℤ) := by
    exact_mod_cast (ofs_bound {x}).1
  have h3 : (1 : ℝ) ≤ wt x := by exact_mod_cast wt_pos x
  simp only [Multiset.map_singleton, Multiset.sum_singleton] at h1 h2
  unfold size
  have : (0 : ℝ) < wt x + (ofs x + crd dv sv ev x / (100 * (M + 1))) / 100 := by linarith
  positivity

lemma size_le_one (x : Item k) : size dv sv ev M x ≤ 1 := by
  have := fits_of_wt_le dv sv ev M hd hs he {x} (by
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rcases x with l | l | l <;> simp only [wt] <;> omega)
  simpa using this

omit hd hs he in
/-- Items with total weight seven and at most two members, without durations. -/
lemma pair_of_seven (Q : Multiset (Item k)) (hw : (Q.map wt).sum = 7) (hc : Q.card ≤ 2) :
    ∃ s e : Lab k, s.1 = e.1 ∧ Q = {sta s, fin e} := by
  obtain h | h | h : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
  · rw [Multiset.card_eq_zero.1 h] at hw; simp at hw
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at hw
    rcases x with l | l | l <;> simp only [wt] at hw <;> omega
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at hw
    rcases x with l | l | l <;> rcases y with m | m | m <;> simp only [wt] at hw
    all_goals first
      | omega
      | exact ⟨l, m, Fin.ext (by omega), rfl⟩
      | exact ⟨m, l, Fin.ext (by omega), Multiset.pair_comm _ _⟩

/-- **Bins of weight fifteen are jobs.** -/
lemma job_of_fits (P : Multiset (Item k)) (h : (P.map (size dv sv ev M)).sum ≤ 1)
    (hw : (P.map wt).sum = 15) :
    ∃ d s e : Lab k, s.1 = e.1 ∧ P = {dur d, sta s, fin e} ∧ sv s + dv d ≤ ev e := by
  rw [sum_size, div_le_one (by norm_num), hw] at h
  have h1 := (abs_le.1 (crd_scaled dv sv ev M hd hs he P)).1
  rw [hw] at h1
  simp only [Nat.cast_ofNat] at h h1
  have h2 : (P.map ofs).sum ≤ 0 := by
    by_contra h3
    have h4 : (1 : ℝ) ≤ ((P.map ofs).sum : ℤ) := by exact_mod_cast (not_le.1 h3)
    linarith
  -- there is a duration
  have h3 : ∃ d : Lab k, dur d ∈ P := by
    by_contra hno
    push Not at hno
    have key : ∀ Q : Multiset (Item k), (∀ d : Lab k, dur d ∉ Q) → (Q.map ofs).sum = Q.card := by
      intro Q
      induction Q using Multiset.induction_on with
      | empty => simp
      | cons x Q ih =>
        intro hQ
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        rw [ih fun d hdQ => hQ d (Multiset.mem_cons_of_mem hdQ)]
        rcases x with l | l
        · exact absurd (Multiset.mem_cons_self _ _) (hQ l)
        · simp only [ofs]; push_cast; ring
    have h4 := key P hno
    have h5 : P.card = 0 := by omega
    rw [Multiset.card_eq_zero.1 h5] at hw
    simp at hw
  obtain ⟨d, hdP⟩ := h3
  obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hdP
  have hQw : (Q.map wt).sum = 7 := by
    simp only [Multiset.map_cons, Multiset.sum_cons, wt] at hw; omega
  have hQd : ∀ R : Multiset (Item k), (R.map wt).sum ≤ 7 → (R.map ofs).sum = R.card := by
    intro R
    induction R using Multiset.induction_on with
    | empty => simp
    | cons x R ih =>
      intro hR
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hR ⊢
      rw [ih (by omega)]
      rcases x with l | l
      · simp only [wt] at hR; omega
      · simp only [ofs]; push_cast; ring
  have hQo := hQd Q hQw.le
  simp only [Multiset.map_cons, Multiset.sum_cons, ofs] at h2
  obtain ⟨s, e, hse, rfl⟩ := pair_of_seven Q hQw (by omega)
  refine ⟨d, s, e, hse, rfl, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, ofs, crd] at h
  push_cast at h
  have hM : (0 : ℝ) < 100 * (M + 1) := by positivity
  have h6 : ((dv d : ℝ) + (sv s + -(ev e : ℝ))) / (100 * (M + 1)) ≤ 0 := by linarith
  have h7 : (dv d : ℝ) + (sv s + -(ev e : ℝ)) ≤ 0 := by
    by_contra h8
    exact absurd h6 (not_le.2 (div_pos (not_le.1 h8) hM))
  have h8 : (sv s : ℝ) + dv d ≤ ev e := by linarith
  exact_mod_cast h8

omit hd hs he in
/-- A job fits. -/
lemma fits_of_job {d s e : Lab k} (hse : s.1 = e.1) (h : sv s + dv d ≤ ev e) :
    ((({dur d, sta s, fin e} : Multiset (Item k)).map (size dv sv ev M)).sum) ≤ 1 := by
  rw [sum_size, div_le_one (by norm_num)]
  have hw : ((({dur d, sta s, fin e} : Multiset (Item k)).map wt).sum) = 15 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, wt, hse]
    omega
  rw [hw]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, ofs, crd]
  have h8 : (sv s : ℝ) + dv d ≤ ev e := by exact_mod_cast h
  have h6 : ((dv d : ℝ) + (sv s + -(ev e : ℝ))) / (100 * (M + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  push_cast
  linarith

end

/-- Total weight. -/
lemma sum_wt : ∑ x : Item k, wt x = 15 * ∑ j, k j := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 15), Finset.sum_const,
    Finset.card_univ, Fintype.card_sigma]
  · simp [mul_comm]
  · intro l _; simp only [wt]; omega

end Mirup.Upper
