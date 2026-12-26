import Mirup.Seven.Sound

/-!
# Soundness of the ceiling-seven tree walk
-/

namespace Mirup.Seven

open Mirup.Cert List

variable {k N : ℕ} {s : ℕ → ℝ}

lemma linLeaf_ok {st : St7} {n : ℕ} {pre : Bool} {dummy : ℕ} {d : Strm} {count : Int}
    {pos q : ℕ} (h : linLeaf k st n pre dummy d count pos = some q) :
    ∃ pairs, linOK7 k st n pre dummy pairs = true := by
  unfold linLeaf at h
  split_ifs at h with h0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨pairs, p1⟩, _, h⟩ := h
  split_ifs at h with h1
  exact ⟨pairs, h1⟩

lemma rdNats_len {d : Strm} : ∀ (c pos : ℕ) {l : List ℕ} {q : ℕ}, rdNats d c pos = some (l, q) →
    l.length = c
  | 0, pos, l, q, h => by simp [rdNats] at h; simp [← h.1]
  | c + 1, pos, l, q, h => by
    simp only [rdNats, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, p1⟩, _, h⟩ := h
    split_ifs at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨rest, p2⟩, hr, h⟩ := h
    simp at h; rw [← h.1]; simp [rdNats_len c p1 hr]

lemma rdPattern_ok {n : ℕ} {d : Strm} {pos : ℕ} {a : List ℕ} {q : ℕ}
    (h : rdPattern n d pos = some (a, q)) : (∀ x ∈ a, x ≤ n) ∧ a.Pairwise (· ≤ ·) := by
  simp only [rdPattern, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨len, p1⟩, _, h⟩ := h
  split_ifs at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨a', p2⟩, _, h⟩ := h
  split_ifs at h with h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  exact ⟨fun x hx => by simpa using h2.1 x hx, h2.2⟩

/-- Context extension by a fitting pattern. -/
lemma R7.addYes {st : St7} {n : ℕ} (R : R7 k N s st n) {a : List ℕ} (ha : ∀ x ∈ a, x ≤ n)
    (hf : lsum s a ≤ 1) : R7 k N s { st with yes := st.yes ++ [a] } n :=
  { R with
    yt := fun b hb => by rcases mem_append.mp hb with hb | hb
                         · exact R.yt b hb
                         · simp at hb; subst hb; exact hf
    yl := fun b hb x hx => by rcases mem_append.mp hb with hb | hb
                              · exact R.yl b hb x hx
                              · simp at hb; subst hb; exact ha x hx }

lemma R7.addNo {st : St7} {n : ℕ} (R : R7 k N s st n) {a : List ℕ} (ha : ∀ x ∈ a, x ≤ n)
    (hf : 1 < lsum s a) : R7 k N s { st with no := st.no ++ [a] } n :=
  { R with
    nt := fun b hb => by rcases mem_append.mp hb with hb | hb
                         · exact R.nt b hb
                         · simp at hb; subst hb; exact hf
    nl := fun b hb x hx => by rcases mem_append.mp hb with hb | hb
                              · exact R.nl b hb x hx
                              · simp at hb; subst hb; exact ha x hx }

lemma cells_ok {d : Strm} {st : St7} {n : ℕ} : ∀ (c pos : ℕ) (acc : List (List ℕ))
    {cs : List (List ℕ)} {q : ℕ}, check7.cells k d st n c pos acc = some (cs, q) →
    ∃ cl, cs = acc ++ cl ∧ cl.length = c ∧ ∀ a ∈ cl, (∀ x ∈ a, x ≤ n) ∧
      ∃ pairs, linOK7 k { st with no := st.no ++ [a] } n false 0 pairs = true
  | 0, pos, acc, cs, q, h => by
    simp [check7.cells] at h; exact ⟨[], by simp [h.1], rfl, by simp⟩
  | c + 1, pos, acc, cs, q, h => by
    simp only [check7.cells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, q1⟩, hpat, ⟨⟨cnt, q2⟩, _, ⟨q3, hlin, h⟩⟩⟩ := h
    obtain ⟨cl, hcs, hlen, hall⟩ := cells_ok c q3 (acc ++ [a]) h
    refine ⟨a :: cl, by simp [hcs], by simp [hlen], fun b hb => ?_⟩
    rcases mem_cons.mp hb with rfl | hb
    · exact ⟨(rdPattern_ok hpat).1, linLeaf_ok hlin⟩
    · exact hall b hb

/-- Proofs after a rejection with exactly `dd` further items. -/
theorem check7_sound (H : Hyp k N s) (d : Strm) : ∀ (fuel : ℕ) (st : St7) (dd pos q : ℕ),
    check7 k d fuel st dd pos = some q → R7 k N s st (st.r + dd) → N = st.r + dd + 1 →
    Packed k N s
  | 0, _, _, _, _, h, _, _ => by simp [check7] at h
  | fuel + 1, st, dd, pos, q, h, R, hN => by
    have hvol : VolFact k s (st.r + dd) 0 := volFact_of_tail H R.nN (by omega)
    simp only [check7, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, p1⟩, _, h⟩ := h
    split_ifs at h with h1 h2 h3 h4
    · obtain ⟨pairs, hp⟩ := linLeaf_ok h
      exact (lin7_rej_sound H R hvol hp).elim
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨w, p2⟩, _, h⟩ := h
      split_ifs at h with h5
      exact (price7_sound H R h5).elim
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, p2⟩, hpat, ⟨p3, h1', h2'⟩⟩ := h
      have ha := (rdPattern_ok hpat).1
      by_cases hfit : lsum s a ≤ 1
      · exact check7_sound H d fuel _ dd p2 p3 h1' (R.addYes ha hfit) hN
      · exact check7_sound H d fuel _ dd p3 q h2' (R.addNo ha (not_le.mp hfit)) hN
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨cs, p2⟩, hcells, h⟩ := h
      split_ifs at h with h6
      obtain ⟨cl, hcs, hlen, hall⟩ := cells_ok (k + 1) p1 [] hcells
      simp only [nil_append] at hcs; rw [hcs] at h6
      have hperm : cl.flatten.Perm (range N) := by
        rw [hN]; rw [beq_iff_eq] at h6; rw [← h6]; exact (List.mergeSort_perm _ _).symm
      refine ⟨cl, hperm, fun a ha => ?_, by omega⟩
      obtain ⟨hal, pairs, hp⟩ := hall a ha
      by_contra hnf
      exact lin7_rej_sound H (R.addNo hal (not_le.mp hnf)) hvol hp

lemma tails_ok {st : St7} {d : Strm} : ∀ (c i pos : ℕ) {q : ℕ},
    reject7.tails k st d c i pos = some q →
    ∀ t, i ≤ t → t < i + c → ∃ pos1 q1, check7 k d 100000 st t pos1 = some q1
  | 0, i, pos, q, h, t, h1, h2 => by omega
  | c + 1, i, pos, q, h, t, h1, h2 => by
    simp only [reject7.tails, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q', hc, h⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨pos, q', hc⟩
    · exact tails_ok c (i + 1) q' h t (by omega) (by omega)

/-- A separate rejection record. -/
theorem reject7_sound (H : Hyp k N s) {rest : Std.HashMap String Strm} {st : St7}
    (h : reject7 k rest st = true) (R : R7 k N s st st.r) : Packed k N s := by
  unfold reject7 at h
  split at h
  · simp at h
  · rename_i d hd
    rw [Option.isSome_iff_exists] at h
    obtain ⟨_, h⟩ := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, p1⟩, _, h⟩ := h
    split_ifs at h with h1 h2
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨w, p2⟩, _, h⟩ := h
      split_ifs at h with h3
      simp only [Bool.and_eq_true] at h3
      exact (price7_sound H R h3.1).elim
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, p2⟩, _, h⟩ := h
      split_ifs at h with h4
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p3, htails, ⟨⟨cnt, p4⟩, _, ⟨p5, hlin, _⟩⟩⟩ := h
      set T := N - (st.r + 1)
      by_cases hT : T < a.toNat
      · obtain ⟨pos1, q1, hc⟩ := tails_ok a.toNat 0 p2 htails T (Nat.zero_le _) (by omega)
        refine check7_sound H d 100000 st T pos1 q1 hc ?_ (by have := R.nN; omega)
        exact { R with rn := by omega, nN := by have := R.nN; omega,
                       yl := fun b hb x hx => by have := R.yl b hb x hx; omega,
                       nl := fun b hb x hx => by have := R.nl b hb x hx; omega }
      · obtain ⟨pairs, hp⟩ := linLeaf_ok hlin
        exact (lin7_rej_sound H R (volFact_of_tail H R.nN (by omega)) hp).elim

/-! ### Prefix states -/

lemma foldl_no_ok (st : St7) (j : ℕ) (Q : List ℕ → Prop)
    (hstep : ∀ h < j, (st.bins.getD h []).length < k - 1 → Q (st.bins.getD h [] ++ [st.r])) :
    ∀ (l : List ℕ) (no : List (List ℕ)), (∀ h ∈ l, h < j) → (∀ f ∈ no, Q f) →
      ∀ f ∈ l.foldl (fun no h =>
        let a := st.bins.getD h []
        if a.length < k - 1 then
          no.filter (fun f => !(f.length == a.length + 1 && a.isPrefixOf f)) ++ [a ++ [st.r]]
        else no) no, Q f
  | [], no, _, hno => by simpa using hno
  | h :: l, no, hl, hno => by
    rw [List.foldl_cons]
    refine foldl_no_ok st j Q hstep l _ (fun x hx => hl x (by simp [hx])) ?_
    dsimp only
    split_ifs with hlen
    · intro f hf
      rcases mem_append.mp hf with hf | hf
      · exact hno f (List.mem_filter.mp hf).1
      · simp at hf; subst hf; exact hstep h (hl h (by simp)) hlen
    · exact hno

lemma getD_eq_getElem' {b : List (List ℕ)} {j : ℕ} (hj : j < b.length) : b.getD j [] = b[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem place_sound (H : Hyp k N s) {st : St7} (S : S7 k N s st) (hr : st.r < N) {j : ℕ}
    (hj : j < k + 1) (hjb : j ≤ st.bins.length)
    (hfitj : ∀ hjl : j < st.bins.length, lsum s st.bins[j] + s st.r ≤ 1)
    (hprev : ∀ h < j, (st.bins.getD h []).length < k - 1 →
      1 < lsum s (st.bins.getD h []) + s st.r) : S7 k N s (place k st j) := by
  unfold place
  dsimp only
  have hle1 := H.le1 st.r hr
  constructor
  · simp only; omega
  · simp only
    split_ifs with hje
    · rw [range_succ]; simpa using S.perm.append_right [st.r]
    · have hjl : j < st.bins.length := by omega
      rw [getD_eq_getElem' hjl, range_succ]
      exact (flatten_set_perm st.r st.bins j hjl).trans (S.perm.append_right _)
  · simp only
    split_ifs with hje
    · intro a ha; rcases mem_append.mp ha with ha | ha
      · exact S.fit a ha
      · simp at ha; subst ha; simpa using hle1
    · have hjl : j < st.bins.length := by omega
      intro a ha; rcases mem_or_eq_of_mem_set ha with ha | rfl
      · exact S.fit a ha
      · rw [getD_eq_getElem' hjl]; simpa using hfitj hjl
  · simp only
    split_ifs with hje
    · simp; omega
    · simpa using S.len
  · exact S.yt
  · simp only
    refine foldl_no_ok st j (fun f => 1 < lsum s f) (fun h hh hlen => by simpa using hprev h hh hlen)
      _ _ (fun h hh => by simpa using hh) S.nt
  · intro a ha x hx; have := S.yl a ha x hx; simp only; omega
  · simp only
    refine foldl_no_ok st j (fun f => ∀ x ∈ f, x < st.r + 1) (fun h hh hlen x hx => ?_) _ _
      (fun h hh => by simpa using hh) (fun f hf x hx => by have := S.nl f hf x hx; omega)
    simp at hx; rcases hx with hx | rfl
    · have hhl : h < st.bins.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      have := mem_labels S.perm (mem_getD hhl) hx; omega
    · omega

lemma kids_ok {pref rest : Std.HashMap String Strm} {fuel : ℕ} {st : St7} {d : Strm} :
    ∀ (c j pos : ℕ) {q : ℕ}, visit7.kids k pref rest fuel st d c j pos = some q →
    ∀ j', j ≤ j' → j' < j + c → j' < k + 1 → j' ≤ st.bins.length →
      ¬ (j' < st.bins.length ∧ (st.bins.getD j' []).length = k - 1) →
      ∃ d' pos' q', visit7 k pref rest fuel (place k st j') d' pos' = some q'
  | 0, j, pos, q, h, j', h1, h2, _, _, _ => by omega
  | c + 1, j, pos, q, h, j', h1, h2, h3, h4, h5 => by
    rw [visit7.kids] at h
    have hcond : (j < k + 1 && decide (j ≤ st.bins.length)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hcond] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hnf : ¬ ((decide (j < st.bins.length) && decide ((st.bins.getD j []).length = k - 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h5
      rw [if_neg hnf] at h
      dsimp only at h
      split_ifs at h with h12
      · split at h
        · rename_i z hz
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨e, he, _⟩ := h
          exact ⟨z, 0, e, he⟩
        · simp at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨q', hq', _⟩ := h
        exact ⟨d, pos, q', hq'⟩
    · split_ifs at h with hfull
      · exact kids_ok c (j + 1) pos h j' (by omega) (by omega) h3 h4 h5
      · dsimp only at h
        split_ifs at h with h12
        · split at h
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨e, _, h⟩ := h
            split_ifs at h
            exact kids_ok c (j + 1) pos h j' (by omega) (by omega) h3 h4 h5
          · simp at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨q', _, h⟩ := h
          exact kids_ok c (j + 1) q' h j' (by omega) (by omega) h3 h4 h5

theorem visit7_sound (H : Hyp k N s) (hstrict : lsum s (range N) < k)
    {pref rest : Std.HashMap String Strm} : ∀ (fuel : ℕ) (st : St7) (d : Strm) (pos q : ℕ),
    visit7 k pref rest fuel st d pos = some q → S7 k N s st → Packed k N s
  | 0, _, _, _, _, h, _ => by simp [visit7] at h
  | fuel + 1, st, d, pos, q, h, S => by
    have hdone : st.r = N → Packed k N s := fun hrN => ⟨st.bins, hrN ▸ S.perm, S.fit, S.len⟩
    rw [visit7.eq_2] at h
    by_cases hkl : st.r = k * (k - 1)
    · exact hdone (by have := H.card; have := S.le; omega)
    rw [if_neg hkl] at h
    rcases Nat.lt_or_ge st.r N with hr | hr
    swap
    · exact hdone (by have := S.le; omega)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, p1⟩, _, h⟩ := h
    dsimp only at h
    by_cases htag : tag ≠ 0
    · rw [if_pos htag] at h
      obtain ⟨pairs, hp⟩ := linLeaf_ok h
      exact lin7_pre_sound H hstrict S hp
    rw [if_neg htag] at h
    try dsimp only at h
    -- extract the join point
    have hj : ∃ p2, (st.bins.length = k + 1 →
          (∃ pairs, linOK7 k st st.r false 0 pairs = true) ∨ reject7 k rest st = true) ∧
        visit7.kids k pref rest fuel st d (k + 2) 0 p2 = some q := by
      by_cases hlen : st.bins.length = k + 1
      · rw [if_pos hlen] at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨t2, q1⟩, _, h⟩ := h
        dsimp only at h
        by_cases ht2 : t2 ≠ 0
        · rw [if_pos ht2] at h
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨p2, hl, hk⟩ := h
          exact ⟨p2, fun _ => Or.inl (linLeaf_ok hl), hk⟩
        · rw [if_neg ht2] at h
          by_cases hrj : reject7 k rest st = true
          · rw [if_pos hrj] at h
            simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at h
            exact ⟨q1, fun _ => Or.inr hrj, h⟩
          · rw [if_neg hrj] at h; simp at h
      · rw [if_neg hlen] at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          exists_eq_left'] at h
        exact ⟨p1, fun h' => absurd h' hlen, h⟩
    obtain ⟨p2, hrj, hk⟩ := hj
    have hrec : ∀ j, j < k + 1 → j ≤ st.bins.length →
        ¬ (j < st.bins.length ∧ (st.bins.getD j []).length = k - 1) → S7 k N s (place k st j) →
        Packed k N s := by
      intro j hj1 hj2 hj3 S'
      obtain ⟨d', pos', q', hv⟩ := kids_ok (k + 2) 0 p2 hk j (Nat.zero_le _) (by omega) hj1 hj2 hj3
      exact visit7_sound H hstrict fuel _ d' pos' q' hv S'
    have hbl : ∀ a ∈ st.bins, ∀ x ∈ a, x < st.r := fun a ha x hx => mem_labels S.perm ha hx
    by_cases hfit : ∃ j, j < st.bins.length ∧ lsum s (st.bins.getD j []) + s st.r ≤ 1
    · classical
      let j := Nat.find hfit
      have hjs := Nat.find_spec hfit
      have hmin : ∀ h < j, h < st.bins.length → 1 < lsum s (st.bins.getD h []) + s st.r :=
        fun h hh hhl => by
          have := Nat.find_min hfit hh; push Not at this; exact this hhl
      have hnotfull : ¬ (st.bins.getD j []).length = k - 1 := by
        intro hl
        have := one_lt_lsum H (l := st.bins.getD j [] ++ [st.r]) (by
          intro x hx; simp at hx; rcases hx with hx | rfl
          · have := hbl _ (mem_getD hjs.1) x hx; omega
          · exact hr) (by rw [List.length_append, hl, List.length_singleton]; have := H.hk; omega)
        rw [lsum_append, lsum_cons, lsum_nil, add_zero] at this; linarith [hjs.2]
      refine hrec j (by have := S.len; omega) hjs.1.le (fun h => hnotfull h.2) ?_
      refine place_sound H S hr (by have := S.len; omega) hjs.1.le
        (fun hjl => by rw [← getD_eq_getElem' hjl]; exact hjs.2) (fun h hh _ => hmin h hh (by omega))
    · push Not at hfit
      by_cases hlen : st.bins.length < k + 1
      · exact hrec st.bins.length hlen le_rfl (fun h => lt_irrefl _ h.1)
          (place_sound H S hr hlen le_rfl (fun hjl => absurd hjl (lt_irrefl _))
            (fun h hh _ => hfit h hh))
      · have hlk : st.bins.length = k + 1 := by have := S.len; omega
        have R : R7 k N s st st.r :=
          { rn := le_rfl, nN := hr, perm := S.perm, fit := S.fit, len := hlk,
            rej := fun a ha => by
              obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
              have := hfit j hj; rwa [getD_eq_getElem' hj] at this,
            yt := S.yt, nt := S.nt,
            yl := fun a ha x hx => (S.yl a ha x hx).le, nl := fun a ha x hx => (S.nl a ha x hx).le }
        rcases hrj hlk with ⟨pairs, hp⟩ | hrej
        · exact (lin7_rej_sound H R (volFact_of_tail H hr (by omega)) hp).elim
        · exact reject7_sound H hrej R

/-- **Soundness of the ceiling-seven checker.** -/
theorem check_sound (H : Hyp k N s) (hstrict : lsum s (range N) < k)
    {pref rest : Std.HashMap String Strm} (h : check k pref rest = true) : Packed k N s := by
  unfold check at h
  split at h
  · rename_i z _
    rw [beq_iff_eq] at h
    exact visit7_sound H hstrict 100 _ z 0 _ h
      ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · simp at h

end Mirup.Seven
