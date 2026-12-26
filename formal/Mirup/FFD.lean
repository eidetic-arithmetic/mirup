import Mirup.CeilingSmall

/-!
# First-fit decreasing for LP at most five

The trees for ceilings two to five contain no packing leaves. For such a tree the soundness proof
gives more than a packing: the first-fit decreasing run itself never needs more than `k + 1` bins.
-/

namespace Mirup

/-! ## First fit on sizes -/

/-- Place an item of size `x` into the first bin with room, or open a new bin. Bins are given by
their loads. -/
noncomputable def ffStep (loads : List ℝ) (x : ℝ) : List ℝ :=
  match loads with
  | [] => [x]
  | a :: as => if a + x ≤ 1 then (a + x) :: as else a :: ffStep as x

/-- The bin loads after first fit on a list of sizes. -/
noncomputable def firstFit (sizes : List ℝ) : List ℝ := sizes.foldl ffStep []

namespace Cert

open List

variable {k N : ℕ} {s : ℕ → ℝ}

/-- First fit on labelled bins. -/
noncomputable def step (s : ℕ → ℝ) (b : List (List ℕ)) (x : ℕ) : List (List ℕ) :=
  match b with
  | [] => [[x]]
  | a :: as => if lsum s a + s x ≤ 1 then (a ++ [x]) :: as else a :: step s as x

lemma step_loads (s : ℕ → ℝ) (x : ℕ) : ∀ b : List (List ℕ),
    (step s b x).map (lsum s) = ffStep (b.map (lsum s)) (s x)
  | [] => by simp [step, ffStep]
  | a :: as => by
    unfold step
    simp only [List.map_cons, ffStep]
    split_ifs
    · simp
    · simp [step_loads s x as]

lemma foldl_loads (s : ℕ → ℝ) : ∀ (l : List ℕ) (b : List (List ℕ)),
    (l.foldl (step s) b).map (lsum s) = (l.map s).foldl ffStep (b.map (lsum s))
  | [], _ => rfl
  | x :: l, b => by simp only [List.foldl_cons, List.map_cons]; rw [foldl_loads s l, step_loads]

lemma step_eq_set (x : ℕ) : ∀ (b : List (List ℕ)) (j : ℕ) (hj : j < b.length),
    lsum s b[j] + s x ≤ 1 → (∀ i (hi : i < j), 1 < lsum s (b[i]'(by omega)) + s x) →
    step s b x = b.set j (b[j] ++ [x])
  | [], j, hj, _, _ => by simp at hj
  | a :: as, 0, _, hf, _ => by unfold step; rw [if_pos (by simpa using hf)]; simp
  | a :: as, j + 1, hj, hf, hp => by
    have h0 := hp 0 (by omega)
    unfold step
    rw [if_neg (by simpa using not_le.mpr h0)]
    rw [step_eq_set x as j (by simpa using hj) (by simpa using hf)
      (fun i hi => by simpa using hp (i + 1) (by omega))]
    simp

lemma step_eq_append (x : ℕ) : ∀ b : List (List ℕ), (∀ a ∈ b, 1 < lsum s a + s x) →
    step s b x = b ++ [[x]]
  | [], _ => rfl
  | a :: as, h => by
    unfold step
    rw [if_neg (not_le.mpr (h a (by simp))), step_eq_append x as (fun a' ha => h a' (by simp [ha]))]
    simp

/-- The first-fit run from the state `b`, with labels `n, …, N - 1` to come, uses at most `k + 1`
bins. -/
def Runs (k N : ℕ) (s : ℕ → ℝ) (n : ℕ) (b : List (List ℕ)) : Prop :=
  ((List.range' n (N - n)).foldl (step s) b).length ≤ k + 1

lemma runs_step {n : ℕ} {b : List (List ℕ)} (hn : n < N) (h : Runs k N s (n + 1) (step s b n)) :
    Runs k N s n b := by
  unfold Runs at *
  rw [show N - n = (N - (n + 1)) + 1 by omega, List.range'_succ]
  simpa using h

lemma runs_done {n : ℕ} {b : List (List ℕ)} (hn : N ≤ n) (h : b.length ≤ k + 1) :
    Runs k N s n b := by
  unfold Runs; rw [show N - n = 0 by omega]; simpa using h

/-- The first bin with room, if some bin has room. -/
lemma exists_first {b : List (List ℕ)} {x : ℕ}
    (h : ∃ j, ∃ hj : j < b.length, lsum s b[j] + s x ≤ 1) :
    ∃ j, ∃ hj : j < b.length, lsum s b[j] + s x ≤ 1 ∧
      ∀ i (hi : i < j), 1 < lsum s (b[i]'(by omega)) + s x := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun i hi => ?_⟩
  have := Nat.find_min h hi
  push Not at this
  exact this _

/-- Either the run succeeds or it reaches a rejection whose bins extend the current ones. -/
theorem future_run (H : Hyp k N s) :
    ∀ (d n : ℕ) (b : List (List ℕ)), N - n = d → n ≤ N → b.flatten.Perm (range n) →
      (∀ a ∈ b, lsum s a ≤ 1) → b.length ≤ k + 1 →
      Runs k N s n b ∨ ∃ (r : ℕ) (b' : List (List ℕ)), n ≤ r ∧ r < N ∧ b'.flatten.Perm (range r) ∧
        (∀ a ∈ b', lsum s a ≤ 1) ∧ b'.length = k + 1 ∧
        (∀ j, (b.getD j []).Sublist (b'.getD j [])) ∧ ∀ a ∈ b', 1 < lsum s a + s r := by
  intro d
  induction d with
  | zero => intro n b hd hn hp hf hl; exact Or.inl (runs_done (by omega) hl)
  | succ d ih =>
    intro n b hd hn hp hf hl
    have hnN : n < N := by omega
    by_cases hfit : ∃ j, ∃ hj : j < b.length, lsum s b[j] + s n ≤ 1
    · obtain ⟨j, hj, hfj, hfirst⟩ := exists_first hfit
      have hst := step_eq_set (s := s) n b j hj hfj hfirst
      have hp' : (b.set j (b[j] ++ [n])).flatten.Perm (range (n + 1)) := by
        rw [range_succ]; exact (flatten_set_perm n b j hj).trans (hp.append_right _)
      rcases ih (n + 1) _ (by omega) (by omega) hp' (by
          intro a ha
          rcases mem_or_eq_of_mem_set ha with ha | rfl
          · exact hf a ha
          · simpa using hfj) (by simpa using hl) with h | ⟨r, b', h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl (runs_step hnN (hst ▸ h))
      · right
        refine ⟨r, b', by omega, h2, h3, h4, h5, fun j' => ?_, h7⟩
        refine List.Sublist.trans ?_ (h6 j')
        by_cases hjj : j' = j
        · subst hjj
          simp [getD_eq_getElem?_getD, getElem?_set, hj]
        · simp [getD_eq_getElem?_getD, getElem?_set, Ne.symm hjj]
    · push Not at hfit
      have hall : ∀ a ∈ b, 1 < lsum s a + s n := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
        exact hfit j hj
      by_cases hlen : b.length < k + 1
      · have hp' : (b ++ [[n]]).flatten.Perm (range (n + 1)) := by
          rw [range_succ]; simpa using hp.append_right [n]
        rcases ih (n + 1) (b ++ [[n]]) (by omega) (by omega) hp' (by
            intro a ha
            rcases mem_append.mp ha with ha | ha
            · exact hf a ha
            · simp at ha; subst ha; simpa using H.le1 n hnN) (by simp; omega)
          with h | ⟨r, b', h1, h2, h3, h4, h5, h6, h7⟩
        · exact Or.inl (runs_step hnN (step_eq_append (s := s) n b hall ▸ h))
        · right
          refine ⟨r, b', by omega, h2, h3, h4, h5, fun j' => List.Sublist.trans ?_ (h6 j'), h7⟩
          by_cases hj' : j' < b.length
          · simp [getD_eq_getElem?_getD, getElem?_append_left hj']
          · simp [getD_eq_getElem?_getD, getElem?_eq_none (by omega : b.length ≤ j')]
      · right
        exact ⟨n, b, le_rfl, hnN, hp, hf, by omega, fun _ => Sublist.refl _, hall⟩

/-! ## Trees without packing leaves -/

mutual
/-- No node of the tree is a packing leaf. -/
def noPack : J → Bool
  | .num _ => true
  | .arr l => !isPack l && noPackL l
def noPackL : List J → Bool
  | [] => true
  | x :: xs => noPack x && noPackL xs
def isPack : List J → Bool
  | [.num 4, _, .arr _] => true
  | _ => false
end

lemma noPackL_mem : ∀ {l : List J}, noPackL l = true → ∀ x ∈ l, noPack x = true
  | [], _, _, h => by simp at h
  | y :: l, h, x, hx => by
    rw [noPackL, Bool.and_eq_true] at h
    rcases mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact noPackL_mem h.2 x hx

lemma noPack_mem {l : List J} (h : noPack (.arr l) = true) : ∀ x ∈ l, noPack x = true := by
  rw [noPack, Bool.and_eq_true] at h; exact noPackL_mem h.2

/-- Without packing leaves an accepted rejection proof is contradictory. -/
theorem final_false (H : Hyp k N s) : ∀ (fuel : ℕ) (node : J) (r n : ℕ) (b F G : List (List ℕ))
    (dummy : ℕ) (tk : Bool), noPack node = true →
    final k fuel node n b F G dummy tk = true → r ≤ n → n < N → b.flatten.Perm (range r) →
    b.length = k + 1 →
    (∀ f ∈ F, lsum s f ≤ 1) → (∀ f ∈ F, ∀ x ∈ f, x ≤ n) →
    (∀ g ∈ G, 1 < lsum s g) → (∀ g ∈ G, ∀ x ∈ g, x ≤ n) →
    (∀ a ∈ b, 1 < lsum s a + s r) → VolFact k s n dummy → False
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [final] at h
  | fuel + 1, node, r, n, b, F, G, dummy, tk, hnp, h, hr, hn, hp, hlen, hF, hFl, hG, hGl, hrej,
      hvol => by
    unfold final at h
    split at h
    · split at h
      · exact lin_rej_sound H hr hn hp hlen hF hFl hG hGl hrej hvol h
      · simp at h
    · split at h
      · exact price_sound H hn hG hGl h
      · simp at h
    · rename_i pj yes no
      split at h
      · rename_i p hpj
        simp only [validTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        have hpn := h.1.1.1.2
        have hpn' : ∀ x ∈ p, x ≤ n := fun x hx => by simpa using hpn x hx
        by_cases hfit : lsum s p ≤ 1
        · exact final_false H fuel yes r n b (F ++ [p]) G dummy tk (noPack_mem hnp _ (by simp))
            h.1.2 hr hn hp hlen
            (by intro f hf; rcases mem_append.mp hf with hf | hf
                · exact hF f hf
                · simp at hf; subst hf; exact hfit)
            (by intro f hf x hx; rcases mem_append.mp hf with hf | hf
                · exact hFl f hf x hx
                · simp at hf; subst hf; exact hpn' x hx) hG hGl hrej hvol
        · exact final_false H fuel no r n b F (G ++ [p]) dummy tk (noPack_mem hnp _ (by simp))
            h.2 hr hn hp hlen hF hFl
            (by intro g hg; rcases mem_append.mp hg with hg | hg
                · exact hG g hg
                · simp at hg; subst hg; exact not_le.mp hfit)
            (by intro g hg x hx; rcases mem_append.mp hg with hg | hg
                · exact hGl g hg x hx
                · simp at hg; subst hg; exact hpn' x hx) hrej hvol
      · simp at h
    · simp [noPack, isPack] at hnp
    · simp at h

theorem rejOK_false (H : Hyp k N s) {n : ℕ} {b F GG : List (List ℕ)} {fail : J}
    (hnp : noPack fail = true)
    (h : rejOK k n b F GG fail = true) (hn : n < N) (hp : b.flatten.Perm (range n))
    (hlen : b.length = k + 1)
    (hF : ∀ f ∈ F, lsum s f ≤ 1) (hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n)
    (hG : ∀ g ∈ GG, 1 < lsum s g) (hGl : ∀ g ∈ GG, ∀ x ∈ g, x ≤ n)
    (hrej : ∀ a ∈ b, 1 < lsum s a + s n) : False := by
  set a := N - (n + 1) with ha
  unfold rejOK at h
  split at h
  · -- tag 6: explicit tails
    rename_i parts
    split at h
    · rename_i lastp hlast
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hl, hparts⟩ := h
      have hpl : parts ≠ [] := by intro h0; simp [h0] at hlast
      have hpl' : 0 < parts.length := List.length_pos_of_ne_nil hpl
      set A := parts.length - 1 with hA
      have hdl : parts.dropLast.length = A := by simp [A]
      by_cases haA : a < A
      · have hpa : a < parts.dropLast.length := by omega
        have hz : (parts.dropLast[a], a) ∈ parts.dropLast.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨a, by simp; omega, by simp⟩
        have hf := hparts _ hz
        simp only at hf
        refine final_false H 100000 _ n (n + a) b F GG 0 true (noPack_mem hnp _ (by
            simp only [mem_cons]; right; exact List.dropLast_subset _ (List.getElem_mem hpa))) hf (by omega) (by omega) hp hlen hF
          (fun f hf x hx => by have := hFl f hf x hx; omega) hG
          (fun g hg x hx => by have := hGl g hg x hx; omega) hrej
          (volFact_of_tail H (by omega) (by simp))
      · split at hl
        · rename_i c hc
          exact (lin_rej_sound H le_rfl hn hp hlen hF hFl hG hGl hrej
            (volFact_of_tail H hn (by omega)) hl).elim
        · simp at hl
    · simp at h
  · -- tag 5: dummy tails
    rename_i parts
    split at h
    · rename_i lastp hlast
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hl, hparts⟩ := h
      have hpl : parts ≠ [] := by intro h0; simp [h0] at hlast
      have hpl' : 0 < parts.length := List.length_pos_of_ne_nil hpl
      set A := parts.length - 1 with hA
      by_cases haA : a < A
      · have hz : (parts[a], a) ∈ parts.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨a, by simp; omega, by simp⟩
        have hf := hparts _ hz
        simp only at hf
        exact final_false H 100000 _ n n b F GG a true (noPack_mem hnp _ (by
            simp only [mem_cons]; right; exact List.getElem_mem (by omega))) hf le_rfl hn hp hlen hF hFl hG hGl hrej
          (volFact_of_tail H hn (by omega))
      · have hlastA : parts[A]'(by omega) = lastp := by
          rw [List.getLast?_eq_getElem?] at hlast
          simp only [List.getElem?_eq_getElem (by omega : parts.length - 1 < parts.length),
            Option.some.injEq] at hlast
          exact hlast
        have hz : (parts[A]'(by omega), A) ∈ parts.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨A, by simp; omega, by simp⟩
        have hf := hparts _ hz
        simp only at hf
        rw [hlastA] at hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hl
        rw [final_lin hc] at hf
        exact (lin_rej_sound H le_rfl hn hp hlen hF hFl hG hGl hrej
          (volFact_of_tail H hn (by omega)) hf).elim
    · simp at h
  · exact final_false H 100000 fail n n b F GG 0 false hnp h le_rfl hn hp hlen hF hFl hG hGl hrej
      (volFact_of_tail H hn (by omega))

/-- A linear leaf before any rejection: the run succeeds. -/
theorem lin_prefix_runs (H : Hyp k N s) {n : ℕ} {b F G : List (List ℕ)} {c : List ℕ}
    (S : St k N s n b F G) (h : linOK k n b F G false 0 c = true) : Runs k N s n b := by
  rcases future_run H (N - n) n b rfl S.le S.perm S.fit S.len with hp | ⟨r, b', hnr, hr, hp', hf',
    hl', hsub, hrej⟩
  · exact hp
  exfalso
  simp only [linOK, Bool.and_eq_true] at h
  have hR := length_eq_of_perm S.perm
  let v : ℕ → ℝ := fun i => if i < n then s i else if i = n then s r else
    lsum s (b'.getD (i - (n + 1)) [])
  have hvs : ∀ l : List ℕ, (∀ x ∈ l, x < n) → lsum v l = lsum s l :=
    fun l hl => lsum_congr fun x hx => by simp [v, hl x hx]
  have hbl : ∀ a ∈ b, ∀ x ∈ a, x < n := fun a ha x hx => mem_labels S.perm ha hx
  have hvn : v n = s r := by simp [v]
  have hvu : ∀ j, v (n + 1 + j) = lsum s (b'.getD j []) := fun j => by
    simp [v, show ¬ n + 1 + j < n by omega, show n + 1 + j ≠ n by omega]
  refine checkLin_sound _ _ v (fun i => by
      simp only [v]; split_ifs
      · exact H.nonneg i
      · exact H.nonneg r
      · exact lsum_nonneg H.nonneg _) ?_ h.2
  apply rows_hold
  · intro i hi
    by_cases h1 : i + 1 < n
    · simp only [v, h1, show i < n by omega, ite_true]; exact H.anti i (i + 1) (by omega) (by omega)
    · have : i + 1 = n := by omega
      rw [this, hvn]; simp only [v, hi, ite_true]; exact H.anti i r (by omega) hr
  · intro f hf; rw [hvs f (S.Fl f hf)]; exact S.Ft f hf
  · intro f hf x hx; exact (S.Fl f hf x hx).le
  · intro g hg; rw [hvs g (S.Gl g hg)]; exact S.Gt g hg
  · intro g hg x hx; exact (S.Gl g hg x hx).le
  · have := H.big r hr; have hk : (0 : ℝ) < k := by have := H.hk; exact_mod_cast (by omega : 0 < k)
    rw [hvn]; rw [one_div, inv_lt_iff_one_lt_mul₀ hk] at this; linarith
  · intro a ha x hx; exact (hbl a ha x hx).le
  · rw [hR]
  · intro j hj; rw [hvu, hvs _ (fun x hx => hbl _ (mem_getD hj) x hx)]
    exact lsum_sublist H.nonneg (hsub j)
  · intro j hj; rw [hvu, hR, hvn]; have := hrej _ (mem_getD (by omega : j < b'.length)); linarith
  · rw [hR]
    simp only [show ¬ (0 < 0) from lt_irrefl 0, ite_false]
    rw [show n + (k + 1) + 1 - n = (k + 1) + 1 by omega, List.range'_succ, lsum_cons, hvn]
    have : lsum v (List.range' (n + 1) (k + 1)) =
        ((List.range (k + 1)).map (fun j => lsum s (b'.getD j []))).sum := by
      rw [List.range'_eq_map_range]; unfold lsum; rw [List.map_map]
      congr 1; exact List.map_congr_left (fun j _ => hvu j)
    rw [this]
    have hb := vol_bound H hr hp' hl'
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro h; simp at h

theorem loop_runs (H : Hyp k N s)
    (rec : J → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool)
    (hrec : ∀ c n' b' F' G', noPack c = true → rec c n' b' F' G' = true → St k N s n' b' F' G' →
      Runs k N s n' b')
    {n : ℕ} {b F G₀ : List (List ℕ)} (S : St k N s n b F G₀) (hn : n < N) :
    ∀ (d j : ℕ) (G : List (List ℕ)) (cs : List J), b.length - j = d →
      noPackL cs = true → loop k rec n b F j G cs = true →
      (∀ g ∈ G, 1 < lsum s g) → (∀ g ∈ G, ∀ x ∈ g, x < n + 1) →
      (∀ i (_ : i < j) (hi : i < b.length), 1 < lsum s b[i] + s n) →
      ((∃ j', ∃ h : j' < b.length, lsum s b[j'] + s n ≤ 1) ∨ b.length < k + 1) →
      Runs k N s n b := by
  intro d
  induction d with
  | zero =>
    intro j G cs hd hnp h hGt hGl hprev hex
    rw [loop.eq_def] at h; dsimp only at h; rw [dif_neg (show ¬ j < b.length by omega)] at h
    have hall : ∀ a ∈ b, 1 < lsum s a + s n := by
      intro a ha; obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha; exact hprev i (by omega) hi
    by_cases hlen : b.length < k + 1
    · rw [if_pos hlen] at h
      split at h
      · refine runs_step hn ?_
        rw [step_eq_append n b hall]
        exact hrec _ _ _ _ _ (noPackL_mem hnp _ (by simp)) h (S.fresh H hn hGt hGl hlen)
      · simp at h
    · rcases hex with ⟨j', hj'b, hf⟩ | hl
      · exact absurd hf (not_le.mpr (hall _ (getElem_mem hj'b)))
      · exact absurd hl hlen
  | succ d ih =>
    intro j G cs hd hnp h hGt hGl hprev hex
    have hj : j < b.length := by clear hex; omega
    have hd' : b.length - (j + 1) = d := by clear hex; omega
    rw [loop.eq_def] at h; dsimp only at h; rw [dif_pos hj] at h
    have hprev' : 1 < lsum s b[j] + s n →
        ∀ i (_ : i < j + 1) (hi : i < b.length), 1 < lsum s b[i] + s n := by
      intro h1 i hi hib
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h2 | h2
      · exact hprev i h2 hib
      · subst h2; exact h1
    by_cases hfull : b[j].length = k - 1
    · rw [if_pos hfull] at h
      have hnf : 1 < lsum s b[j] + s n := by
        have := one_lt_lsum H (l := b[j] ++ [n]) (by
          intro x hx; simp at hx; rcases hx with hx | rfl
          · have := mem_labels S.perm (getElem_mem hj) hx; omega
          · exact hn) (by simp [hfull]; have := H.hk; omega)
        simpa using this
      exact ih (j + 1) G cs hd' hnp h hGt hGl (hprev' hnf) hex
    · rw [if_neg hfull] at h
      split at h
      · rename_i c cs'
        simp only [Bool.and_eq_true] at h
        by_cases hfit : lsum s b[j] + s n ≤ 1
        · refine runs_step hn ?_
          rw [step_eq_set n b j hj hfit (fun i hi => hprev i hi (by omega))]
          exact hrec _ _ _ _ _ (noPackL_mem hnp _ (by simp)) h.1 (S.place H hn hGt hGl hj hfit)
        · refine ih (j + 1) (G ++ [b[j] ++ [n]]) cs' hd'
            (by rw [noPackL, Bool.and_eq_true] at hnp; exact hnp.2) h.2 ?_ ?_
            (hprev' (not_le.mp hfit)) hex
          · intro g hg; rcases mem_append.mp hg with hg | hg
            · exact hGt g hg
            · simp at hg; subst hg; simp; linarith [not_le.mp hfit]
          · intro g hg x hx; rcases mem_append.mp hg with hg | hg
            · exact hGl g hg x hx
            · simp at hg; subst hg; simp at hx; rcases hx with hx | rfl
              · have := mem_labels S.perm (getElem_mem hj) hx; omega
              · omega
      · simp at h

theorem visit_runs (H : Hyp k N s) : ∀ (fuel : ℕ) (node : J) (n : ℕ) (b F G : List (List ℕ)),
    noPack node = true → visit k fuel node n b F G = true → St k N s n b F G → Runs k N s n b
  | 0, _, _, _, _, _, _, h, _ => by simp [visit] at h
  | fuel + 1, node, n, b, F, G, hnp, h, S => by
    unfold visit at h
    by_cases hkl : k * (k - 1) ≤ n
    · exact runs_done (by have := H.card; omega) S.len
    rw [if_neg hkl] at h
    rcases Nat.lt_or_ge n N with hn | hn
    swap
    · exact runs_done hn S.len
    have hrec : ∀ c n' b' F' G', noPack c = true → visit k fuel c n' b' F' G' = true →
        St k N s n' b' F' G' → Runs k N s n' b' :=
      fun c n' b' F' G' hc hv S' => visit_runs H fuel c n' b' F' G' hc hv S'
    split at h
    · split at h
      · exact lin_prefix_runs H S h
      · simp at h
    · rename_i children
      have hnpc : noPackL children = true := by
        rw [noPack, Bool.and_eq_true, noPackL, Bool.and_eq_true] at hnp; exact hnp.2.2
      by_cases hlen : b.length = k + 1
      · rw [if_pos hlen] at h
        dsimp only at h
        split at h
        · rename_i fail rest
          simp only [Bool.and_eq_true] at h
          obtain ⟨hfail, hloop⟩ := h
          rw [noPackL, Bool.and_eq_true] at hnpc
          by_cases hany : ∃ j', ∃ h : j' < b.length, lsum s b[j'] + s n ≤ 1
          · exact loop_runs H _ hrec S hn _ 0 G rest rfl hnpc.2 hloop S.Gt
              (fun g hg x hx => by have := S.Gl g hg x hx; omega)
              (fun i hi => absurd hi (Nat.not_lt_zero i)) (Or.inl hany)
          · exfalso
            push Not at hany
            have hrej : ∀ a ∈ b, 1 < lsum s a + s n := by
              intro a ha; obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha; exact hany j hj
            have hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n := fun f hf x hx => (S.Fl f hf x hx).le
            have hGl : ∀ g ∈ G, ∀ x ∈ g, x ≤ n := fun g hg x hx => (S.Gl g hg x hx).le
            split at hfail
            · exact lin_rej_sound H le_rfl hn S.perm hlen S.Ft hFl S.Gt hGl hrej
                (volFact_of_tail H hn (by omega)) hfail
            · refine rejOK_false H hnpc.1 hfail hn S.perm hlen S.Ft hFl ?_ ?_ hrej
              · intro g hg; rcases mem_append.mp hg with hg | hg
                · exact S.Gt g hg
                · simp only [mem_map, mem_filter] at hg
                  obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hg
                  simpa using hrej a ha
              · intro g hg x hx; rcases mem_append.mp hg with hg | hg
                · exact hGl g hg x hx
                · simp only [mem_map, mem_filter] at hg
                  obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hg
                  simp at hx; rcases hx with hx | rfl
                  · exact (mem_labels S.perm ha hx).le
                  · exact le_rfl
        · simp at h
      · rw [if_neg hlen] at h
        exact loop_runs H _ hrec S hn _ 0 G children rfl hnpc h S.Gt
          (fun g hg x hx => by have := S.Gl g hg x hx; omega)
          (fun i hi => absurd hi (Nat.not_lt_zero i)) (Or.inr (by have := S.len; omega))
    · simp at h

/-- **Strengthened soundness.** If an accepted tree has no packing leaves, first fit on the sorted
large items uses at most `k + 1` bins. -/
theorem firstFit_sorted (H : Hyp k N s) {T : J} (h : checkTree k T = true)
    (hnp : noPack T = true) : (firstFit ((List.range N).map s)).length ≤ k + 1 := by
  have h1 := visit_runs H 200 T 0 [] [] [] hnp h
    ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  unfold Runs at h1
  rw [Nat.sub_zero, ← List.range_eq_range'] at h1
  have h2 := foldl_loads s (List.range N) []
  unfold firstFit
  rw [List.map_nil] at h2
  rw [← h2, List.length_map]; exact h1

end Cert

/-! ## All items -/

lemma sum_ffStep (x : ℝ) : ∀ L : List ℝ, (ffStep L x).sum = L.sum + x
  | [] => by simp [ffStep]
  | a :: as => by
    unfold ffStep; split_ifs
    · simp only [List.sum_cons]; ring
    · simp only [List.sum_cons, sum_ffStep x as]; ring

lemma sum_foldl_ffStep : ∀ (l L : List ℝ), (l.foldl ffStep L).sum = L.sum + l.sum
  | [], L => by simp
  | x :: l, L => by rw [List.foldl_cons, sum_foldl_ffStep l, sum_ffStep, List.sum_cons]; ring

lemma length_ffStep_le (x : ℝ) : ∀ L : List ℝ, (ffStep L x).length ≤ L.length + 1
  | [] => by simp [ffStep]
  | a :: as => by
    unfold ffStep; split_ifs
    · simp
    · simpa using length_ffStep_le x as

/-- When a new bin is opened, no bin had room. -/
lemma length_ffStep_of_room (x : ℝ) : ∀ L : List ℝ, (∃ a ∈ L, a + x ≤ 1) →
    (ffStep L x).length = L.length
  | [], h => by simp at h
  | a :: as, h => by
    unfold ffStep; split_ifs with h1
    · simp
    · obtain ⟨b, hb, hbx⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hbx h1
      · simp [length_ffStep_of_room x as ⟨b, hb, hbx⟩]

lemma lt_sum_of_forall (c : ℝ) : ∀ L : List ℝ, L ≠ [] → (∀ a ∈ L, c < a) → L.length * c < L.sum
  | [], h, _ => absurd rfl h
  | [a], _, h => by simpa using h a (by simp)
  | a :: b :: L, _, h => by
    have := lt_sum_of_forall c (b :: L) (by simp) (fun x hx => h x (by simp [hx]))
    have h0 := h a (by simp)
    simp only [List.length_cons, List.sum_cons] at this ⊢
    push_cast at this ⊢; linarith

/-- Small items never open bin `k + 2`. -/
lemma length_foldl_small {k : ℕ} (hk : 0 < k) : ∀ (l L : List ℝ), L.length ≤ k + 1 →
    (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 / k) → L.sum + l.sum ≤ k → (l.foldl ffStep L).length ≤ k + 1
  | [], _, h, _, _ => h
  | x :: l, L, hL, hl, hsum => by
    rw [List.foldl_cons]
    rw [List.sum_cons] at hsum
    refine length_foldl_small hk l _ ?_ (fun y hy => hl y (by simp [hy]))
      (by rw [sum_ffStep]; linarith)
    by_cases hroom : ∃ a ∈ L, a + x ≤ 1
    · rw [length_ffStep_of_room x L hroom]; exact hL
    · push Not at hroom
      have hlt : L.length < k + 1 := by
        by_contra hc
        have hlen : L.length = k + 1 := by omega
        have h1 := lt_sum_of_forall (1 - x) L (by rintro rfl; simp at hlen)
          (fun a ha => by linarith [hroom a ha])
        rw [hlen] at h1; push_cast at h1
        have h2 : 0 ≤ l.sum := List.sum_nonneg fun y hy => (hl y (by simp [hy])).1
        have hkr : (0 : ℝ) < k := by exact_mod_cast hk
        have h3 : (k : ℝ) * x ≤ 1 := by
          have := (hl x (by simp)).2
          rw [le_div_iff₀ hkr] at this; linarith
        nlinarith
      exact (length_ffStep_le x L).trans (by omega)

open Cert Finset in
/-- **From a tree without packing leaves to first-fit decreasing.** -/
theorem ffd_of_tree {k : ℕ} (hk : 2 ≤ k) {T : J} (hT : checkTree k T = true)
    (hnp : noPack T = true) {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s k) (l : List (Fin n)) (hperm : l.Perm (List.finRange n))
    (hsort : l.Pairwise fun a b => s b ≤ s a) : (firstFit (l.map s)).length ≤ k + 1 := by
  classical
  have hk0 : 0 < k := by omega
  let p : Fin n → Bool := fun a => decide (1 / (k : ℝ) < s a)
  set l₁ := l.takeWhile p with hl₁
  set l₂ := l.dropWhile p with hl₂
  have happ : l₁ ++ l₂ = l := List.takeWhile_append_dropWhile
  have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hnd₁ : l₁.Nodup := hnd.sublist (List.takeWhile_sublist p)
  have hs₁ : l₁.Pairwise fun a b => s b ≤ s a := hsort.sublist (List.takeWhile_sublist p)
  have hbig₁ : ∀ a ∈ l₁, 1 / (k : ℝ) < s a := fun a ha => by
    simpa [p] using List.mem_takeWhile_imp ha
  have hsmall₂ : ∀ a ∈ l₂, s a ≤ 1 / k := by
    intro a ha
    cases h2 : l₂ with
    | nil => rw [h2] at ha; simp at ha
    | cons c cs =>
      have hc : ¬ (p c = true) := by
        have := List.head_dropWhile_not (l := l) p (by rw [← hl₂, h2]; simp)
        simpa [← hl₂, h2] using this
      have hc' : s c ≤ 1 / k := by simpa [p] using hc
      have hs₂ : (c :: cs).Pairwise fun a b => s b ≤ s a :=
        h2 ▸ hsort.sublist (List.dropWhile_sublist p)
      rw [h2] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hc'
      · exact ((List.pairwise_cons.mp hs₂).1 a ha).trans hc'
  -- the large items as a sorted instance on `ℕ`
  set m := l₁.length with hm
  let s' : ℕ → ℝ := fun i => if h : i < m then s l₁[i] else 0
  have hs' : ∀ i (h : i < m), s' i = s l₁[i] := fun i h => by simp [s', h]
  let e : ∀ m', m' ≤ m → Fin m' ↪ Fin n := fun m' hm' =>
    ⟨fun i => l₁[i.val]'(by omega), fun i j hij => Fin.ext ((hnd₁.getElem_inj_iff).mp hij)⟩
  have lpre : ∀ m' ≤ m, LPle (fun i : Fin m' => s' i) k := by
    intro m' hm'
    have := hlp.comap (fun i => (hpos i).le) (e m' hm')
    have h2 : (fun i : Fin m' => s' i) = s ∘ (e m' hm') := by
      funext i; simp [s', e, show i.val < m by omega]; rfl
    rw [h2]; exact this
  have hbig : ∀ i < m, 1 / (k : ℝ) < s' i := by
    intro i hi; rw [hs' i hi]; exact hbig₁ _ (List.getElem_mem hi)
  have hcard : m ≤ k * (k - 1) := by
    have hb := price_bound (fun i : Fin m => s' i) (M := ((k - 1 : ℕ) : ℝ)) (by positivity)
      (fun _ => 1) (fun _ => zero_le_one) (fun P hP => by
        have := card_lt_of_fits (k := k) (by omega) (fun i : Fin m => s' i)
          (fun i => hbig i i.2) P hP
        simp only [load, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
        exact_mod_cast this) (lpre m le_rfl)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb
    have : (m : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hb ⊢; linarith
    exact_mod_cast this
  have H : Hyp k m s' := {
    hk := hk
    nonneg := fun i => by simp only [s']; split_ifs <;> [exact (hpos _).le; exact le_rfl]
    big := hbig
    le1 := fun i hi => by rw [hs' i hi]; exact hle _
    anti := fun i j hij hj => by
      rw [hs' i (by omega), hs' j hj]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hs₁ i j (by omega) hj hlt
    vol := by
      rw [lsum_range_eq, ← Fin.sum_univ_eq_sum_range]
      exact volume_le _
        (fun i => by simp only [s']; split_ifs <;> [exact (hpos _).le; exact le_rfl])
        (lpre m le_rfl)
    lp := lpre
    card := hcard }
  have hmap : l₁.map s = (List.range m).map s' := by
    apply List.ext_getElem (by simp [hm])
    intro i h1 h2
    have hi : i < m := by simpa [hm] using h1
    simp [hs' i hi]
  have h1 := firstFit_sorted H hT hnp
  rw [← hmap] at h1
  have hvol : (l.map s).sum ≤ k := by
    have h2 := volume_le s (fun i => (hpos i).le) hlp
    rw [(hperm.map s).sum_eq, ← List.sum_ofFn] at *
    simpa [List.ofFn_eq_map] using h2
  have h3 : firstFit (l.map s) = (l₂.map s).foldl ffStep (firstFit (l₁.map s)) := by
    unfold firstFit; rw [← happ, List.map_append, List.foldl_append]
  rw [h3]
  refine length_foldl_small hk0 _ _ h1 (fun x hx => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ⟨(hpos a).le, hsmall₂ a ha⟩
  · have h4 : (firstFit (l₁.map s)).sum = (l₁.map s).sum := by
      unfold firstFit; rw [sum_foldl_ffStep]; simp
    rw [h4, ← List.sum_append, ← List.map_append, happ]; exact hvol

set_option trustEvalAsAxioms true in
theorem noPack2_accepted : Cert.noPack (Cert.parse data2) = true := by native_decide

set_option trustEvalAsAxioms true in
theorem noPack3_accepted : Cert.noPack (Cert.parse data3) = true := by native_decide

set_option trustEvalAsAxioms true in
theorem noPack4_accepted : Cert.noPack (Cert.parse data4) = true := by native_decide

set_option trustEvalAsAxioms true in
theorem noPack5_accepted : Cert.noPack (Cert.parse Cert.data5) = true := by native_decide

/-- **First-fit decreasing for LP at most five.** Place the items in any order of nonincreasing
size. If the LP has a solution of cost `c ≤ 5`, first fit uses at most `⌈c⌉ + 1` bins. -/
theorem ffd_le_five {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1) {c : ℝ}
    (hc : c ≤ 5) (hlp : LPle s c) (l : List (Fin n)) (hperm : l.Perm (List.finRange n))
    (hsort : l.Pairwise fun a b => s b ≤ s a) : (firstFit (l.map s)).length ≤ ⌈c⌉₊ + 1 := by
  have hk : ⌈c⌉₊ ≤ 5 := Nat.ceil_le.mpr (by exact_mod_cast hc)
  have hlpk : LPle s (⌈c⌉₊ : ℝ) := by
    obtain ⟨m, P, x, hx, hP, hsum, hcov⟩ := hlp
    exact ⟨m, P, x, hx, hP, hsum.trans (Nat.le_ceil c), hcov⟩
  have hvol : (l.map s).sum ≤ (⌈c⌉₊ : ℝ) := by
    have h2 := volume_le s (fun i => (hpos i).le) hlpk
    rw [(hperm.map s).sum_eq]
    rw [← List.sum_ofFn] at h2
    simpa [List.ofFn_eq_map] using h2
  have hsmall : ⌈c⌉₊ ≤ 1 → (firstFit (l.map s)).length ≤ ⌈c⌉₊ + 1 := by
    intro h1
    have hv1 : (l.map s).sum ≤ ((1 : ℕ) : ℝ) := hvol.trans (by exact_mod_cast h1)
    have hx : ∀ x ∈ l.map s, 0 < x := by
      intro x hx; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact hpos a
    rcases (by omega : ⌈c⌉₊ = 0 ∨ ⌈c⌉₊ = 1) with h0 | h0
    · -- no items
      rw [h0] at hvol
      cases hl : l.map s with
      | nil => simp [firstFit]
      | cons x xs =>
        rw [hl] at hvol hx
        have h2 : 0 ≤ xs.sum := List.sum_nonneg fun y hy => (hx y (by simp [hy])).le
        have h3 := hx x (by simp)
        simp only [List.sum_cons, Nat.cast_zero] at hvol
        linarith
    · rw [h0]
      refine length_foldl_small one_pos (l.map s) [] (by simp) (fun x hxm => ?_) (by simpa using hv1)
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hxm
      exact ⟨(hpos a).le, by simpa using hle a⟩
  rcases Nat.lt_or_ge ⌈c⌉₊ 2 with h2 | h2
  · exact hsmall (by omega)
  · interval_cases h : ⌈c⌉₊
    · exact ffd_of_tree le_rfl tree2_accepted noPack2_accepted s hpos hle hlpk l hperm hsort
    · exact ffd_of_tree (by norm_num) tree3_accepted noPack3_accepted s hpos hle hlpk l hperm hsort
    · exact ffd_of_tree (by norm_num) tree4_accepted noPack4_accepted s hpos hle hlpk l hperm hsort
    · exact ffd_of_tree (by norm_num) Cert.tree5_accepted noPack5_accepted s hpos hle hlpk l hperm
        hsort

end Mirup
