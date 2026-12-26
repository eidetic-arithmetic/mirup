import Mirup.Seven.Rows

/-!
# Soundness of the ceiling-seven checker

`check_sound`: if `check k pref rest = true`, every sorted instance of items larger than `1/k`
with LP at most `k` and total size strictly below `k` packs into `k + 1` bins.
-/

namespace Mirup.Seven

open Mirup.Cert List

variable {k N : ℕ} {s : ℕ → ℝ}

/-- Scaled sizes. -/
noncomputable def xs (k : ℕ) (s : ℕ → ℝ) : ℕ → ℝ := fun i => k * s i - 1

lemma sum_xs (a : List ℕ) : (a.map (xs k s)).sum = k * lsum s a - a.length := by
  induction a with
  | nil => simp [lsum]
  | cons x a ih => simp only [map_cons, sum_cons, ih, lsum_cons, length_cons, xs]; push_cast; ring

lemma kpos (H : Hyp k N s) : (0 : ℝ) < k := by
  have := H.hk; exact_mod_cast (by omega : 0 < k)

lemma k_mul_big (H : Hyp k N s) {i : ℕ} (hi : i < N) : 1 < (k : ℝ) * s i := by
  have := H.big i hi; rw [one_div, inv_lt_iff_one_lt_mul₀ (kpos H)] at this; linarith [mul_comm (k : ℝ) (s i)]

lemma fsum_eq_lsum (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, f j = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

/-- Semantic invariant of a prefix state. -/
structure S7 (k N : ℕ) (s : ℕ → ℝ) (st : St7) : Prop where
  le : st.r ≤ N
  perm : st.bins.flatten.Perm (range st.r)
  fit : ∀ a ∈ st.bins, lsum s a ≤ 1
  len : st.bins.length ≤ k + 1
  yt : ∀ a ∈ st.yes, lsum s a ≤ 1
  nt : ∀ a ∈ st.no, 1 < lsum s a
  yl : ∀ a ∈ st.yes, ∀ x ∈ a, x < st.r
  nl : ∀ a ∈ st.no, ∀ x ∈ a, x < st.r

/-- A rejection context: item `st.r` fits no bin; explicit items run through `n`. -/
structure R7 (k N : ℕ) (s : ℕ → ℝ) (st : St7) (n : ℕ) : Prop where
  rn : st.r ≤ n
  nN : n < N
  perm : st.bins.flatten.Perm (range st.r)
  fit : ∀ a ∈ st.bins, lsum s a ≤ 1
  len : st.bins.length = k + 1
  rej : ∀ a ∈ st.bins, 1 < lsum s a + s st.r
  yt : ∀ a ∈ st.yes, lsum s a ≤ 1
  nt : ∀ a ∈ st.no, 1 < lsum s a
  yl : ∀ a ∈ st.yes, ∀ x ∈ a, x ≤ n
  nl : ∀ a ∈ st.no, ∀ x ∈ a, x ≤ n

lemma gaps_nonneg (H : Hyp k N s) {X : ℕ → ℝ} {n : ℕ}
    (hX : ∀ j < n, X (j + 1) ≤ X j) (hn : 0 < X n) (j : ℕ) : 0 ≤ gaps X n j := by
  unfold gaps; split_ifs with h1 h2
  · linarith [hX j h1]
  · subst h2; exact hn.le
  · exact le_rfl

lemma val7_nonneg (H : Hyp k N s) {X u : ℕ → ℝ} {n : ℕ}
    (hX : ∀ j < n, X (j + 1) ≤ X j) (hn : 0 < X n) (hu : ∀ j, 0 ≤ u j) (i : ℕ) :
    0 ≤ val7 X n u i := by
  unfold val7; split_ifs
  · exact gaps_nonneg H hX hn i
  · exact hu _

lemma xs_anti (H : Hyp k N s) {i j : ℕ} (hij : i ≤ j) (hj : j < N) : xs k s j ≤ xs k s i := by
  have := H.anti i j hij hj; have := kpos H; simp only [xs]; nlinarith

/-- Linear leaf at a rejection with explicit items through `n`, strengthened by `dummy`. -/
theorem lin7_rej_sound (H : Hyp k N s) {st : St7} {n dummy : ℕ} {pairs : List (ℕ × ℕ)}
    (R : R7 k N s st n) (hvol : VolFact k s n dummy)
    (h : linOK7 k st n false dummy pairs = true) : False := by
  simp only [linOK7, Bool.and_eq_true] at h
  obtain ⟨hlab, hlin⟩ := h
  have hk := kpos H
  refine checkLin_sound _ _ (val7 (xs k s) n (fun _ => 0))
    (val7_nonneg H (fun j hj => xs_anti H (by omega) (by have := R.nN; omega))
      (by have := k_mul_big H R.nN; simp only [xs]; linarith) (fun _ => le_rfl)) ?_ hlin
  apply rows7_hold k st n false dummy (xs k s) (fun _ => 0) hlab
  · intro a ha; rw [sum_xs]; have := R.fit a ha; nlinarith
  · intro a ha; rw [sum_xs]; have := R.yt a ha; nlinarith
  · intro a ha; rw [sum_xs]; have := R.nt a ha; nlinarith
  · have := k_mul_big H R.nN; simp only [xs]; linarith
  · have := H.le1 n R.nN; simp only [xs]; nlinarith
  · intro h; simp at h
  · intro _ a ha; rw [sum_xs]; have := R.rej a ha; simp only [lsum_append, lsum_cons, lsum_nil,
      length_append, length_cons, length_nil]; push_cast; nlinarith
  · intro h; simp at h
  · intro _
    have hsum : ((List.range (n + 1)).map (xs k s)).sum = k * lsum s (range (n + 1)) - (n + 1) := by
      rw [sum_xs]; simp
    rw [hsum]; unfold VolFact at hvol
    split_ifs at hvol ⊢ <;> linarith

/-- Linear leaf at a prefix: no continuation can reject. Needs total size below `k`. -/
theorem lin7_pre_sound (H : Hyp k N s) (hstrict : lsum s (range N) < k) {st : St7}
    {pairs : List (ℕ × ℕ)} (S : S7 k N s st) (h : linOK7 k st st.r true 0 pairs = true) :
    Packed k N s := by
  rcases future H (N - st.r) st.r st.bins rfl S.le S.perm S.fit (by have := S.len; omega) with
    hp | ⟨r', b', hnr, hr', hp', hf', hl', hsub, hrej⟩
  · exact hp
  exfalso
  simp only [linOK7, Bool.and_eq_true] at h
  obtain ⟨hlab, hlin⟩ := h
  have hk := kpos H
  set r := st.r
  let Xp : ℕ → ℝ := fun i => if i < r then xs k s i else xs k s r'
  let u : ℕ → ℝ := fun j => if j < k + 1 then
    k * lsum s (b'.getD j []) - (k - 1 - xs k s r') else 0
  have hXp : ∀ a : List ℕ, (∀ x ∈ a, x < r) → (a.map Xp).sum = (a.map (xs k s)).sum :=
    fun a ha => by congr 1; exact List.map_congr_left fun x hx => by simp [Xp, ha x hx]
  have hXr : Xp r = xs k s r' := by simp [Xp]
  have hu_pos : ∀ j < k + 1, 0 < u j := by
    intro j hj
    have := hrej _ (mem_getD (by omega : j < b'.length))
    simp only [u, hj, ite_true, xs]; nlinarith
  have hbl : ∀ a ∈ st.bins, ∀ x ∈ a, x < r := fun a ha x hx => mem_labels S.perm ha hx
  refine checkLin_sound _ _ (val7 Xp r u) (val7_nonneg H (n := r) (fun j hj => by
      by_cases h1 : j + 1 < r
      · simp only [Xp, h1, show j < r by omega, ite_true]; exact xs_anti H (by omega) (by omega)
      · simp only [Xp, show ¬ j + 1 < r by omega, show j < r by omega, ite_true, ite_false]
        exact xs_anti H (by omega) hr')
      (by rw [hXr]; have := k_mul_big H hr'; simp only [xs]; linarith)
      (fun j => by
        by_cases hj : j < k + 1
        · exact (hu_pos j hj).le
        · show (0 : ℝ) ≤ u j; rw [show u j = 0 from if_neg hj])) ?_ hlin
  apply rows7_hold k st r true 0 Xp u hlab
  · intro a ha; rw [hXp a (hbl a ha), sum_xs]; have := S.fit a ha; nlinarith
  · intro a ha; rw [hXp a (S.yl a ha), sum_xs]; have := S.yt a ha; nlinarith
  · intro a ha; rw [hXp a (S.nl a ha), sum_xs]; have := S.nt a ha; nlinarith
  · rw [hXr]; have := k_mul_big H hr'; simp only [xs]; linarith
  · rw [hXr]; have := H.le1 r' hr'; simp only [xs]; nlinarith
  · intro _ j hj
    have hmem := mem_getD hj
    rw [map_append, sum_append, hXp _ (hbl _ hmem), sum_xs]
    simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, hXr]
    have hsl := lsum_sublist H.nonneg (hsub j)
    simp only [u, show j < k + 1 by have := S.len; omega, ite_true]
    nlinarith
  · intro h; simp at h
  · intro _
    have hsum : ∑ j ∈ Finset.range st.bins.length, u j ≤ ∑ j ∈ Finset.range (k + 1), u j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono S.len)
        (fun j hj _ => (hu_pos j (by simpa using hj)).le)
    have htot : ∑ j ∈ Finset.range (k + 1), u j =
        k * lsum s (range r') - (k + 1) * (k - 1 - xs k s r') := by
      have : ∀ j ∈ Finset.range (k + 1), u j = k * lsum s (b'.getD j []) - (k - 1 - xs k s r') :=
        fun j hj => if_pos (Finset.mem_range.mp hj)
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have : ∑ j ∈ Finset.range (k + 1), lsum s (b'.getD j []) = lsum s (range r') := by
        rw [← hl', ← lsum_perm hp', lsum_flatten, ← sum_getD_range (lsum s) b', fsum_eq_lsum]
      rw [this]; simp; ring
    have hvol : lsum s (range (r' + 1)) ≤ lsum s (range N) :=
      lsum_range_mono H.nonneg (by omega)
    rw [lsum_range_succ] at hvol
    rw [hXr]; simp only [xs] at htot ⊢
    nlinarith
  · intro h; simp at h

/-! ### Prices with interval skipping -/

lemma suffixSums_eq : ∀ d : List ℕ, suffixSums d = pricesOf d
  | [] => by simp [suffixSums, pricesOf]
  | x :: d => by rw [suffixSums, pricesOf_cons, suffixSums_eq d]

lemma foldl_min_le (h : List ℕ → ℕ) : ∀ (l : List (List ℕ)) (acc : ℕ),
    l.foldl (fun a f => min a (h f)) acc ≤ acc ∧ ∀ f ∈ l, l.foldl (fun a f => min a (h f)) acc ≤ h f
  | [], acc => by simp
  | g :: l, acc => by
    have ih := foldl_min_le h l (min acc (h g))
    refine ⟨by simp only [List.foldl_cons]; exact ih.1.trans (min_le_left _ _), fun f hf => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ih.1.trans (min_le_right _ _)
    · exact ih.2 f hf

theorem scan7_sound (p : List ℕ) (total n : ℕ) (hp : ∀ i j, i ≤ j → p.getD j 0 ≤ p.getD i 0) :
    ∀ (fuel lo depth cost : ℕ) (active : List (List ℕ)),
      scan7 k n p total fuel lo depth cost active = true →
      ∀ c : List ℕ, c.Pairwise (· ≤ ·) → (∀ x ∈ c, lo ≤ x ∧ x ≤ n) → depth + c.length ≤ k - 1 →
      (∀ g ∈ active, ¬ DomFrom c g depth) →
      k * (cost + (c.map (p.getD · 0)).sum) < total
  | 0, _, _, _, _, h => by simp [scan7] at h
  | fuel + 1, lo, depth, cost, active, h => by
    intro c hc hcb hcl hnd
    rw [scan7.eq_2] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    match c, hc, hcb, hcl, hnd with
    | [], _, _, _, _ => simpa using h0
    | i :: c', hc, hcb, hcl, hnd =>
      have hdep : ¬ k - 1 ≤ depth := by simp at hcl; omega
      have hgo := hrest.resolve_left hdep
      have hi := hcb i (by simp)
      rw [pairwise_cons] at hc
      -- the loop over first indices
      have key : ∀ (g i0 : ℕ), scan7.go k n p total fuel depth cost active g i0 = true →
          i0 ≤ i → k * (cost + ((i :: c').map (p.getD · 0)).sum) < total := by
        intro g
        induction g with
        | zero => intro i0 h; simp [scan7.go] at h
        | succ g ihg =>
          intro i0 h hi0
          rw [scan7.go] at h
          split_ifs at h with h1 h2
          · omega
          · -- bound at i0 covers everything from i0 on
            have hsum : ((i :: c').map (p.getD · 0)).sum ≤ (k - 1 - depth) * p.getD i0 0 := by
              have hle : ∀ x ∈ i :: c', p.getD x 0 ≤ p.getD i0 0 := by
                intro x hx
                rcases mem_cons.mp hx with rfl | hx
                · exact hp _ _ hi0
                · exact hp _ _ (hi0.trans (hc.1 x hx))
              have := List.sum_le_length_nsmul ((i :: c').map (p.getD · 0)) (p.getD i0 0)
                (by simpa using hle)
              simp only [length_map, smul_eq_mul] at this
              exact this.trans (Nat.mul_le_mul_right _ (by simp at hcl ⊢; omega))
            calc k * (cost + ((i :: c').map (p.getD · 0)).sum)
                ≤ k * (cost + (k - 1 - depth) * p.getD i0 0) := by gcongr
              _ < total := h2
          · simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
            obtain ⟨hb, hnext⟩ := h
            set live := active.filter fun f => decide (depth < f.length) && decide (i0 ≤ f.getD depth 0)
            set next := live.foldl (fun acc f => min acc (f.getD depth 0 + 1)) (n + 1)
            have hnl := (foldl_min_le (fun f => f.getD depth 0 + 1) live (n + 1)).2
            by_cases hin : i < next
            · have hlive : ∀ f ∈ live, f ∈ active ∧ depth < f.length ∧ i ≤ f.getD depth 0 := by
                intro f hf
                have h3 := hnl f hf
                simp only [live, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hf
                exact ⟨hf.1, hf.2.1, by omega⟩
              rcases hb with ⟨f, hf, hflen⟩ | hrec
              · obtain ⟨hfa, hfd, hfi⟩ := hlive f hf
                exact absurd ⟨by simp; omega, fun t ht htf => by
                  have : t = depth := by omega
                  subst this; simpa using hfi⟩ (hnd f hfa)
              · have := scan7_sound p total n hp fuel i0 (depth + 1) (cost + p.getD i0 0) live hrec
                  c' hc.2 (fun x hx => ⟨hi0.trans (hc.1 x hx), (hcb x (by simp [hx])).2⟩)
                  (by simp at hcl; omega) (by
                    intro f hf hdom
                    obtain ⟨hfa, hfd, hfi⟩ := hlive f hf
                    refine hnd f hfa ⟨by have := hdom.1; simp; omega, fun t ht htf => ?_⟩
                    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                    · simpa using hfi
                    · have := hdom.2 t (by omega) htf
                      rw [show t - depth = (t - (depth + 1)) + 1 by omega]; simpa using this)
                have hpi := hp _ _ hi0
                simp only [map_cons, sum_cons] at this ⊢
                calc k * (cost + (p.getD i 0 + (c'.map (p.getD · 0)).sum))
                    ≤ k * (cost + p.getD i0 0 + (c'.map (p.getD · 0)).sum) := by
                      apply Nat.mul_le_mul_left; omega
                  _ < total := this
            · exact ihg next hnext (by omega)
      exact key (n + 2) lo hgo hi.1

theorem price7_sound (H : Hyp k N s) {st : St7} {n : ℕ} (R : R7 k N s st n) {w : List ℕ}
    (h : price7 k st n w = true) : False := by
  simp only [price7, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hmass⟩, hscan⟩ := h
  rw [suffixSums_eq] at hmass hscan
  set p := pricesOf w with hpdef
  have hplen : p.length = n + 1 := by rw [hpdef, length_pricesOf, hd]
  set mass := p.sum
  have hk := kpos H
  have hbl : ∀ a ∈ st.bins, ∀ x ∈ a, x < st.r := fun a ha x hx => mem_labels R.perm ha hx
  have hforb : ∀ g ∈ st.no ++ st.bins.map (· ++ [st.r]), 1 < lsum s g ∧ ∀ x ∈ g, x < N := by
    intro g hg
    rcases mem_append.mp hg with hg | hg
    · exact ⟨R.nt g hg, fun x hx => by have := R.nl g hg x hx; have := R.nN; omega⟩
    · simp only [mem_map] at hg
      obtain ⟨a, ha, rfl⟩ := hg
      refine ⟨by simpa using R.rej a ha, fun x hx => ?_⟩
      simp at hx; rcases hx with hx | rfl
      · have := hbl a ha x hx; have := R.rn; have := R.nN; omega
      · have := R.rn; have := R.nN; omega
  let q : Fin (n + 1) → ℝ := fun i => (p.getD i 0 : ℝ)
  have hfit : ∀ P : Multiset (Fin (n + 1)), Fits (fun i : Fin (n + 1) => s i) P →
      load q P ≤ ((mass : ℝ) - 1) / k := by
    intro P hP
    let c := (P.map Fin.val).sort (· ≤ ·)
    have hc : ∀ f : ℕ → ℝ, (c.map f).sum = (P.map (fun i : Fin (n + 1) => f i)).sum := by
      intro f
      have : ((c : Multiset ℕ).map f).sum = (c.map f).sum := by simp
      rw [← this, Multiset.sort_eq, Multiset.map_map]; rfl
    have hcmem : ∀ x ∈ c, x ≤ n := by
      intro x hx; rw [Multiset.mem_sort, Multiset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx; omega
    have hcs : lsum s c ≤ 1 := by unfold lsum; rw [hc]; exact hP
    have hclen : c.length ≤ k - 1 := by
      by_contra hcon
      exact absurd hcs (not_le.mpr (one_lt_lsum H (fun x hx => by
        have := hcmem x hx; have := R.nN; omega) (by omega)))
    have hlt : k * (0 + (c.map (p.getD · 0)).sum) < mass := by
      refine scan7_sound p mass n (fun i j hij => pricesOf_anti w hij) (k + 1) 0 0 0 _ hscan c
        (Multiset.pairwise_sort _ _) (fun x hx => ⟨Nat.zero_le _, hcmem x hx⟩) (by omega) ?_
      intro g hg hdom
      have ⟨hg1, hg2⟩ := hforb g hg
      have := domFrom_le H c g hdom hg2
      linarith
    rw [zero_add] at hlt
    have h2 : (k : ℝ) * (((c.map (p.getD · 0)).sum : ℕ) : ℝ) + 1 ≤ (mass : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hload : load q P = (((c.map (p.getD · 0)).sum : ℕ) : ℝ) := by
      unfold load
      rw [Nat.cast_list_sum, List.map_map, hc]; rfl
    rw [hload, le_div_iff₀ hk]; linarith
  have hM : (0 : ℝ) ≤ ((mass : ℝ) - 1) / k := by
    apply div_nonneg _ hk.le; have : (1 : ℝ) ≤ mass := by exact_mod_cast hmass
    linarith
  have hb := price_bound (fun i : Fin (n + 1) => s i) hM q (fun i => by positivity) hfit
    (H.lp (n + 1) (by have := R.nN; omega))
  have hsum : ∑ i, q i = (mass : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((p.getD i 0 : ℕ) : ℝ)), ← hplen, sum_getD_fin]
  rw [hsum, div_mul_cancel₀ _ hk.ne'] at hb
  linarith

end Mirup.Seven
