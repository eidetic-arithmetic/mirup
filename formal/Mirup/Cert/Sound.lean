import Mirup.Cert.Rows

/-!
# Soundness of the comparison-tree checker

`checkTree_sound`: if `checkTree k T = true`, every sorted instance of items larger than `1/k`
with LP at most `k` packs into `k + 1` bins.
-/

namespace Mirup.Cert

open List

variable {k N : ℕ} {s : ℕ → ℝ}

lemma lsum_congr {v : ℕ → ℝ} {l : List ℕ} (h : ∀ x ∈ l, v x = s x) : lsum v l = lsum s l := by
  unfold lsum; congr 1; exact List.map_congr_left h

lemma sum_getD_range (f : List ℕ → ℝ) : ∀ b : List (List ℕ),
    ((List.range b.length).map (fun j => f (b.getD j []))).sum = (b.map f).sum
  | [] => by simp
  | a :: b => by
      rw [length_cons, List.range_succ_eq_map, map_cons, map_map, sum_cons]
      simp only [Function.comp_def, Nat.succ_eq_add_one, getD_cons_succ, getD_cons_zero, map_cons,
        sum_cons]
      rw [sum_getD_range f b]

lemma lsum_vol (v : ℕ → ℝ) (n : ℕ) : ∀ m : ℕ,
    lsum v ((List.range (m + 1)).map (n + ·)) =
      v n + ((List.range m).map (fun j => v (n + 1 + j))).sum
  | 0 => by simp [lsum]
  | m + 1 => by
      rw [List.range_succ, map_append, lsum_append, lsum_vol v n m, List.range_succ, map_append,
        sum_append]
      simp [lsum]; ring_nf

/-- The volume bound at a state whose `k+1` bins partition `0..r-1`, with `t = s r`. -/
lemma vol_bound (H : Hyp k N s) {r : ℕ} (hr : r < N) {b : List (List ℕ)}
    (hp : b.flatten.Perm (range r)) (hlen : b.length = k + 1) :
    s r + ((List.range (k + 1)).map (fun j => lsum s (b.getD j []))).sum ≤ k := by
  rw [← hlen, sum_getD_range, ← lsum_flatten, lsum_perm hp]
  have := lsum_range_mono H.nonneg (show r + 1 ≤ N by omega)
  rw [lsum_range_succ] at this; linarith [H.vol]

lemma mem_getD {b : List (List ℕ)} {j : ℕ} (hj : j < b.length) : b.getD j [] ∈ b := by
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem hj]; simp

lemma length_eq_of_perm {b : List (List ℕ)} {r : ℕ} (hp : b.flatten.Perm (range r)) :
    (b.map List.length).sum = r := by
  rw [← List.length_flatten, hp.length_eq, length_range]

/-- The volume fact at the last explicit item `n`, strengthened by `dummy` further items. -/
def VolFact (k : ℕ) (s : ℕ → ℝ) (n dummy : ℕ) : Prop :=
  if 0 < dummy then (k : ℝ) * lsum s (range (n + 1)) < (k : ℝ) * k - dummy
  else (k : ℝ) * lsum s (range (n + 1)) ≤ (k : ℝ) * k

lemma range_split {r m : ℕ} (h : r ≤ m) : range m = range r ++ List.range' r (m - r) := by
  rw [List.range_eq_range', List.range_eq_range']
  have := List.range'_append (s := 0) (m := r) (n := m - r) (step := 1)
  simp only [zero_add, one_mul] at this
  rw [this]; congr 1; omega

lemma lsum_tail_big (H : Hyp k N s) : ∀ (a m : ℕ), m + a ≤ N →
    (a : ℝ) ≤ k * lsum s (List.range' m a) ∧ (0 < a → (a : ℝ) < k * lsum s (List.range' m a))
  | 0, m, _ => by simp
  | a + 1, m, h => by
    have hk : (0 : ℝ) < k := by have := H.hk; exact_mod_cast (by omega : 0 < k)
    have hm := H.big m (by omega)
    rw [one_div, inv_lt_iff_one_lt_mul₀ hk] at hm
    have ih := (lsum_tail_big H a (m + 1) (by omega)).1
    rw [List.range'_succ, lsum_cons]
    push_cast
    constructor <;> [skip; intro _] <;> nlinarith

/-- The volume fact holds when the true number of items after `n` is `a ≥ dummy`
(with equality required only when `dummy = 0`… any `a` works then). -/
lemma volFact_of_tail (H : Hyp k N s) {n dummy : ℕ} (hn : n < N) (hd : dummy ≤ N - (n + 1)) :
    VolFact k s n dummy := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsplit : lsum s (range N) = lsum s (range (n + 1)) + lsum s (List.range' (n + 1) (N - (n + 1))) := by
    rw [range_split (show n + 1 ≤ N by omega), lsum_append]
  have ⟨h1, h2⟩ := lsum_tail_big H (N - (n + 1)) (n + 1) (by omega)
  have hv : (k : ℝ) * lsum s (range N) ≤ k * k := by
    have := H.vol; nlinarith
  unfold VolFact
  split_ifs with hd0
  · have : ((N - (n + 1) : ℕ) : ℝ) ≥ dummy := by exact_mod_cast hd
    have h2' := h2 (by omega)
    rw [hsplit] at hv; nlinarith
  · have := lsum_nonneg H.nonneg (List.range' (n + 1) (N - (n + 1)))
    rw [hsplit] at hv; nlinarith

/-- A linear certificate at an actual rejection state (rejected item `r`, explicit items through
`n`) is impossible. -/
theorem lin_rej_sound (H : Hyp k N s) {r n dummy : ℕ} {b F G : List (List ℕ)} {c : List ℕ}
    (hr : r ≤ n) (hn : n < N) (hp : b.flatten.Perm (range r)) (hlen : b.length = k + 1)
    (hF : ∀ f ∈ F, lsum s f ≤ 1) (hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n)
    (hG : ∀ g ∈ G, 1 < lsum s g) (hGl : ∀ g ∈ G, ∀ x ∈ g, x ≤ n)
    (hrej : ∀ a ∈ b, 1 < lsum s a + s r) (hvol : VolFact k s n dummy)
    (h : linOK k n b F G true dummy c = true) : False := by
  simp only [linOK, Bool.and_eq_true] at h
  have hR := length_eq_of_perm hp
  let v : ℕ → ℝ := fun i => if i ≤ n then s i else lsum s (b.getD (i - (n + 1)) [])
  have hvs : ∀ l : List ℕ, (∀ x ∈ l, x ≤ n) → lsum v l = lsum s l :=
    fun l hl => lsum_congr fun x hx => by simp [v, hl x hx]
  have hbl : ∀ a ∈ b, ∀ x ∈ a, x < r := fun a ha x hx => mem_labels hp ha hx
  have hvu : ∀ j, v (n + 1 + j) = lsum s (b.getD j []) := fun j => by
    simp [v, show ¬ n + 1 + j ≤ n by omega]
  refine checkLin_sound _ _ v (fun i => by
      simp only [v]; split_ifs
      · exact H.nonneg i
      · exact lsum_nonneg H.nonneg _) ?_ h.2
  apply rows_hold
  · intro i hi; simp only [v, show i + 1 ≤ n by omega, show i ≤ n by omega, ite_true]
    exact H.anti i (i + 1) (by omega) (by omega)
  · intro f hf; rw [hvs f (hFl f hf)]; exact hF f hf
  · exact hFl
  · intro g hg; rw [hvs g (hGl g hg)]; exact hG g hg
  · exact hGl
  · have := H.big n hn; have hk : (0 : ℝ) < k := by have := H.hk; exact_mod_cast (by omega : 0 < k)
    simp only [v, le_refl, ite_true]; rw [one_div, inv_lt_iff_one_lt_mul₀ hk] at this; linarith
  · intro a ha x hx; have := hbl a ha x hx; omega
  · rw [hR]; exact hr
  · intro j hj; rw [hvu, hvs _ (fun x hx => by have := hbl _ (mem_getD hj) x hx; omega)]
  · intro j hj; rw [hvu, hR]; simp only [v, hr, ite_true]
    have := hrej _ (mem_getD (by omega : j < b.length)); linarith
  · rw [hR]
    have hsp : List.range' r (n + (k + 1) + 1 - r) =
        List.range' r (n + 1 - r) ++ (List.range (k + 1)).map (n + 1 + ·) := by
      have := List.range'_append (s := r) (m := n + 1 - r) (n := k + 1) (step := 1)
      rw [show r + 1 * (n + 1 - r) = n + 1 by omega] at this
      rw [show n + (k + 1) + 1 - r = (n + 1 - r) + (k + 1) by omega, ← this]
      simp only [List.range'_eq_map_range]
    have hlow : lsum v (List.range' r (n + 1 - r)) = lsum s (List.range' r (n + 1 - r)) :=
      hvs _ (fun x hx => by rw [List.mem_range'_1] at hx; omega)
    have htot : lsum v (List.range' r (n + (k + 1) + 1 - r)) = lsum s (range (n + 1)) := by
      rw [hsp, lsum_append, hlow, range_split (show r ≤ n + 1 by omega), lsum_append]
      have : lsum v ((List.range (k + 1)).map (n + 1 + ·)) = lsum s (range r) := by
        unfold lsum; rw [List.map_map]
        rw [show (v ∘ (n + 1 + ·)) = fun j => lsum s (b.getD j []) from funext hvu]
        rw [← hlen, sum_getD_range, ← lsum_flatten, lsum_perm hp]; rfl
      rw [this]; ring
    rw [htot]; exact hvol
  · intro _ a ha
    have hl : ∀ x ∈ a ++ [(b.map List.length).sum], x ≤ n := by
      intro x hx; simp only [mem_append, mem_singleton] at hx; rcases hx with hx | rfl
      · have := hbl a ha x hx; omega
      · rw [hR]; exact hr
    rw [hvs _ hl, hR]; simp only [lsum_append, lsum_cons, lsum_nil]; linarith [hrej a ha]

/-! ### Price leaves -/

lemma pricesOf_cons (x : ℕ) (d : List ℕ) : pricesOf (x :: d) = (x :: d).sum :: pricesOf d := by
  unfold pricesOf
  rw [List.tails_cons, List.dropLast_cons_of_ne_nil (by cases d <;> simp)]
  rfl

lemma getD_pricesOf : ∀ (d : List ℕ) (i : ℕ), (pricesOf d).getD i 0 = (d.drop i).sum
  | [], i => by simp [pricesOf]
  | x :: d, 0 => by simp [pricesOf_cons]
  | x :: d, i + 1 => by rw [pricesOf_cons, List.getD_cons_succ, getD_pricesOf d i]; simp

lemma length_pricesOf : ∀ d : List ℕ, (pricesOf d).length = d.length
  | [] => by simp [pricesOf]
  | x :: d => by simp [pricesOf_cons, length_pricesOf d]

lemma pricesOf_anti (d : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (pricesOf d).getD j 0 ≤ (pricesOf d).getD i 0 := by
  rw [getD_pricesOf, getD_pricesOf]
  have : d.drop j = (d.drop i).drop (j - i) := by rw [List.drop_drop]; congr 1; omega
  rw [this]; exact (List.drop_sublist _ _).sum_le_sum (by simp)

/-- `c`, placed from position `depth`, dominates `g` at positions `depth, depth+1, …`. -/
def DomFrom (c g : List ℕ) (depth : ℕ) : Prop :=
  g.length ≤ depth + c.length ∧ ∀ t, depth ≤ t → t < g.length → c.getD (t - depth) 0 ≤ g.getD t 0

lemma scan_sound (p : List ℕ) (mass n : ℕ) (hp : ∀ i j, i ≤ j → p.getD j 0 ≤ p.getD i 0) :
    ∀ (fuel first depth cost : ℕ) (active : List (List ℕ)),
      scan k n p mass fuel first depth cost active = true →
      ∀ c : List ℕ, c.Pairwise (· ≤ ·) → (∀ x ∈ c, first ≤ x ∧ x ≤ n) → depth + c.length ≤ k - 1 →
      (∀ g ∈ active, ¬ DomFrom c g depth) →
      k * (cost + (c.map (p.getD · 0)).sum) < mass
  | 0, _, _, _, _, h => by simp [scan] at h
  | fuel + 1, first, depth, cost, active, h => by
    intro c hc hcb hcl hnd
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨h0, hall⟩ := h
    match c, hc, hcb, hcl, hnd with
    | [], _, _, _, _ => simpa using h0
    | i :: c', hc, hcb, hcl, hnd =>
      have hi := hcb i (by simp)
      rw [pairwise_cons] at hc
      rcases hall i (by rw [List.mem_range'_1]; omega) with hb | ⟨g, hg, hglen⟩ | hrec
      · -- the bound covers every completion starting at `i`
        have hsum : (((i :: c').map (p.getD · 0)).sum) ≤ (k - 1 - depth) * p.getD i 0 := by
          have : ∀ x ∈ c', p.getD x 0 ≤ p.getD i 0 := fun x hx => hp i x (hc.1 x hx)
          have h1 : (c'.map (p.getD · 0)).sum ≤ c'.length * p.getD i 0 := by
            have := List.sum_le_length_nsmul (c'.map (p.getD · 0)) (p.getD i 0)
              (by simpa using this)
            simpa using this
          simp only [map_cons, sum_cons, length_cons] at hcl ⊢
          calc p.getD i 0 + (c'.map (p.getD · 0)).sum ≤ (1 + c'.length) * p.getD i 0 := by
                rw [add_mul, one_mul]; omega
            _ ≤ (k - 1 - depth) * p.getD i 0 := Nat.mul_le_mul_right _ (by omega)
        calc k * (cost + ((i :: c').map (p.getD · 0)).sum)
            ≤ k * (cost + (k - 1 - depth) * p.getD i 0) := by gcongr
          _ < mass := hb
      · -- some nonfit is already dominated
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hg
        refine absurd ?_ (hnd g hg.1)
        refine ⟨by simp; omega, fun t ht htg => ?_⟩
        have : t = depth := by omega
        subst this; simpa using hg.2.2
      · have := scan_sound p mass n hp fuel i (depth + 1) (cost + p.getD i 0) _ hrec c' hc.2
          (fun x hx => ⟨hc.1 x hx, (hcb x (by simp [hx])).2⟩) (by simp at hcl; omega) (by
            intro g hg hdom
            simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hg
            refine hnd g hg.1 ⟨by have := hdom.1; simp; omega, fun t ht htg => ?_⟩
            rcases Nat.eq_or_lt_of_le ht with rfl | hlt
            · simpa using hg.2.2
            · have := hdom.2 t (by omega) htg
              rw [show t - depth = (t - (depth + 1)) + 1 by omega]; simpa using this)
        simp only [map_cons, sum_cons]; linarith

lemma domFrom_le (H : Hyp k N s) : ∀ (c g : List ℕ), DomFrom c g 0 → (∀ x ∈ g, x < N) →
    lsum s g ≤ lsum s c
  | c, [], _, _ => by simpa using lsum_nonneg H.nonneg c
  | [], x :: g, h, _ => by simp [DomFrom] at h
  | y :: c, x :: g, h, hg => by
      have hyx : y ≤ x := by simpa using h.2 0 (le_refl _) (by simp)
      have h' : DomFrom c g 0 := ⟨by have := h.1; simp at this ⊢; omega, fun t _ htg => by
        simpa using h.2 (t + 1) (by omega) (by simp; omega)⟩
      have := domFrom_le H c g h' (fun z hz => hg z (by simp [hz]))
      have hxy := H.anti y x hyx (hg x (by simp))
      simp only [lsum_cons]; linarith

lemma sum_getD_fin (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℕ) : ℝ) = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [length_cons, Finset.sum_range_succ']
    simp only [getD_cons_succ, getD_cons_zero, ih, sum_cons]; push_cast; ring

theorem price_sound (H : Hyp k N s) {n : ℕ} (hn : n < N) {G : List (List ℕ)}
    (hG : ∀ g ∈ G, 1 < lsum s g) (hGl : ∀ g ∈ G, ∀ x ∈ g, x ≤ n) {d : List ℕ}
    (h : priceOK k n G d = true) : False := by
  simp only [priceOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hmass⟩, hscan⟩ := h
  set p := pricesOf d with hpdef
  have hplen : p.length = n + 1 := by rw [hpdef, length_pricesOf, hd]
  set mass := p.sum
  have hk : (0 : ℝ) < k := by have := H.hk; exact_mod_cast (by omega : 0 < k)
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
      exact absurd hcs (not_le.mpr (one_lt_lsum H (fun x hx => by have := hcmem x hx; omega)
        (by omega)))
    have hlt : k * (0 + (c.map (p.getD · 0)).sum) < mass := by
      refine scan_sound p mass n (fun i j hij => pricesOf_anti d hij) (k + 1) 0 0 0 G hscan c
        (Multiset.pairwise_sort _ _) (fun x hx => ⟨Nat.zero_le _, hcmem x hx⟩) (by omega) ?_
      intro g hg hdom
      have := domFrom_le H c g hdom (fun x hx => by have := hGl g hg x hx; omega)
      linarith [hG g hg]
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
    (H.lp (n + 1) (by omega))
  have hsum : ∑ i, q i = (mass : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((p.getD i 0 : ℕ) : ℝ)), ← hplen, sum_getD_fin]
  rw [hsum, div_mul_cancel₀ _ hk.ne'] at hb
  linarith

/-! ### Packing leaves with dummy copies of the rejected item -/

/-- Replace one occurrence of `x` by a label `y` that is no larger. -/
lemma subst_one (H : Hyp k N s) {x y : ℕ} (hxy : s y ≤ s x) :
    ∀ (b : List (List ℕ)) (L : List ℕ), b.flatten.Perm (x :: L) → (∀ a ∈ b, lsum s a ≤ 1) →
      ∃ b' : List (List ℕ), b'.flatten.Perm (y :: L) ∧ (∀ a ∈ b', lsum s a ≤ 1) ∧
        b'.length = b.length
  | [], L, hp, _ => by simp at hp
  | a :: bs, L, hp, hf => by
    by_cases hxa : x ∈ a
    · have ha : a.Perm (x :: a.erase x) := List.perm_cons_erase hxa
      refine ⟨(y :: a.erase x) :: bs, ?_, ?_, by simp⟩
      · have h1 : (x :: (a.erase x ++ bs.flatten)).Perm (x :: L) :=
          ((ha.append_right bs.flatten).symm.trans (by simpa using hp))
        simpa using (h1.cons_inv).cons y
      · intro c hc
        rcases mem_cons.mp hc with rfl | hc
        · have hsum : lsum s a = s x + lsum s (a.erase x) := by
            rw [lsum_perm ha]; simp
          have := hf a (by simp); simp only [lsum_cons]; linarith
        · exact hf c (by simp [hc])
    · have hxbs : x ∈ bs.flatten := by
        have : x ∈ (a :: bs).flatten := hp.symm.subset (by simp)
        simp only [flatten_cons, mem_append] at this
        exact this.resolve_left hxa
      have hbs : bs.flatten.Perm (x :: bs.flatten.erase x) := List.perm_cons_erase hxbs
      obtain ⟨bs', hp', hf', hl'⟩ := subst_one H hxy bs _ hbs (fun c hc => hf c (by simp [hc]))
      refine ⟨a :: bs', ?_, ?_, by simp [hl']⟩
      · have hL : (a ++ bs.flatten.erase x).Perm L := by
          have : (x :: (a ++ bs.flatten.erase x)).Perm (x :: L) :=
            (List.perm_middle.symm.trans ((hbs.symm.append_left a))).trans (by simpa using hp)
          exact this.cons_inv
        simp only [flatten_cons]
        exact ((hp'.append_left a).trans List.perm_middle).trans (hL.cons y)
      · intro c hc
        rcases mem_cons.mp hc with rfl | hc
        · exact hf c (by simp)
        · exact hf' c hc

lemma dummies_pack (H : Hyp k N s) {n d : ℕ} (hN : N = n + 1 + d) {cells : List (List ℕ)}
    (hc : cells.flatten.Perm (range (n + 1) ++ List.replicate d n))
    (hfit : ∀ a ∈ cells, lsum s a ≤ 1) (hlen : cells.length ≤ k + 1) : Packed k N s := by
  have key : ∀ t ≤ d, ∃ b : List (List ℕ),
      b.flatten.Perm (range (n + 1 + t) ++ List.replicate (d - t) n) ∧
      (∀ a ∈ b, lsum s a ≤ 1) ∧ b.length = cells.length := by
    intro t
    induction t with
    | zero => intro _; exact ⟨cells, by simpa using hc, hfit, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨b, hp, hf, hl⟩ := ih (by omega)
      have hp2 : b.flatten.Perm (n :: (range (n + 1 + t) ++ List.replicate (d - (t + 1)) n)) := by
        refine hp.trans ?_
        rw [show d - t = (d - (t + 1)) + 1 by omega, List.replicate_succ]
        exact List.perm_middle
      obtain ⟨b', hp', hf', hl'⟩ := subst_one H (x := n) (y := n + 1 + t)
        (H.anti n (n + 1 + t) (by omega) (by omega)) b _ hp2 hf
      refine ⟨b', ?_, hf', by rw [hl', hl]⟩
      refine hp'.trans ?_
      rw [show n + 1 + (t + 1) = (n + 1 + t) + 1 by ring, List.range_succ, List.append_assoc]
      exact List.perm_middle.symm
  obtain ⟨b, hp, hf, hl⟩ := key d le_rfl
  exact ⟨b, by simpa [hN] using hp, hf, by omega⟩

/-! ### Rejection branches -/

lemma final_lin {fuel : ℕ} {node : J} {c : List ℕ} (hc : node.lin? = some c) (n : ℕ)
    (b F G : List (List ℕ)) (dummy : ℕ) (tk : Bool) :
    final k (fuel + 1) node n b F G dummy tk = linOK k n b F G true dummy c := by
  unfold J.lin? at hc
  split at hc
  · rename_i rest; simp [final, hc]
  · simp at hc

theorem final_sound (H : Hyp k N s) : ∀ (fuel : ℕ) (node : J) (r n : ℕ) (b F G : List (List ℕ))
    (dummy : ℕ) (tk : Bool),
    final k fuel node n b F G dummy tk = true → r ≤ n → n < N → b.flatten.Perm (range r) →
    b.length = k + 1 →
    (∀ f ∈ F, lsum s f ≤ 1) → (∀ f ∈ F, ∀ x ∈ f, x ≤ n) →
    (∀ g ∈ G, 1 < lsum s g) → (∀ g ∈ G, ∀ x ∈ g, x ≤ n) →
    (∀ a ∈ b, 1 < lsum s a + s r) → VolFact k s n dummy → (tk = true → N = n + 1 + dummy) →
    Packed k N s
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [final] at h
  | fuel + 1, node, r, n, b, F, G, dummy, tk, h, hr, hn, hp, hlen, hF, hFl, hG, hGl, hrej, hvol,
      htk => by
    unfold final at h
    split at h
    · split at h
      · exact (lin_rej_sound H hr hn hp hlen hF hFl hG hGl hrej hvol h).elim
      · simp at h
    · split at h
      · exact (price_sound H hn hG hGl h).elim
      · simp at h
    · rename_i pj yes no
      split at h
      · rename_i p hpj
        simp only [validTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        have hpn := h.1.1.1.2
        have hy := h.1.2
        have hno := h.2
        have hpn' : ∀ x ∈ p, x ≤ n := fun x hx => by simpa using hpn x hx
        by_cases hfit : lsum s p ≤ 1
        · exact final_sound H fuel yes r n b (F ++ [p]) G dummy tk hy hr hn hp hlen
            (by intro f hf; rcases mem_append.mp hf with hf | hf
                · exact hF f hf
                · simp at hf; subst hf; exact hfit)
            (by intro f hf x hx; rcases mem_append.mp hf with hf | hf
                · exact hFl f hf x hx
                · simp at hf; subst hf; exact hpn' x hx) hG hGl hrej hvol htk
        · exact final_sound H fuel no r n b F (G ++ [p]) dummy tk hno hr hn hp hlen hF hFl
            (by intro g hg; rcases mem_append.mp hg with hg | hg
                · exact hG g hg
                · simp at hg; subst hg; exact not_le.mp hfit)
            (by intro g hg x hx; rcases mem_append.mp hg with hg | hg
                · exact hGl g hg x hx
                · simp at hg; subst hg; exact hpn' x hx) hrej hvol htk
      · simp at h
    · rename_i cj proofs
      split at h
      · rename_i cells hcells
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨htk', hcl⟩, hpl⟩, hsort⟩, hall⟩ := h
        have hN := htk htk'
        have hperm : cells.flatten.Perm (range (n + 1) ++ List.replicate dummy n) := by
          rw [← hsort]; exact (List.mergeSort_perm _ _).symm
        have hlab : ∀ a ∈ cells, ∀ x ∈ a, x ≤ n := by
          intro a ha x hx
          have : x ∈ cells.flatten := mem_flatten.mpr ⟨a, ha, hx⟩
          have := hperm.subset this
          simp [List.mem_replicate] at this; omega
        refine dummies_pack H hN hperm ?_ (by omega)
        intro a ha
        obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha
        have hpi : i < proofs.length := by omega
        have hz : (cells[i], proofs[i]) ∈ cells.zip proofs := by
          rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
        have hpr := hall _ hz
        simp only at hpr
        split at hpr
        · rename_i c hc
          by_contra hnf
          exact lin_rej_sound H hr hn hp hlen hF hFl
            (G := G ++ [cells[i]])
            (by intro g hg; rcases mem_append.mp hg with hg | hg
                · exact hG g hg
                · simp at hg; subst hg; exact not_le.mp hnf)
            (by intro g hg x hx; rcases mem_append.mp hg with hg | hg
                · exact hGl g hg x hx
                · simp at hg; subst hg; exact hlab _ ha x hx) hrej hvol hpr
        · simp at hpr
      · simp at h
    · simp at h

/-- The refined rejection record. `n` is the rejected item. -/
theorem rejOK_sound (H : Hyp k N s) {n : ℕ} {b F GG : List (List ℕ)} {fail : J}
    (h : rejOK k n b F GG fail = true) (hn : n < N) (hp : b.flatten.Perm (range n))
    (hlen : b.length = k + 1)
    (hF : ∀ f ∈ F, lsum s f ≤ 1) (hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n)
    (hG : ∀ g ∈ GG, 1 < lsum s g) (hGl : ∀ g ∈ GG, ∀ x ∈ g, x ≤ n)
    (hrej : ∀ a ∈ b, 1 < lsum s a + s n) : Packed k N s := by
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
        refine final_sound H 100000 _ n (n + a) b F GG 0 true hf (by omega) (by omega) hp hlen hF
          (fun f hf x hx => by have := hFl f hf x hx; omega) hG
          (fun g hg x hx => by have := hGl g hg x hx; omega) hrej
          (volFact_of_tail H (by omega) (by simp)) (fun _ => by omega)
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
        exact final_sound H 100000 _ n n b F GG a true hf le_rfl hn hp hlen hF hFl hG hGl hrej
          (volFact_of_tail H hn (by omega)) (fun _ => by omega)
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
  · exact final_sound H 100000 fail n n b F GG 0 false h le_rfl hn hp hlen hF hFl hG hGl hrej
      (volFact_of_tail H hn (by omega)) (by simp)

/-! ### Prefix states -/

/-- Semantic invariant of a prefix state. -/
structure St (k N : ℕ) (s : ℕ → ℝ) (n : ℕ) (b F G : List (List ℕ)) : Prop where
  le : n ≤ N
  perm : b.flatten.Perm (range n)
  fit : ∀ a ∈ b, lsum s a ≤ 1
  len : b.length ≤ k + 1
  Ft : ∀ f ∈ F, lsum s f ≤ 1
  Gt : ∀ g ∈ G, 1 < lsum s g
  Fl : ∀ f ∈ F, ∀ x ∈ f, x < n
  Gl : ∀ g ∈ G, ∀ x ∈ g, x < n

/-- A linear certificate at a prefix rules out every continuation that rejects. -/
theorem lin_prefix_sound (H : Hyp k N s) {n : ℕ} {b F G : List (List ℕ)} {c : List ℕ}
    (S : St k N s n b F G) (h : linOK k n b F G false 0 c = true) : Packed k N s := by
  rcases future H (N - n) n b rfl S.le S.perm S.fit S.len with hp | ⟨r, b', hnr, hr, hp', hf',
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

lemma St.place (H : Hyp k N s) {n : ℕ} {b F G : List (List ℕ)} (S : St k N s n b F G) (hn : n < N)
    {G' : List (List ℕ)} (hG't : ∀ g ∈ G', 1 < lsum s g) (hG'l : ∀ g ∈ G', ∀ x ∈ g, x < n + 1)
    {j : ℕ} (hj : j < b.length) (hfit : lsum s b[j] + s n ≤ 1) :
    St k N s (n + 1) (b.set j (b[j] ++ [n])) (F ++ [b[j] ++ [n]]) G' where
  le := hn
  perm := by rw [range_succ]; exact (flatten_set_perm n b j hj).trans (S.perm.append_right _)
  fit := by
    intro a ha; rcases mem_or_eq_of_mem_set ha with ha | rfl
    · exact S.fit a ha
    · simpa using hfit
  len := by simpa using S.len
  Ft := by
    intro f hf; rcases mem_append.mp hf with hf | hf
    · exact S.Ft f hf
    · simp at hf; subst hf; simpa using hfit
  Gt := hG't
  Fl := by
    intro f hf x hx; rcases mem_append.mp hf with hf | hf
    · have := S.Fl f hf x hx; omega
    · simp at hf; subst hf; simp at hx; rcases hx with hx | rfl
      · have := mem_labels S.perm (getElem_mem hj) hx; omega
      · omega
  Gl := hG'l

lemma St.fresh (H : Hyp k N s) {n : ℕ} {b F G : List (List ℕ)} (S : St k N s n b F G) (hn : n < N)
    {G' : List (List ℕ)} (hG't : ∀ g ∈ G', 1 < lsum s g) (hG'l : ∀ g ∈ G', ∀ x ∈ g, x < n + 1)
    (hlen : b.length < k + 1) : St k N s (n + 1) (b ++ [[n]]) (F ++ [[n]]) G' where
  le := hn
  perm := by rw [range_succ]; simpa using S.perm.append_right [n]
  fit := by
    intro a ha; rcases mem_append.mp ha with ha | ha
    · exact S.fit a ha
    · simp at ha; subst ha; simpa using H.le1 n hn
  len := by simp; omega
  Ft := by
    intro f hf; rcases mem_append.mp hf with hf | hf
    · exact S.Ft f hf
    · simp at hf; subst hf; simpa using H.le1 n hn
  Gt := hG't
  Fl := by
    intro f hf x hx; rcases mem_append.mp hf with hf | hf
    · have := S.Fl f hf x hx; omega
    · simp at hf; subst hf; simp at hx; omega
  Gl := hG'l

theorem loop_sound (H : Hyp k N s)
    (rec : J → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool)
    (hrec : ∀ c n' b' F' G', rec c n' b' F' G' = true → St k N s n' b' F' G' → Packed k N s)
    {n : ℕ} {b F G₀ : List (List ℕ)} (S : St k N s n b F G₀) (hn : n < N) :
    ∀ (d j : ℕ) (G : List (List ℕ)) (cs : List J), b.length - j = d →
      loop k rec n b F j G cs = true →
      (∀ g ∈ G, 1 < lsum s g) → (∀ g ∈ G, ∀ x ∈ g, x < n + 1) →
      ((∃ j', j ≤ j' ∧ ∃ h : j' < b.length, lsum s b[j'] + s n ≤ 1) ∨ b.length < k + 1) →
      Packed k N s := by
  intro d
  induction d with
  | zero =>
    intro j G cs hd h hGt hGl hex
    rw [loop.eq_def] at h; dsimp only at h; rw [dif_neg (show ¬ j < b.length by omega)] at h
    by_cases hlen : b.length < k + 1
    · rw [if_pos hlen] at h
      split at h
      · exact hrec _ _ _ _ _ h (S.fresh H hn hGt hGl hlen)
      · simp at h
    · rcases hex with ⟨j', hj', hj'b, _⟩ | hl
      · omega
      · exact absurd hl hlen
  | succ d ih =>
    intro j G cs hd h hGt hGl hex
    have hj : j < b.length := by clear hex; omega
    have hd' : b.length - (j + 1) = d := by clear hex; omega
    rw [loop.eq_def] at h; dsimp only at h; rw [dif_pos hj] at h
    have hfull_nofit : b[j].length = k - 1 → 1 < lsum s b[j] + s n := by
      intro hl
      have := one_lt_lsum H (l := b[j] ++ [n]) (by
        intro x hx; simp at hx; rcases hx with hx | rfl
        · have := mem_labels S.perm (getElem_mem hj) hx; omega
        · exact hn) (by simp [hl]; have := H.hk; omega)
      simpa using this
    have hex' : ¬ (lsum s b[j] + s n ≤ 1) →
        ((∃ j', j + 1 ≤ j' ∧ ∃ h : j' < b.length, lsum s b[j'] + s n ≤ 1) ∨ b.length < k + 1) := by
      intro hnf
      rcases hex with ⟨j', hj', hj'b, hfit⟩ | hl
      · left
        refine ⟨j', ?_, hj'b, hfit⟩
        rcases Nat.lt_or_ge j j' with h' | h'
        · omega
        · have : j' = j := by omega
          subst this; exact absurd hfit hnf
      · exact Or.inr hl
    by_cases hfull : b[j].length = k - 1
    · rw [if_pos hfull] at h
      exact ih (j + 1) G cs hd' h hGt hGl (hex' (not_le.mpr (hfull_nofit hfull)))
    · rw [if_neg hfull] at h
      split at h
      · rename_i c cs'
        simp only [Bool.and_eq_true] at h
        by_cases hfit : lsum s b[j] + s n ≤ 1
        · exact hrec _ _ _ _ _ h.1 (S.place H hn hGt hGl hj hfit)
        · refine ih (j + 1) (G ++ [b[j] ++ [n]]) cs' hd' h.2 ?_ ?_
            (hex' hfit)
          · intro g hg; rcases mem_append.mp hg with hg | hg
            · exact hGt g hg
            · simp at hg; subst hg; simp; linarith [not_le.mp hfit]
          · intro g hg x hx; rcases mem_append.mp hg with hg | hg
            · exact hGl g hg x hx
            · simp at hg; subst hg; simp at hx; rcases hx with hx | rfl
              · have := mem_labels S.perm (getElem_mem hj) hx; omega
              · omega
      · simp at h

theorem visit_sound (H : Hyp k N s) : ∀ (fuel : ℕ) (node : J) (n : ℕ) (b F G : List (List ℕ)),
    visit k fuel node n b F G = true → St k N s n b F G → Packed k N s
  | 0, _, _, _, _, _, h, _ => by simp [visit] at h
  | fuel + 1, node, n, b, F, G, h, S => by
    have hdone : n = N → Packed k N s := fun hnN => ⟨b, hnN ▸ S.perm, S.fit, S.len⟩
    unfold visit at h
    by_cases hkl : k * (k - 1) ≤ n
    · exact hdone (by have := H.card; have := S.le; omega)
    rw [if_neg hkl] at h
    rcases Nat.lt_or_ge n N with hn | hn
    swap
    · exact hdone (by have := S.le; omega)
    have hrec : ∀ c n' b' F' G', visit k fuel c n' b' F' G' = true → St k N s n' b' F' G' →
        Packed k N s := fun c n' b' F' G' hc S' => visit_sound H fuel c n' b' F' G' hc S'
    split at h
    · split at h
      · exact lin_prefix_sound H S h
      · simp at h
    · rename_i children
      by_cases hlen : b.length = k + 1
      · rw [if_pos hlen] at h
        dsimp only at h
        split at h
        · rename_i fail rest
          simp only [Bool.and_eq_true] at h
          obtain ⟨hfail, hloop⟩ := h
          by_cases hany : ∃ j', 0 ≤ j' ∧ ∃ h : j' < b.length, lsum s b[j'] + s n ≤ 1
          · exact loop_sound H _ hrec S hn _ 0 G rest rfl hloop S.Gt
              (fun g hg x hx => by have := S.Gl g hg x hx; omega) (Or.inl hany)
          · push Not at hany
            have hrej : ∀ a ∈ b, 1 < lsum s a + s n := by
              intro a ha; obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha; exact hany j (Nat.zero_le _) hj
            have hFl : ∀ f ∈ F, ∀ x ∈ f, x ≤ n := fun f hf x hx => (S.Fl f hf x hx).le
            have hGl : ∀ g ∈ G, ∀ x ∈ g, x ≤ n := fun g hg x hx => (S.Gl g hg x hx).le
            split at hfail
            · exact (lin_rej_sound H le_rfl hn S.perm hlen S.Ft hFl S.Gt hGl hrej
                (volFact_of_tail H hn (by omega)) hfail).elim
            · refine rejOK_sound H hfail hn S.perm hlen S.Ft hFl ?_ ?_ hrej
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
        exact loop_sound H _ hrec S hn _ 0 G children rfl h S.Gt
          (fun g hg x hx => by have := S.Gl g hg x hx; omega) (Or.inr (by have := S.len; omega))
    · simp at h

/-- **Soundness of the checker.** -/
theorem checkTree_sound (H : Hyp k N s) {T : J} (h : checkTree k T = true) : Packed k N s :=
  visit_sound H 200 T 0 [] [] [] h
    ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

end Mirup.Cert
