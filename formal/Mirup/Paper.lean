import Mirup.Paper.Corollaries
import Mirup.Profile.One
import Mirup.Profile.Two
import Mirup.Profile.Barrier
import Mirup.Sizes
import Mirup.Harmonic
import Mirup.BarrierInstance
import Mirup.Deficiency.Theorem
import Mirup.Twelve
import Mirup.Attain
import Mirup.Profile.Four
import Mirup.Profile.Charging
import Mirup.Upper.Theorem
import Mirup.FFD
import Mirup.OptStar
import Mirup.Remarks
import Mirup.ExactVolume.Example

/-!
# Headline statements

The results of "How small can a counterexample to the modified integer round-up property be?"
that are formalized, each as one declaration. A table in the paper matches the names to its results.
-/

namespace Mirup.Paper

open Profile Finset

/-- **LP bound.** An instance with a fractional cover of cost `c ≤ 7` packs into
`⌈c⌉ + 1` bins. -/
theorem mirup_lp_le_seven {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    {c : ℝ} (hc : c ≤ 7) (hlp : LPle s c) : Packs s (⌈c⌉₊ + 1) :=
  mirup_of_le_seven s hpos hle hc hlp

/-- **Bounds for counterexamples** (`LP > 7` and `OPT ≥ 10`). -/
theorem counterexample_bounds {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hs : ¬ MIRUP s) : (∀ c, LPle s c → 7 < c) ∧ ¬ Packs s 9 :=
  ⟨fun _ hc => lp_gt_seven_of_counterexample s hpos hle hs hc,
    opt_ge_ten_of_counterexample s hpos hle hs⟩

/-- **First-fit decreasing.** If the LP has a solution of cost `c ≤ 5`, then first fit, run on the
items in any order `l` of nonincreasing size, uses at most `⌈c⌉ + 1` bins. -/
theorem ffd_lp_le_five {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1) {c : ℝ}
    (hc : c ≤ 5) (hlp : LPle s c) (l : List (Fin n)) (hperm : l.Perm (List.finRange n))
    (hsort : l.Pairwise fun a b => s b ≤ s a) : (firstFit (l.map s)).length ≤ ⌈c⌉₊ + 1 :=
  ffd_le_five s hpos hle hc hlp l hperm hsort

/-- **Compression.** -/
theorem compression {L r d m : ℕ} (hPi : Pi L r) (B : Fin d → Fin m → ℕ)
    (hBmono : ∀ j, Monotone (fun i => B i j)) (hBL : ∀ i j, B i j ≤ L)
    (y : Fin m → ℝ) (hy0 : ∀ j, 0 < y j) (hy1 : ∀ j, y j ≤ 1) (hr : (r : ℝ) ≤ ∑ j, y j)
    (E : Fin d → ℕ) (hE : ∀ i, ∑ j, y j * (B i j : ℝ) ≤ E i) :
    ∃ D : Finset (Fin m), D.card = r - 1 ∧ ∀ i, ∑ j ∈ D, B i j ≤ E i :=
  compress hPi B hBmono hBL y hy0 hy1 hr E hE

/-- **Ordered charging.** -/
alias ordered_charging := Profile.ordered_charging

/-- **One discard.** `Π(L, 2)` holds if and only if `L ≤ 10`. -/
theorem one_discard_iff (L : ℕ) : Pi L 2 ↔ L ≤ 10 := pi_two_iff L

/-- **Two discards.** `Π(L, 3)` holds for `L ≤ 8` and fails for `L ≥ 9`. -/
theorem two_discards_iff (L : ℕ) : Pi L 3 ↔ L ≤ 8 :=
  ⟨fun h => by by_contra h'; exact not_pi_three_of_ge (by omega) h, pi_three_of_le⟩

/-- **Type and label LPs.** The type LP and the label LP have the same feasible costs. -/
theorem type_lp_iff_label_lp {n d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ t, 0 ≤ σ t)
    {τ : Fin n → Fin d} {c : ℝ} :
    TypeLPle σ τ c ↔ LPle (σ ∘ τ) c := typeLPle_iff hσ

/-- **Ordered slots.** Accommodation is equivalent to the prefix inequalities, and
fitting columns that accommodate the items pack them one column per bin. -/
theorem ordered_slots {n d m : ℕ} (σ : Fin d → ℝ) (hσ0 : ∀ t, 0 ≤ σ t) (hσ : Antitone σ)
    (τ : Fin n → Fin d) (A : Fin m → Fin d → ℕ) (hfit : ∀ c, ∑ t, (A c t : ℝ) * σ t ≤ 1) :
    (Slots.Accom τ A ↔ Slots.Prefix τ A) ∧ (Slots.Accom τ A → Packs (σ ∘ τ) m) :=
  ⟨Slots.accom_iff τ A, Slots.packs_of_accom σ hσ0 hσ τ A hfit⟩

/-- **Twelve sizes.** Every counterexample to MIRUP has at least twelve distinct sizes. -/
theorem twelve_sizes {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hs : ¬ MIRUP s) : 12 ≤ (Finset.univ.image s).card := by
  by_contra h
  exact hs (mirup_of_card_sizes_le_eleven n s hpos hle (by omega))

/-- **Two profile implications for three slots.** -/
theorem three_slot_profiles : Pi 3 5 ∧ Pi 3 6 := ⟨pi_three_five, pi_three_six⟩

/-- **Exact-volume triples.** If the multiplicities of the sizes of `3 m` items are a nonnegative
combination, with at most fourteen nonintegral coefficients, of vectors `p j` of three items of
total size one, then `m + 1` bins suffice. A vector may use a size more often than the instance. -/
theorem exact_volume_fourteen {m : ℕ} {s : Fin (3 * m) → ℝ} (hpos : ∀ a, 0 < s a)
    (hle : ∀ a, s a ≤ 1) {R : ℕ} (p : Fin R → ExactVolume.Vals s → ℕ) (y : Fin R → ℝ)
    (h3 : ∀ j, ∑ v, p j v = 3) (h1 : ∀ j, ∑ v, (p j v : ℝ) * v = 1) (hy : ∀ j, 0 ≤ y j)
    (hsum : ∀ v, ∑ j, y j * p j v = #(univ.filter fun a => s a = v))
    (h14 : #(univ.filter fun j => Int.fract (y j) ≠ 0) ≤ 14) : Packs s (m + 1) :=
  ExactVolume.packs_of_unrestricted hpos hle p y h3 h1 hy hsum h14

/-- **Maximum gaps of exact-volume triples.** The maximum of `OPT - m` is `1` over instances with
at most `k` nonintegral coefficients, `6 ≤ k ≤ 14`, and over instances of dimension at most `d`,
`5 ≤ d ≤ 13`. -/
theorem exact_volume_max_gap :
    (∀ k, 6 ≤ k → k ≤ 14 → IsGreatest (ExactVolume.gapsFrac k) 1) ∧
    (∀ d, 5 ≤ d → d ≤ 13 → IsGreatest (ExactVolume.gapsDim d) 1) :=
  ⟨fun _ => ExactVolume.max_gap_frac, fun _ => ExactVolume.max_gap_dim⟩

/-- **Attainment, conditional form.** `CE c` says some instance has an LP solution of cost at
most `c` and does not pack into `⌈c⌉ + 1` bins. Every such `c` exceeds `7`, and if one exists
there is a least one; it is `LP*`. -/
theorem least_lp_attained_of_exists :
    (∀ c, CE c → 7 < c) ∧ ((∃ c, CE c) → ∃ c0, CE c0 ∧ ∀ c, CE c → c0 ≤ c) :=
  ⟨fun _ h => h.gt_seven, fun h => by
    obtain ⟨c0, h0, -, hmin⟩ := lp_star_attained h
    exact ⟨c0, h0, hmin⟩⟩

/-- **Deficiency theorem.** -/
theorem deficiency_theorem {n k : ℕ} (s : Fin n → ℝ) (hk : 7 ≤ k) (hpos : ∀ i, 0 < s i)
    (hlp : LPle s k)
    (hN : k * (k - 1) ≤ #(univ.filter fun i => 1 / (k : ℝ) < s i) + (k + 1) / 3)
    (hN' : #(univ.filter fun i => 1 / (k : ℝ) < s i) ≤ k * (k - 1)) : Packs s (k + 1) :=
  Deficiency.deficiency hk hpos hlp hN hN'

/-- **Bound on the number of large items.** -/
theorem large_items_bound {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (c : ℝ) (hc : LPle s c) (hk : 8 ≤ ⌈c⌉₊) (hfail : ¬ Packs s (⌈c⌉₊ + 1)) :
    #(univ.filter fun i => 1 / (⌈c⌉₊ : ℝ) < s i) + (⌈c⌉₊ + 1) / 3 + 1 ≤ ⌈c⌉₊ * (⌈c⌉₊ - 1) :=
  Deficiency.large_items_bound hpos hle c hc hk hfail

/-- **Deficiency inequality.** -/
theorem deficiency_inequality {n k q : ℕ} (s : Fin n → ℝ) (hk : 1 ≤ k) (hs : ∀ i, 1 / (k : ℝ) < s i)
    (hlp : LPle s k) (hn : n + q = k * (k - 1)) :
    ∑ i, ((⌈(k : ℝ) * s i - 1⌉₊ : ℝ) - 1) ≤ q :=
  Deficiency.deficiency_ineq hk hs hlp hn

/-- **Cyclic balancing, set form.** -/
theorem cyclic_balancing {α : Type*} [DecidableEq α] {m ℓ : ℕ} {c : ℝ} (S : Finset α) (f : α → ℝ)
    (hm : 0 < m) (hS : #S = m * ℓ) (hc0 : 0 ≤ c) (hc : ∀ a ∈ S, f a ≤ c)
    (h0 : ∀ a ∈ S, 0 ≤ f a) :
    ∃ g : α → ℕ, (∀ a ∈ S, g a < m) ∧
      ∀ b < m, #(S.filter fun a => g a = b) = ℓ ∧
        m * ∑ a ∈ S.filter (fun a => g a = b), f a ≤ ∑ a ∈ S, f a + (m - 1) * c ∧
        ∑ a ∈ S, f a - (m - 1) * c ≤ m * ∑ a ∈ S.filter (fun a => g a = b), f a :=
  Deficiency.deal S f hm hS hc0 hc h0

/-- **Clipped savings.** -/
theorem clipped_savings {n ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (w : Fin n → ℝ)
    (U S : Finset (Fin n)) (L : List (Multiset (Fin n) × ℝ))
    (hx : ∀ p ∈ L, 0 ≤ p.2) (hcard : ∀ p ∈ L, p.1.card = ℓ) (hwt : ∀ p ∈ L, load w p.1 ≤ 1)
    (hU : ∀ p ∈ L, ∀ i ∈ p.1, i ∈ U) (hcov : ∀ i, cov L i ≤ 1)
    (hF : 2 * (t : ℝ) - 1 ≤ cost L)
    (hSU : S ⊆ U) (hSc : #S = t * ℓ) (hlight : ∀ i ∈ S, ∀ j ∈ U, j ∉ S → w i ≤ w j) :
    ∃ g : Fin n → ℕ, (∀ a ∈ S, g a < t) ∧
      ∀ b < t, #(S.filter fun a => g a = b) = ℓ ∧ ∑ a ∈ S.filter (fun a => g a = b), w a ≤ 1 :=
  Deficiency.clipped hℓ ht w U S L hx hcard hwt hU hcov hF hSU hSc hlight

/-- **Twelve-size structure.** (a) If `Π(7,4)` holds on twelve profiles, every instance with at
most twelve distinct sizes satisfies MIRUP. (b) A counterexample with at most twelve sizes and
the fewest items has `⌈LP⌉ = 8`, all items above `1/8`, at most `52` items, exactly twelve sizes, a
basic solution on twelve linearly independent columns with coefficients in `(0,1)`, and `Π(7,4)` fails on twelve profiles. -/
theorem twelve_size_structure :
    (PiN 7 4 12 → ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) →
      #(univ.image s) ≤ 12 → MIRUP s) ∧
    ∀ {n : ℕ} (s : Fin n → ℝ), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) → #(univ.image s) ≤ 12 →
      IHD 12 n → ∀ {c : ℝ}, LPle s c → ¬ Packs s (⌈c⌉₊ + 1) →
      ⌈c⌉₊ = 8 ∧ (∀ i, 1 / (8 : ℝ) < s i) ∧ n ≤ 52 ∧
        #(univ.image s) = 12 ∧
        (∃ (σ : Fin 12 → ℝ) (τ : Fin n → Fin 12) (Q : Fin 12 → Fin 12 → ℕ) (x : Fin 12 → ℝ),
          s = σ ∘ τ ∧ StrictAnti σ ∧ LinearIndependent ℝ (fun i t => (Q i t : ℝ)) ∧
          (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ i, ∑ t, (Q i t : ℝ) * σ t ≤ 1) ∧ ∑ i, x i ≤ c ∧
          ∀ t, ∑ i, x i * Q i t = #(univ.filter fun j => τ j = t)) ∧
        ¬ PiN 7 4 12 :=
  ⟨mirup_of_twelve_sizes, fun s hpos hle hd ih _ hc hfail =>
    twelve_structure s hpos hle hd ih hc hfail⟩

/-- **Twelve-size structure, optimal form.** For a counterexample with at most twelve sizes and the
fewest items, the LP value `c0` is attained by a basic solution: its support is twelve linearly
independent patterns, all coefficients lie in `(0,1)`, and every demand is met exactly. -/
theorem twelve_size_structure_optimal {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i)
    (hle : ∀ i, s i ≤ 1) (hd : #(univ.image s) ≤ 12) (ih : IHD 12 n) {c : ℝ} (hc : LPle s c)
    (hfail : ¬ Packs s (⌈c⌉₊ + 1)) :
    ∃ c0, LPle s c0 ∧ (∀ c', LPle s c' → c0 ≤ c') ∧ ⌈c0⌉₊ = 8 ∧
      ∃ (σ : Fin 12 → ℝ) (τ : Fin n → Fin 12) (Q : Fin 12 → Fin 12 → ℕ) (x : Fin 12 → ℝ),
        s = σ ∘ τ ∧ StrictAnti σ ∧ LinearIndependent ℝ (fun i t => (Q i t : ℝ)) ∧
        (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ i, ∑ t, (Q i t : ℝ) * σ t ≤ 1) ∧ ∑ i, x i = c0 ∧
        ∀ t, ∑ i, x i * Q i t = #(univ.filter fun j => τ j = t) := by
  obtain ⟨-, hlarge, -, -, -, -⟩ := twelve_structure s hpos hle hd ih hc hfail
  obtain ⟨c0, h0, hmin⟩ := lp_attained_large (K := 8) (by norm_num)
    (fun i => by simpa using hlarge i) hc
  have hle0 : ⌈c0⌉₊ ≤ ⌈c⌉₊ := Nat.ceil_le_ceil (hmin c hc)
  have hfail0 : ¬ Packs s (⌈c0⌉₊ + 1) := fun hp => hfail (hp.mono (by omega))
  obtain ⟨hk, -, -, -, ⟨σ, τ, Q, x, hs, hσ, hli, hx, hfit, hcost, hcov⟩, -⟩ :=
    twelve_structure s hpos hle hd ih h0 hfail0
  refine ⟨c0, h0, hmin, hk, σ, τ, Q, x, hs, hσ, hli, hx, hfit, le_antisymm hcost ?_, hcov⟩
  -- the solution is feasible, so its cost is at least the LP value
  refine hmin _ ?_
  rw [hs]
  refine typeLPle_iff (fun t => ?_) |>.1 ⟨12, Q, x, fun i => (hx i).1.le, hfit, le_rfl,
    fun t => (hcov t).ge⟩
  by_cases ht : ∃ i, τ i = t
  · obtain ⟨i, rfl⟩ := ht
    have := hpos i; rw [hs] at this; exact this.le
  · exfalso
    -- every type occurs: otherwise its row of the independent square system would vanish
    have h1 : ∑ i, x i * (Q i t : ℝ) = 0 := by
      rw [hcov t, Finset.filter_eq_empty_iff.2 fun i _ h => ht ⟨i, h⟩]; simp
    have h2 : ∀ i, (Q i t : ℝ) = 0 := by
      intro i
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hx i).1.le (Nat.cast_nonneg (α := ℝ) (Q i t))).1 h1 i (mem_univ _)
      exact (mul_eq_zero.1 h3).resolve_left (hx i).1.ne'
    have h4 := hli.span_eq_top_of_card_eq_finrank (by simp)
    have h5 : (Submodule.span ℝ (Set.range fun i t => (Q i t : ℝ)))
        ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) t) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h2 i
    rw [h4] at h5
    have h6 := h5 (Submodule.mem_top (x := fun _ => (1 : ℝ)))
    simp at h6

/-- **Light vectors.** Assuming `Π(L,3)`, a vector of weight `1`, or with
`4 v ≤ e` everywhere, can be discarded together with two others in `Π(L,4)`. -/
alias three_discards_of_light := Profile.pi_four_of_light

/-- **First failure of the rounding method.** -/
alias rounding_first_failure := first_failure

/-- **Harmonic instance.** `LP = 221209/27720`, `OPT = 8`, and every
family of supported columns accommodating all items has at least ten members. -/
theorem harmonic_instance :
    (∀ c, LPle Harmonic.s c ↔ 221209 / 27720 ≤ c) ∧ Packs Harmonic.s 8 ∧ ¬ Packs Harmonic.s 7 ∧
      ∀ (m : ℕ) (cols : Fin m → Fin 10),
        Slots.Accom Harmonic.τ (fun c => Harmonic.col (cols c)) → 10 ≤ m :=
  ⟨Harmonic.lp_iff, Harmonic.packs_eight, Harmonic.not_packs_seven,
    fun _ cols h => Harmonic.ten_columns cols h⟩

/-- **Barrier instance.** `LP = 88177/8820`, `OPT = 10`; no eleven
supported columns accommodate all items while twelve do; and its profiles violate `Π(9,3)`. -/
theorem barrier_instance :
    (∀ c, LPle BarrierInstance.s c ↔ 88177 / 8820 ≤ c) ∧ Packs BarrierInstance.s 10 ∧
      ¬ Packs BarrierInstance.s 9 ∧
      (∀ cols : Fin 11 → Fin 13,
        ¬ Slots.Accom BarrierInstance.τ (fun c => BarrierInstance.col (cols c))) ∧
      Slots.Accom BarrierInstance.τ (fun c => BarrierInstance.col (BarrierInstance.twelve c)) ∧
      ¬ Pi 9 3 :=
  ⟨BarrierInstance.lp_iff, BarrierInstance.packs_ten, BarrierInstance.not_packs_nine,
    BarrierInstance.not_accom_eleven, BarrierInstance.accom_twelve, not_pi_nine_three⟩

/-- **Barrier instance, basic solution.** Its thirteen patterns are exactly full and linearly
independent, and the optimal solution on them has all coefficients in `(0, 1)`. -/
alias barrier_basic := BarrierInstance.basic_solution

/-- **Explicit counterexample.** A rational instance with `3 K` items,
`LP = K`, `OPT = K + 2` and exactly `d` distinct sizes. -/
theorem explicit_counterexample :
    ∃ (n : ℕ) (s : Fin n → ℝ), n = 3 * 43113149994331200873106222680870246210 ∧
      (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ (∀ i, ∃ q : ℚ, s i = q) ∧
      (∀ c, LPle s c ↔ (43113149994331200873106222680870246210 : ℕ) ≤ c) ∧
      Packs s (43113149994331200873106222680870246210 + 2) ∧
      ¬ Packs s (43113149994331200873106222680870246210 + 1) ∧
      #(univ.image s) = 86226300654171344877773247678031404003 :=
  Upper.counterexample

/-- MIRUP fails, with at most `d` distinct sizes. -/
theorem not_mirup :
    ∃ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ ¬ MIRUP s ∧
      #(univ.image s) = 86226300654171344877773247678031404003 := by
  obtain ⟨n, s, -, h0, h1, -, hlp, -, hnot, hd⟩ := explicit_counterexample
  refine ⟨n, s, h0, h1, fun h => hnot ?_, hd⟩
  have h2 := h _ ((hlp _).2 le_rfl)
  rwa [Nat.ceil_natCast] at h2

/-- **Attainment.** The least LP value `LP*` of a counterexample exists, and
`7 < LP* ≤ K`. -/
theorem least_lp_attained :
    ∃ c0, CE c0 ∧ (∀ c, CE c → c0 ≤ c) ∧ 7 < c0 ∧
      c0 ≤ (43113149994331200873106222680870246210 : ℕ) := by
  obtain ⟨n, s, -, h0, h1, -, hlp, -, hnot, -⟩ := explicit_counterexample
  have hK : CE (43113149994331200873106222680870246210 : ℕ) :=
    ⟨n, s, h0, h1, (hlp _).2 le_rfl, by rwa [Nat.ceil_natCast]⟩
  obtain ⟨c0, hc0, hmin⟩ := least_lp_attained_of_exists.2 ⟨_, hK⟩
  exact ⟨c0, hc0, hmin, least_lp_attained_of_exists.1 _ hc0, hmin _ hK⟩

/-- **The least optimum.** With `c0 = LP*` the least LP value of a counterexample, the least number
of bins into which a counterexample packs is `⌈LP*⌉ + 2`. -/
theorem least_opt : ∃ c0, CE c0 ∧ (∀ c, CE c → c0 ≤ c) ∧
    IsLeast {H | ∃ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧ ¬ MIRUP s ∧
      Packs s H} (⌈c0⌉₊ + 2) := by
  obtain ⟨c0, h0, hmin, -⟩ := least_lp_attained
  exact ⟨c0, h0, hmin, opt_star h0 hmin⟩

/-- **Twelve sizes, optimum.** A counterexample with at most twelve sizes and the fewest items has
optimum exactly ten. -/
theorem twelve_size_opt {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hd : #(univ.image s) ≤ 12) (ih : IHD 12 n) {c : ℝ} (hc : LPle s c)
    (hfail : ¬ Packs s (⌈c⌉₊ + 1)) : Packs s 10 ∧ ¬ Packs s 9 := by
  have h8 := (twelve_structure s hpos hle hd ih hc hfail).1
  have h10 := packs_of_ihd s hpos hle hd ih hc
  rw [h8] at h10 hfail
  exact ⟨h10, hfail⟩

/-- **Criterion for at most `D` sizes.** If `Π(k - 1, m - k)` holds for families of `m` profiles
whenever `8 ≤ k` and `k + 2 ≤ m ≤ D`, every instance with at most `D` distinct sizes satisfies
MIRUP. -/
theorem size_criterion (D : ℕ)
    (hPi : ∀ k m, 8 ≤ k → k + 2 ≤ m → m ≤ D → PiN (k - 1) (m - k) m) {n : ℕ} (s : Fin n → ℝ)
    (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1) (hd : #(univ.image s) ≤ D) : MIRUP s :=
  mirup_of_sizes_le D hPi n s hpos hle hd

/-- **Scope of the barrier.** -/
alias barrier_scope := BarrierInstance.scope

/-- **Clipped savings after deleting labels.** -/
alias clipped_savings_delete := Deficiency.clipped_delete

/-- **One full bin by averaging.** -/
alias heavy_pattern := Deficiency.exists_heavy_pattern

/-- **The range of the inequality in case (ii).** -/
alias case_two_range := Deficiency.case_two_range

end Mirup.Paper
