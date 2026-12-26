import Mirup.Deficiency.Theorem
import Mirup.Profile.Barrier

/-!
# Twelve sizes

(a) If `Π(7,4)` holds on twelve profiles, every instance with at most twelve distinct sizes
satisfies MIRUP, so `d* ≥ 13`.

(b) A counterexample with at most twelve sizes and the fewest items has `⌈LP⌉ = 8`, all items
larger than `1/8`, at most `52` items, exactly twelve sizes, and a basic solution on exactly twelve
linearly independent columns with all coefficients in `(0,1)`; and `Π(7,4)` fails on twelve profiles.
-/

open Finset

namespace Mirup

variable {n : ℕ}

/-- Every pair `(k, m)` with `8 ≤ k`, `k + 2 ≤ m ≤ 12` other than `(8, 12)` is settled by
Theorems 6.6 and 6.7. -/
lemma pi_cases_twelve (k m : ℕ) (hk : 8 ≤ k) (hkm : k + 2 ≤ m) (hm : m ≤ 12)
    (hne : ¬ (k = 8 ∧ m = 12)) : Profile.PiN (k - 1) (m - k) m := by
  rcases (by omega : m - k = 2 ∨ (m - k = 3 ∧ k ≤ 9)) with h | ⟨h, hk9⟩
  · rw [h]; exact (Profile.pi_two_of_le (by omega)).toN m
  · rw [h]; exact (Profile.pi_three_of_le (by omega)).toN m

/-- **First failure of the rounding method.** For `k ≥ 8`, every `Π(k-1, m-k)` on `m`
profiles with `k + 2 ≤ m ≤ 11` holds, every one with `m = 12` other than `(k, m) = (8, 12)`
holds, and `Π(9, 3)` fails on thirteen profiles. So the least failing `m` is `12` or `13`. -/
theorem first_failure :
    (∀ k m, 8 ≤ k → k + 2 ≤ m → m ≤ 11 → Profile.PiN (k - 1) (m - k) m) ∧
    (∀ k, 8 < k → k + 2 ≤ 12 → Profile.PiN (k - 1) (12 - k) 12) ∧
    ¬ Profile.PiN (10 - 1) (13 - 10) 13 :=
  ⟨fun k m hk hkm hm => pi_cases_twelve k m hk hkm (by omega) (by omega),
    fun k hk hk2 => pi_cases_twelve k 12 (by omega) hk2 le_rfl (by omega),
    Profile.not_piN_nine_three⟩

/-- **Twelve-size structure (a).** If `Π(7,4)` holds on twelve profiles, every instance with at most
twelve distinct sizes satisfies MIRUP. -/
theorem mirup_of_twelve_sizes (h74 : Profile.PiN 7 4 12) :
    ∀ (n : ℕ) (s : Sizes n), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) → #(univ.image s) ≤ 12 →
      MIRUP s := by
  refine mirup_of_sizes_le 12 fun k m hk hkm hm => ?_
  by_cases h : k = 8 ∧ m = 12
  · obtain ⟨rfl, rfl⟩ := h; exact h74
  · exact pi_cases_twelve k m hk hkm hm h

/-- **Twelve-size structure (b).** Structure of a counterexample with at most twelve sizes that has
the fewest items among such counterexamples (`IHD 12 n`). -/
theorem twelve_structure (s : Sizes n) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hd : #(univ.image s) ≤ 12) (ih : IHD 12 n) {c : ℝ} (hc : LPle s c)
    (hfail : ¬ Packs s (⌈c⌉₊ + 1)) :
    ⌈c⌉₊ = 8 ∧ (∀ i, 1 / (8 : ℝ) < s i) ∧ n ≤ 52 ∧
      #(univ.image s) = 12 ∧
      (∃ (σ : Fin 12 → ℝ) (τ : Fin n → Fin 12) (Q : Fin 12 → Fin 12 → ℕ) (x : Fin 12 → ℝ),
        s = σ ∘ τ ∧ StrictAnti σ ∧ LinearIndependent ℝ (fun i t => (Q i t : ℝ)) ∧
        (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ i, ∑ t, (Q i t : ℝ) * σ t ≤ 1) ∧ ∑ i, x i ≤ c ∧
        ∀ t, ∑ i, x i * Q i t = #(univ.filter fun j => τ j = t)) ∧
      ¬ Profile.PiN 7 4 12 := by
  classical
  have hc7 : 7 < c := by
    by_contra h; push Not at h; exact hfail (mirup_of_le_seven s hpos hle h hc)
  set k := ⌈c⌉₊ with hkdef
  have hk8 : 8 ≤ k := by have : 7 < k := Nat.lt_ceil.mpr (by exact_mod_cast hc7); omega
  have hk0 : 0 < k := by omega
  have hlpk : LPle s k := hc.mono (Nat.le_ceil c)
  -- all items are large, by minimality
  have hlarge : ∀ i, 1 / (k : ℝ) < s i := by
    by_contra hsmall
    push Not at hsmall
    obtain ⟨i0, hi0⟩ := hsmall
    let S := univ.filter fun i => 1 / (k : ℝ) < s i
    have hSlt : #S < n := by
      have : S ⊂ univ := Finset.ssubset_univ_iff.mpr fun h => by
        have : i0 ∈ S := by rw [h]; exact mem_univ _
        simp only [S, mem_filter, mem_univ, true_and] at this; linarith
      simpa using Finset.card_lt_card this
    apply hfail
    refine packs_of_large hpos hk0 hlpk S (fun i => by simp [S]) ?_
    let ef : Fin #S → Fin n := fun i => (S.equivFin.symm i).1
    have hef : Function.Injective ef := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
    let e : Fin #S ↪ Fin n := ⟨ef, hef⟩
    have heS : ∀ i', e i' ∈ S := fun i' => (S.equivFin.symm i').2
    have hmapS : univ.map e = S := by
      ext i; simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i', rfl⟩; exact heS i'
      · intro hi; exact ⟨S.equivFin ⟨i, hi⟩, by simp [e, ef]⟩
    have hpack : Packs (s ∘ e) (⌈c⌉₊ + 1) :=
      ih #S hSlt (s ∘ e) (fun i => hpos _) (fun i => hle _)
        ((Finset.card_le_card fun v hv => by
          obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact mem_image_of_mem s (mem_univ _)).trans hd)
        c (hc.comap (fun i => (hpos i).le) e)
    have := packsOn_of_comp (by omega) s e hpack
    rwa [hmapS] at this
  -- the support, and the pair `(k, m') = (8, 12)`
  rcases main_large_gen 12 s hpos hle hd ih hc hc7 hlarge with h |
    ⟨d, m', σ, τ, Q, x, hsστ, hσ, hsurj, hli, hx, hfit, hcost, hcov, hmD, hkm, hnot⟩
  · exact absurd h hfail
  have h812 : k = 8 ∧ m' = 12 := by
    by_contra hne
    exact hnot (pi_cases_twelve k m' hk8 hkm hmD hne)
  obtain ⟨hk8', rfl⟩ := h812
  rw [hk8'] at hlarge
  rw [← hkdef, hk8'] at hnot
  -- twelve independent columns need twelve sizes
  have hdc : #(univ.image s) = d := by
    have h1 : univ.image s = univ.image σ := by
      ext v; simp only [mem_image, mem_univ, true_and, hsστ, Function.comp]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩; obtain ⟨i, rfl⟩ := hsurj t; exact ⟨i, rfl⟩
    rw [h1, Finset.card_image_of_injective _ hσ.injective, Finset.card_univ, Fintype.card_fin]
  have hd12 : 12 ≤ d := by simpa using hli.fintype_card_le_finrank
  obtain rfl : d = 12 := by omega
  refine ⟨hk8', fun i => by simpa using hlarge i, ?_, hdc, ⟨σ, τ, Q, x, hsστ, hσ, hli, hx, hfit,
    hcost, hcov⟩, by simpa using hnot⟩
  -- at most `52` items, by the deficiency theorem
  have h52 := Deficiency.large_items_bound hpos hle c hc hk8 hfail
  rw [← hkdef, hk8'] at h52
  have hall : univ.filter (fun i => 1 / ((8 : ℕ) : ℝ) < s i) = univ :=
    Finset.filter_true_of_mem fun i _ => by simpa using hlarge i
  rw [hall, Finset.card_univ, Fintype.card_fin] at h52
  omega

end Mirup
