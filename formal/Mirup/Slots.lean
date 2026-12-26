import Mirup.Basic

/-!
# Ordered slots

Types `Fin d` are ordered by decreasing size (`σ` antitone). Columns `A c : Fin d → ℕ` are type
patterns. A *slot* of column `c` of type `t` accepts any item whose type is `≥ t`, i.e. whose
size is at most `σ t`. A family of columns *accommodates* the labelled items when the items
can be assigned injectively to slots of no smaller size.
-/

open Finset

namespace Mirup.Slots

variable {n d m : ℕ}

/-- The slots: column, type and an index below the multiplicity. -/
def slots (A : Fin m → Fin d → ℕ) : Finset ((_ : Fin m × Fin d) × ℕ) :=
  univ.sigma fun ct => range (A ct.1 ct.2)

/-- The columns `A` accommodate items of types `τ`. -/
def Accom (τ : Fin n → Fin d) (A : Fin m → Fin d → ℕ) : Prop :=
  ∃ f : Fin n → (_ : Fin m × Fin d) × ℕ, Function.Injective f ∧
    ∀ x, f x ∈ slots A ∧ (f x).1.2 ≤ τ x

/-- Prefix slot counts dominate prefix demands. -/
def Prefix (τ : Fin n → Fin d) (A : Fin m → Fin d → ℕ) : Prop :=
  ∀ i : Fin d, #(univ.filter fun x => τ x ≤ i) ≤ ∑ c, ∑ t ∈ univ.filter (· ≤ i), A c t

lemma card_slots_le (A : Fin m → Fin d → ℕ) (i : Fin d) :
    #((slots A).filter fun sl => sl.1.2 ≤ i) = ∑ c, ∑ t ∈ univ.filter (· ≤ i), A c t := by
  classical
  have : (slots A).filter (fun sl => sl.1.2 ≤ i) =
      (univ.filter fun ct : Fin m × Fin d => ct.2 ≤ i).sigma fun ct => range (A ct.1 ct.2) := by
    ext ⟨ct, k⟩; simp [slots, and_comm]
  rw [this, Finset.card_sigma]
  simp only [Finset.card_range]
  rw [← Finset.sum_product']
  rw [show (univ.filter fun ct : Fin m × Fin d => ct.2 ≤ i) = univ ×ˢ univ.filter (· ≤ i) by
    ext ⟨c, t⟩; simp]

/-- **Ordered slots.** Accommodation holds if and only if every prefix of slot counts dominates the
corresponding prefix of demands. -/
theorem accom_iff (τ : Fin n → Fin d) (A : Fin m → Fin d → ℕ) : Accom τ A ↔ Prefix τ A := by
  classical
  constructor
  · rintro ⟨f, hf, hfs⟩ i
    rw [← card_slots_le]
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨(hfs x).1, (hfs x).2.trans hx⟩
    · exact hf.injOn
  · intro hp
    let T : Fin n → Finset ((_ : Fin m × Fin d) × ℕ) := fun x =>
      (slots A).filter fun sl => sl.1.2 ≤ τ x
    have hall : ∀ X : Finset (Fin n), #X ≤ #(X.biUnion T) := by
      intro X
      rcases X.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨x0, hx0, hmax⟩ := X.exists_max_image τ hne
      calc #X ≤ #(univ.filter fun x => τ x ≤ τ x0) :=
            Finset.card_le_card fun x hx => by simpa using hmax x hx
        _ ≤ ∑ c, ∑ t ∈ univ.filter (· ≤ τ x0), A c t := hp (τ x0)
        _ = #(T x0) := (card_slots_le A (τ x0)).symm
        _ ≤ #(X.biUnion T) := Finset.card_le_card (Finset.subset_biUnion_of_mem T hx0)
    obtain ⟨f, hf, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 hall
    refine ⟨f, hf, fun x => ?_⟩
    have := hfT x
    simp only [T, mem_filter] at this
    exact this

lemma sum_slots_col (A : Fin m → Fin d → ℕ) (σ : Fin d → ℝ) (c : Fin m) :
    ∑ sl ∈ (slots A).filter (fun sl => sl.1.1 = c), σ sl.1.2 = ∑ t, (A c t : ℝ) * σ t := by
  classical
  have : (slots A).filter (fun sl => sl.1.1 = c) =
      (univ.filter fun ct : Fin m × Fin d => ct.1 = c).sigma fun ct => range (A ct.1 ct.2) := by
    ext ⟨ct, k⟩; simp [slots, and_comm]
  rw [this, Finset.sum_sigma]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show (univ.filter fun ct : Fin m × Fin d => ct.1 = c) = ({c} : Finset (Fin m)) ×ˢ univ by
    ext ⟨a, t⟩; simp [eq_comm], Finset.sum_product]
  simp

/-- **Ordered slots, packing form.** If the columns fit and accommodate the items, the items pack
into one bin per column. -/
theorem packs_of_accom (σ : Fin d → ℝ) (hσ0 : ∀ t, 0 ≤ σ t) (hσ : Antitone σ)
    (τ : Fin n → Fin d) (A : Fin m → Fin d → ℕ) (hfit : ∀ c, ∑ t, (A c t : ℝ) * σ t ≤ 1)
    (h : Accom τ A) : Packs (σ ∘ τ) m := by
  classical
  obtain ⟨f, hf, hfs⟩ := h
  refine ⟨fun x => (f x).1.1, fun c => ?_⟩
  calc ∑ x ∈ univ.filter (fun x => (f x).1.1 = c), (σ ∘ τ) x
      ≤ ∑ x ∈ univ.filter (fun x => (f x).1.1 = c), σ (f x).1.2 :=
        Finset.sum_le_sum fun x _ => hσ (hfs x).2
    _ = ∑ sl ∈ (univ.filter (fun x => (f x).1.1 = c)).image f, σ sl.1.2 :=
        (Finset.sum_image (f := fun sl => σ sl.1.2) fun x _ y _ hxy => hf hxy).symm
    _ ≤ ∑ sl ∈ (slots A).filter (fun sl => sl.1.1 = c), σ sl.1.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro sl hsl
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsl
          simp only [mem_filter, mem_univ, true_and] at hx
          exact mem_filter.mpr ⟨(hfs x).1, hx⟩
        · intro sl _ _; exact hσ0 _
    _ = ∑ t, (A c t : ℝ) * σ t := sum_slots_col A σ c
    _ ≤ 1 := hfit c

end Mirup.Slots
