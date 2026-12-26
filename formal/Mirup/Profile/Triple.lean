import Mirup.Boxes.Sound
import Mirup.Profile.Defs

/-!
# Four and five discards at height three: `Π(3, 5)` and `Π(3, 6)`

`data/box-3-5.cert` and `data/box-3-6.cert` are the certificates. Acceptance is evaluated by
`native_decide`.
-/

open Finset

namespace Mirup.Profile

open Pair (vle_iff Mem)

/-- An accepted certificate proves the profile implication, for any number `Q` of budgets. -/
theorem discard_of_boxes {L Q r : ℕ} {t : Boxes.BT}
    (ht : Boxes.check Q r (Boxes.root L Q) t = true) (N : ℕ) (v : Fin N → Fin Q → ℕ)
    (y : Fin N → ℝ) (hmono : ∀ j, Monotone (v j)) (hvL : ∀ j τ, v j τ ≤ L) (hy0 : ∀ j, 0 < y j)
    (hy1 : ∀ j, y j ≤ 1) (hr : (r : ℝ) ≤ ∑ j, y j)
    (hbud : ∀ τ, ∑ j, y j * (v j τ : ℝ) ≤ (τ : ℝ) + 1) :
    ∃ D : Finset (Fin N), D.card = r - 1 ∧ ∀ τ, ∑ j ∈ D, v j τ ≤ (τ : ℕ) + 1 := by
  classical
  by_contra hno
  let V : Fin N → List ℕ := fun j => List.ofFn (v j)
  have hlen : ∀ j, (V j).length = Q := fun j => by simp [V]
  have hget : ∀ j (τ : Fin Q), (V j).getD τ 0 = v j τ := fun j τ => by
    simp [V, List.getD_eq_getElem?_getD]
  have hgood : ∀ j, Boxes.Good L Q (V j) := by
    intro j
    refine ⟨hlen j, fun a b hab hb => ?_, fun i => ?_⟩
    · have h1 := hget j ⟨a, by omega⟩
      have h2 := hget j ⟨b, hb⟩
      simp only at h1 h2
      rw [h1, h2]; exact hmono j (Fin.mk_le_mk.mpr hab)
    · by_cases hi : i < Q
      · have := hget j ⟨i, hi⟩; simp only at this
        rw [this]; exact hvL j _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; simp
  have hB : Boxes.Bad V L Q r := by
    refine ⟨hgood, fun D hD => ?_⟩
    by_contra hfit
    push Not at hfit
    refine hno ⟨D, hD, fun τ => ?_⟩
    have := hfit τ τ.isLt
    simpa only [hget] using this
  have hrep : ∀ x i : ℕ, i < Q → (List.replicate Q x).getD i 0 = x := fun x i hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  have hI : Boxes.Inv V (Boxes.root L Q) ([] : List (Fin N)) := by
    refine ⟨List.nodup_nil, rfl, fun i h1 => absurd h1 (by simp [Boxes.root]), fun j _ => ?_⟩
    refine ⟨(vle_iff _ _).2 ⟨by simp [Boxes.root, hlen], fun i hi => ?_⟩,
      List.replicate Q 0, by simp [Boxes.root], (vle_iff _ _).2 ⟨by simp [hlen], fun i hi => ?_⟩⟩
    · rw [hlen] at hi
      change (V j).getD i 0 ≤ (List.replicate Q L).getD i 0
      rw [hrep _ _ hi]; exact (hgood j).2.2 i
    · rw [List.length_replicate] at hi
      rw [hrep _ _ hi]; exact Nat.zero_le _
  refine Boxes.check_sound hB y (fun j => (hy0 j).le) hy1 hr (fun τ hτ => ?_) t _ [] hI ht
  calc ∑ j, y j * ((V j).getD τ 0 : ℝ) = ∑ j, y j * (v j ⟨τ, hτ⟩ : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [← hget j ⟨τ, hτ⟩]
    _ ≤ _ := hbud ⟨τ, hτ⟩

/-- **Soundness.** An accepted certificate proves `Π(L, r)`. -/
theorem pi_of_boxes {L r : ℕ} {t : Boxes.BT}
    (ht : Boxes.check ((r - 1) * L - 1) r (Boxes.root L ((r - 1) * L - 1)) t = true) :
    Pi L r := discard_of_boxes ht

def box35Data : String := include_str "../../data/box-3-5.cert"
def box36Data : String := include_str "../../data/box-3-6.cert"

set_option trustEvalAsAxioms true in
/-- Native tier: the checker accepts the certificate for `Π(3, 5)`. -/
theorem box35_accepted : Boxes.check 11 5 (Boxes.root 3 11) (Boxes.parse 11 box35Data) = true := by
  native_decide

set_option trustEvalAsAxioms true in
/-- Native tier: the checker accepts the certificate for `Π(3, 6)`. -/
theorem box36_accepted : Boxes.check 14 6 (Boxes.root 3 14) (Boxes.parse 14 box36Data) = true := by
  native_decide

/-- `Π(3, 5)`: four profiles of height three can be discarded. -/
theorem pi_three_five : Pi 3 5 := pi_of_boxes box35_accepted

/-- `Π(3, 6)`: five profiles of height three can be discarded. -/
theorem pi_three_six : Pi 3 6 := pi_of_boxes box36_accepted

end Mirup.Profile
