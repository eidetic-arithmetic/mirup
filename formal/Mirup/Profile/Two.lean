import Mirup.Pair.Sound
import Mirup.Profile.Compress

/-!
# Two discards: `Π(L, 3)` for `L ≤ 8` 

`data/pair.cert` is the two-discard certificate.
Acceptance is evaluated by `native_decide`.
-/

open Finset

namespace Mirup.Profile

open Pair

def pairData : String := include_str "../../data/pair.cert"

set_option trustEvalAsAxioms true in
/-- Native tier: the checker accepts the certificate. -/
theorem pair_accepted : Pair.check Pair.root (Pair.parse pairData) = true := by native_decide

lemma getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (List.ofFn f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_ofFn_ge {n : ℕ} (f : Fin n → ℕ) {i : ℕ} (h : n ≤ i) : (List.ofFn f).getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

lemma getD_rep {n x i : ℕ} (h : i < n) : (List.replicate n x).getD i 0 = x := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **Soundness.** An accepted certificate proves `Π(8, 3)`. -/
theorem pi_eight_three_of_check {t : PT} (ht : Pair.check Pair.root t = true) : Pi 8 3 := by
  classical
  intro N v y hmono hvL hy0 hy1 hr hbud
  by_contra hno
  have hQ : (3 - 1) * 8 - 1 = 15 := rfl
  let V : Fin N → List ℕ := fun j => List.ofFn (v j)
  have hlen : ∀ j, (V j).length = 15 := fun j => by simp [V]
  have hget : ∀ j (τ : Fin ((3 - 1) * 8 - 1)), (V j).getD τ 0 = v j τ := by
    intro j τ
    exact getD_ofFn (v j) τ
  have hgood : ∀ j, Good (V j) := by
    intro j
    refine ⟨hlen j, fun a b hab hb => ?_, fun i => ?_⟩
    · have := hget j ⟨a, by omega⟩; have h2 := hget j ⟨b, by omega⟩
      simp only at this h2
      rw [this, h2]; exact hmono j (Fin.mk_le_mk.mpr hab)
    · by_cases hi : i < 15
      · have := hget j ⟨i, by omega⟩; simp only at this
        rw [this]; exact hvL j _
      · show (List.ofFn (v j)).getD i 0 ≤ 8
        rw [getD_ofFn_ge (v j) (by omega)]; omega
  have hB : Bad V := by
    refine ⟨hgood, fun j j' hjj => ?_⟩
    by_contra hfit
    push Not at hfit
    apply hno
    refine ⟨{j, j'}, Finset.card_pair hjj, fun τ => ?_⟩
    rw [Finset.sum_pair hjj]
    have := hfit τ τ.2
    rwa [hget, hget] at this
  have hI : Inv V root ([] : List (Fin N)) := by
    refine ⟨List.nodup_nil, rfl, fun i h1 => absurd h1 (by simp [root]), fun j _ => ?_⟩
    refine ⟨(vle_iff _ _).2 ⟨by simp [root, hlen], fun i hi => ?_⟩,
      List.replicate 15 0, by simp [root], (vle_iff _ _).2 ⟨by simp [hlen], fun i hi => ?_⟩⟩
    · have h15 : i < 15 := by rw [← hlen j]; exact hi
      show (V j).getD i 0 ≤ (List.replicate 15 8).getD i 0
      rw [getD_rep h15]; exact (hgood j).2.2 i
    · show (List.replicate 15 0).getD i 0 ≤ (V j).getD i 0
      rw [getD_rep (show i < 15 by rw [← hlen j]; exact hi)]; exact Nat.zero_le _
  refine check_sound hB y (fun j => (hy0 j).le) hy1 (by exact_mod_cast hr) (fun τ hτ => ?_)
    t root [] hI ht
  calc ∑ j, y j * ((V j).getD τ 0 : ℝ) = ∑ j, y j * (v j ⟨τ, by omega⟩ : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [hget j ⟨τ, by omega⟩]
    _ ≤ _ := hbud ⟨τ, by omega⟩

/-- **Two discards (positive half).** `Π(L, 3)` holds for every `L ≤ 8`. -/
theorem pi_three_of_le {L : ℕ} (hL : L ≤ 8) : Pi L 3 :=
  pi_anti hL (pi_eight_three_of_check pair_accepted)

end Mirup.Profile
