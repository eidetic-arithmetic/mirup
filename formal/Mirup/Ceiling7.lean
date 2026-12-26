import Mirup.Main
import Mirup.Seven.Scale

/-!
# Ceiling seven

`data7/prefix.dat` and `data7/tails.dat` are the ceiling-seven certificate files.
-/

namespace Mirup

open Cert Seven

def data7prefix : String := include_str "../data7/prefix.dat"
def data7tails : String := include_str "../data7/tails.dat"

set_option trustEvalAsAxioms true in
/-- Native tier: evaluated by the compiler. -/
theorem tree7_accepted : Seven.check 7 (parseFile data7prefix) (parseFile data7tails) = true := by
  native_decide

/-- **MIRUP at ceiling seven**, for real sizes and any number of distinct sizes. -/
theorem mirup_le_seven {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s 7) : Packs s 8 :=
  mirup_of_sorted (k := 7) (by norm_num)
    (fun _ _ H => packed_of_strict H (fun _ H' hs => check_sound H' hs tree7_accepted))
    s hpos hle (by simpa using hlp)

end Mirup
