import Mirup.Main

/-!
# Ceiling six

`data/ffd6.json` is the ceiling-six tree.
-/

namespace Mirup

open Cert

def data6 : String := include_str "../data/ffd6.json"

set_option trustEvalAsAxioms true in
/-- Native tier: evaluated by the compiler. -/
theorem tree6_accepted : checkTree 6 (parse data6) = true := by native_decide

/-- **MIRUP at ceiling six**, for real sizes and any number of distinct sizes. -/
theorem mirup_le_six {n : ℕ} (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) (hle : ∀ i, s i ≤ 1)
    (hlp : LPle s 6) : Packs s 7 :=
  mirup_of_tree (k := 6) (by norm_num) tree6_accepted s hpos hle (by simpa using hlp)

end Mirup
