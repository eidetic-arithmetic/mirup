import Mirup.Cert.Sound

/-!
# Ceiling five: the comparison tree

The certificate `data/ffd5.json` is the ceiling-five tree. Acceptance is
evaluated by `native_decide` (trusts the Lean compiler); everything else is kernel-checked.
-/

namespace Mirup.Cert

def data5 : String := include_str "../data/ffd5.json"

set_option trustEvalAsAxioms true in
/-- Native tier: evaluated by the compiler. -/
theorem tree5_accepted : checkTree 5 (parse data5) = true := by native_decide

/-- Every sorted instance of items larger than `1/5` with LP at most five packs in six bins. -/
theorem ceiling5_sorted {N : ℕ} {s : ℕ → ℝ} (H : Hyp 5 N s) : Packed 5 N s :=
  checkTree_sound H tree5_accepted

end Mirup.Cert
