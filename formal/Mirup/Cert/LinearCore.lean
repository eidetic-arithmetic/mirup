/-!
# Linear certificates: executable core (no Mathlib)
-/

namespace Mirup.Cert

/-- Pointwise sum of coefficient lists, padding the shorter one with zeros. -/
def addL : List Int → List Int → List Int
  | [], l => l
  | l, [] => l
  | a :: as, b :: bs => (a + b) :: addL as bs

structure Row where
  c : List Int
  rhs : Int
  strict : Bool

/-- Fold the weighted rows. Returns `none` on a bad row index. -/
def combine (rows : List Row) : List (Nat × Nat) → Option (List Int × Int × Bool)
  | [] => some ([], 0, false)
  | (i, w) :: rest =>
    match rows[i]?, combine rows rest with
    | some r, some (c, R, st) =>
        some (addL c (r.c.map ((w : Int) * ·)), R + w * r.rhs, st || (r.strict && decide (0 < w)))
    | _, _ => none

def checkLin (rows : List Row) (pairs : List (Nat × Nat)) : Bool :=
  match combine rows pairs with
  | some (c, R, st) => c.all (fun x => decide (0 ≤ x)) && (decide (R < 0) || (decide (R = 0) && st))
  | none => false

end Mirup.Cert
