import Mirup.Pair.Check

/-!
# Checker for profile certificates `Π(L, r)` with any `r`

Mathlib-free and precompiled. This generalizes `Mirup.Pair.Check` from pairs to groups of `r - 1`
profiles. Vectors are lists of length `Q = (r - 1) L - 1` with entries in `[0, L]`; coordinate `τ`
has budget `τ + 1`. Domains and the operations on them are those of `Mirup.Pair`.
-/

namespace Mirup.Boxes

open Mirup.Pair

/-- Certificate trees. A leaf carries the free price `h` and the coordinate prices `p`. A split
`S k a` asks whether reserved member `k` (or, for `k = 0`, some free member) lies below `a`. -/
inductive BT where
  | L (h : Nat) (p : List Nat)
  | S (k : Nat) (a : List Nat) (yes no : BT)
  deriving Inhabited

/-- The budget left by the upper bounds of the reserved domains `g`. -/
def left (Q : Nat) (rs : List Dom) (g : List Nat) : List Int :=
  (List.range Q).map fun τ =>
    ((τ + 1 : Nat) : Int) - ((g.map fun i => ((rs[i]?.map Dom.U).getD []).getD τ 0).sum : Nat)

/-- All sublists of length `k`. -/
def combos : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (combos k xs).map (x :: ·) ++ combos (k + 1) xs

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Remove the downset of `lim` when it meets the minima of the domain. -/
def forbidIf (d : Dom) (lim : List Int) : Dom :=
  if d.M.any (fun m => vleI m lim) then forbid d lim else d

/-- Pruning against the group `g` of `r - 2` reserved members. -/
def pruneStep (Q r : Nat) (st : Dom × List Dom) (g : List Nat) : Dom × List Dom :=
  if g.length + 2 == r && nodupB g && g.all (· < st.2.length) then
    let u := left Q st.2 g
    if u.any (· < 0) then st
    else (forbidIf st.1 u, st.2.mapIdx fun b d => if g.contains b then d else forbidIf d u)
  else st

def prune (Q r : Nat) (st : Dom × List Dom) : Dom × List Dom :=
  (combos (r - 2) (List.range st.2.length)).foldl (pruneStep Q r) st

def budget (Q : Nat) : List Nat := (List.range Q).map (· + 1)

def leafOK (Q r : Nat) (st : Dom × List Dom) (h : Nat) (p : List Nat) : Bool :=
  decide (h ≤ low p st.1) &&
  decide (dot p (budget Q) + (st.2.map fun d => h - low p d).sum < r * h)

def check (Q r : Nat) : Dom × List Dom → BT → Bool
  | st, BT.L h p => p.length == Q && leafOK Q r (prune Q r st) h p
  | st, BT.S k a yes no =>
    let s := prune Q r st
    a.length == Q &&
    (if k = 0 then
        check Q r (s.1, s.2 ++ [bound s.1 a]) yes &&
        check Q r (forbid s.1 (a.map Int.ofNat), s.2) no
      else
        match s.2[k - 1]? with
        | none => false
        | some d =>
          check Q r (s.1, s.2.set (k - 1) (bound d a)) yes &&
          check Q r (s.1, s.2.set (k - 1) (forbid d (a.map Int.ofNat))) no)

def root (L Q : Nat) : Dom × List Dom := (⟨List.replicate Q L, [List.replicate Q 0]⟩, [])

/-! ## Untrusted parser -/

partial def parseAt (Q : Nat) (b : ByteArray) (i : Nat) : BT × Nat :=
  let (st, en) := nextTok b i
  if en ≤ st then (BT.L 0 [], en)
  else if b[st]! == 76 then Id.run do
    let (s1, e1) := nextTok b en
    let h := natOf b s1 e1
    let mut j := e1
    let mut p : Array Nat := #[]
    for _ in [0:Q] do
      let (s2, e2) := nextTok b j
      p := p.push (natOf b s2 e2)
      j := e2
    return (BT.L h p.toList, j)
  else
    let k := natOf b st en
    let (s2, e2) := nextTok b en
    let a := (List.range (e2 - s2)).map fun t => b[s2 + t]!.toNat - 48
    let (yes, j1) := parseAt Q b e2
    let (no, j2) := parseAt Q b j1
    (BT.S k a yes no, j2)

def parse (Q : Nat) (s : String) : BT := (parseAt Q s.toUTF8 0).1

end Mirup.Boxes
