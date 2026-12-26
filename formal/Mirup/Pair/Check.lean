/-!
# Checker for the two-discard certificate

Mathlib-free and precompiled. Vectors are lists of length 15 (coordinates `τ = 0, …, 14`,
budget `τ + 1`), entries in `[0, 8]`. A domain `⟨U, M⟩` denotes the monotone vectors `v ≤ U`
lying above some `m ∈ M`. The state is the free domain `d0` and the list `rs` of reserved
domains.
-/

namespace Mirup.Pair

/-- Componentwise `≤` on lists of equal length. -/
def vle : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && vle as bs
  | _, _ => false

/-- Componentwise `≤` against an integer bound. -/
def vleI : List Nat → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => decide ((a : Int) ≤ b) && vleI as bs
  | _, _ => false

structure Dom where
  U : List Nat
  M : List (List Nat)

/-- Raise coordinates `≥ c` of `m` to at least `val`. -/
def raise (m : List Nat) (c val : Nat) : List Nat :=
  (List.range m.length).zipWith (fun τ x => if c ≤ τ then max x val else x) m

/-- Lexicographic order, used only to sort before minimizing. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLe as bs)

/-- Keep `v` unless an already kept vector lies below it. -/
def minimize (z : List (List Nat)) : List (List Nat) :=
  z.foldl (fun acc v => if acc.any (fun a => vle a v) then acc else acc ++ [v]) []

/-- The minima replacing `m` when the downset of `lim` is removed. -/
def escapes (U : List Nat) (lim : List Int) (m : List Nat) : List (List Nat) :=
  if vleI m lim then
    (List.range lim.length).filterMap fun c =>
      if lim.getD c 0 < (U.getD c 0 : Int) then some (raise m c ((lim.getD c 0).toNat + 1))
      else none
  else [m]

/-- Remove the downset `{v ≤ lim}` from a domain. -/
def forbid (d : Dom) (lim : List Int) : Dom :=
  { d with M := minimize ((d.M.flatMap (escapes d.U lim)).mergeSort lexLe) }

/-- Intersect a domain with the downset of `a`. -/
def bound (d : Dom) (a : List Nat) : Dom :=
  { U := List.zipWith min d.U a, M := d.M.filter (fun m => vle m a) }

/-- The complementary budget `e - U`. -/
def comp (U : List Nat) : List Int :=
  (List.range U.length).zipWith (fun τ (u : Nat) => ((τ + 1 : Nat) : Int) - (u : Int)) U

/-- Pruning against reserved domain `i`. -/
def pruneStep (st : Dom × List Dom) (i : Nat) : Dom × List Dom :=
  match st.2[i]? with
  | none => st
  | some di =>
    let u := comp di.U
    (forbid st.1 u, st.2.mapIdx fun b d => if b = i then d else forbid d u)

def prune (st : Dom × List Dom) : Dom × List Dom :=
  (List.range st.2.length).foldl pruneStep st

def dot (p m : List Nat) : Nat := (List.zipWith (· * ·) p m).sum

def low (p : List Nat) (d : Dom) : Nat := d.M.foldl (fun acc m => min acc (dot p m)) (10 ^ 15)

def budget : List Nat := (List.range 15).map (· + 1)

def leafOK (st : Dom × List Dom) (p : List Nat) : Bool :=
  let h := min (10 ^ 8) (low p st.1)
  decide (dot p budget + (st.2.map fun d => h - low p d).sum < 3 * h)

def sortedB : List Nat → Bool
  | a :: b :: t => decide (a ≤ b) && sortedB (b :: t)
  | _ => true

/-- Certificate trees. -/
inductive PT where
  | X
  | L (p : List Nat)
  | S (k : Nat) (a : List Nat) (yes no : PT)
  deriving Inhabited

def okVec (a : List Nat) : Bool := a.length == 15 && a.all (· ≤ 8) && sortedB a

def check : Dom × List Dom → PT → Bool
  | st, PT.X => (prune st).2.any (fun d => d.M.isEmpty)
  | st, PT.L p => p.length == 15 && leafOK (prune st) p
  | st, PT.S k a yes no =>
    let s := prune st
    okVec a && decide (k ≤ s.2.length) &&
    (if k = 0 then
        check (s.1, s.2 ++ [bound s.1 a]) yes &&
        check ({ s.1 with M := (forbid s.1 (a.map Int.ofNat)).M }, s.2) no
      else
        match s.2[k - 1]? with
        | none => false
        | some d =>
          check (s.1, s.2.set (k - 1) (bound d a)) yes &&
          check (s.1, s.2.set (k - 1) (forbid d (a.map Int.ofNat))) no)

def root : Dom × List Dom := (⟨List.replicate 15 8, [List.replicate 15 0]⟩, [])

/-! ## Untrusted parser -/

def isWs (c : UInt8) : Bool := c == 32 || c == 10 || c == 13 || c == 9

/-- Read the next whitespace-separated token as a byte range. -/
def nextTok (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut j := i
  while j < b.size && isWs b[j]! do j := j + 1
  let st := j
  while j < b.size && !isWs b[j]! do j := j + 1
  return (st, j)

def natOf (b : ByteArray) (st en : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [st:en] do v := 10 * v + (b[k]!.toNat - 48)
  return v

partial def parseAt (b : ByteArray) (i : Nat) : PT × Nat :=
  let (st, en) := nextTok b i
  if en ≤ st then (PT.X, en)
  else if b[st]! == 88 then (PT.X, en)
  else if b[st]! == 76 then Id.run do
    let mut j := en
    let mut p : Array Nat := #[]
    for _ in [0:15] do
      let (s2, e2) := nextTok b j
      p := p.push (natOf b s2 e2)
      j := e2
    return (PT.L p.toList, j)
  else
    let k := natOf b st en
    let (s2, e2) := nextTok b en
    let a := (List.range (e2 - s2)).map fun t => b[s2 + t]!.toNat - 48
    let (yes, j1) := parseAt b e2
    let (no, j2) := parseAt b j1
    (PT.S k a yes no, j2)

def parse (s : String) : PT := (parseAt s.toUTF8 0).1

end Mirup.Pair
