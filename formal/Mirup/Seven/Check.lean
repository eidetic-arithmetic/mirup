import Mirup.Cert.LinearCore
import Std.Data.HashMap

/-!
# Checker for the ceiling-seven certificate format (`prefix.dat`, `tails.dat`)

Mirrors `replay.cpp`. Sizes enter through `x_i = k s_i - 1`. Rows are written in the gap
variables `y_j = x_j - x_{j+1}` (with `x_{n+1} = 0`), so `replay.cpp`'s requirement that all
prefix sums of the combined `x`-coefficients be nonnegative becomes plain nonnegativity of the
combined `y`-coefficients, and `checkLin` applies verbatim. Bin-excess variables `u_j` follow the
`y` block. Nothing here is trusted.
-/

namespace Mirup.Seven

open Mirup.Cert

/-- Coefficients of `∑_{i ∈ a} x_i` in the gap variables `y_0..y_n`. -/
def yvec (n : Nat) (a : List Nat) : List Int :=
  (List.range (n + 1)).map fun j => ((a.filter (· ≤ j)).length : Int)

def negL (l : List Int) : List Int := l.map (- ·)

def unitL (m j : Nat) (c : Int) : List Int := (List.range m).map fun i => if i = j then c else 0

structure St7 where
  r : Nat
  key : String
  bins : List (List Nat)
  yes : List (List Nat)
  no : List (List Nat)

variable (k : Nat)

/-- `replay.cpp`'s rows, in its index order. `pre` is the prefix mode (`extra < 0`). -/
def rows7 (st : St7) (n : Nat) (pre : Bool) (dummy : Nat) : List Row :=
  let m := st.bins.length
  let z := List.replicate m (0 : Int)
  let fitRow : List Nat → Row := fun a => ⟨yvec n a ++ z, (k : Int) - a.length, false⟩
  st.bins.map fitRow ++ st.yes.map fitRow ++
  st.no.map (fun a => ⟨negL (yvec n a) ++ z, -((k : Int) - a.length), true⟩) ++
  [⟨negL (yvec n [n]) ++ z, 0, true⟩, ⟨yvec n [n] ++ z, (k : Int) - 1, false⟩] ++
  (st.bins.zipIdx.map fun (a, j) =>
    if pre then ⟨yvec n (a ++ [st.r]) ++ unitL m j (-1), (k : Int) - a.length - 1, false⟩
    else ⟨negL (yvec n (a ++ [st.r])) ++ z, -((k : Int) - a.length - 1), true⟩) ++
  [if pre then ⟨negL ((yvec n [st.r]).map ((k : Int) * ·)) ++ List.replicate m 1, 0, true⟩
   else ⟨yvec n (List.range (n + 1)), (k : Int) * k - n - 1 - dummy, decide (0 < dummy)⟩]

def labelsOK (st : St7) (n : Nat) : Bool :=
  decide (st.r ≤ n) && (st.bins ++ st.yes ++ st.no).all (·.all (· ≤ n))

def linOK7 (st : St7) (n : Nat) (pre : Bool) (dummy : Nat) (pairs : List (Nat × Nat)) : Bool :=
  labelsOK st n && checkLin (rows7 k st n pre dummy) pairs

/-! ### Prices with interval skipping -/

def suffixSums : List Nat → List Nat
  | [] => []
  | x :: d => (x :: d).sum :: suffixSums d

/-- `replay.cpp`'s scan. Within each interval of indices with identical comparison outcomes only
its smallest index is tested. -/
def scan7 (n : Nat) (p : List Nat) (total : Nat) : Nat → Nat → Nat → Nat → List (List Nat) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, lo, depth, cost, active =>
    decide (k * cost < total) &&
    (decide (k - 1 ≤ depth) ||
      let rec go : Nat → Nat → Bool
        | 0, _ => false
        | g + 1, i =>
          if n < i then true
          else if k * (cost + (k - 1 - depth) * p.getD i 0) < total then true
          else
            let live := active.filter fun f => decide (depth < f.length) && decide (i ≤ f.getD depth 0)
            let next := live.foldl (fun acc f => min acc (f.getD depth 0 + 1)) (n + 1)
            (live.any (fun f => f.length == depth + 1) ||
              scan7 n p total fuel i (depth + 1) (cost + p.getD i 0) live) &&
            go g next
      go (n + 2) lo)

def price7 (st : St7) (n : Nat) (w : List Nat) : Bool :=
  let p := suffixSums w
  let total := p.sum
  let forbidden := st.no ++ st.bins.map (· ++ [st.r])
  w.length == n + 1 && decide (0 < total) && scan7 k n p total (k + 1) 0 0 0 forbidden

/-! ### Reading the integer streams -/

abbrev Strm := Array Int

def rd (d : Strm) (pos : Nat) : Option (Int × Nat) := if h : pos < d.size then some (d[pos], pos + 1) else none

def rdPairs (d : Strm) : Nat → Nat → Option (List (Nat × Nat) × Nat)
  | 0, pos => some ([], pos)
  | c + 1, pos => do
    let (j, p1) ← rd d pos
    let (w, p2) ← rd d p1
    if 0 ≤ j && 0 < w then
      let (rest, p3) ← rdPairs d c p2
      some ((j.toNat, w.toNat) :: rest, p3)
    else none

def rdNats (d : Strm) : Nat → Nat → Option (List Nat × Nat)
  | 0, pos => some ([], pos)
  | c + 1, pos => do
    let (x, p1) ← rd d pos
    if 0 ≤ x then
      let (rest, p2) ← rdNats d c p1
      some (x.toNat :: rest, p2)
    else none

def rdPattern (n : Nat) (d : Strm) (pos : Nat) : Option (List Nat × Nat) := do
  let (len, p1) ← rd d pos
  if 0 ≤ len && len ≤ 6 then
    let (a, p2) ← rdNats d len.toNat p1
    if a.all (· ≤ n) && decide (a.Pairwise (· ≤ ·)) then some (a, p2) else none
  else none

/-- A linear leaf: `count` pairs follow. -/
def linLeaf (st : St7) (n : Nat) (pre : Bool) (dummy : Nat) (d : Strm) (count : Int) (pos : Nat) :
    Option Nat := do
  if 0 < count then
    let (pairs, p1) ← rdPairs d count.toNat pos
    if linOK7 k st n pre dummy pairs then some p1 else none
  else none

/-- Proofs after a rejection with `dd` explicit tail items (`check` in `replay.cpp`). -/
def check7 (d : Strm) : Nat → St7 → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, st, dd, pos => do
    let n := st.r + dd
    let (tag, p1) ← rd d pos
    if 0 < tag then linLeaf k st n false 0 d tag p1
    else if tag = -1 then
      let (w, p2) ← rdNats d (n + 1) p1
      if price7 k st n w then some p2 else none
    else if tag = -2 then
      let (a, p2) ← rdPattern n d p1
      let p3 ← check7 d fuel { st with yes := st.yes ++ [a] } dd p2
      check7 d fuel { st with no := st.no ++ [a] } dd p3
    else if tag = -3 then
      let rec cells : Nat → Nat → List (List Nat) → Option (List (List Nat) × Nat)
        | 0, pos, acc => some (acc, pos)
        | c + 1, pos, acc => do
          let (a, q1) ← rdPattern n d pos
          let (cnt, q2) ← rd d q1
          let q3 ← linLeaf k { st with no := st.no ++ [a] } n false 0 d cnt q2
          cells c q3 (acc ++ [a])
      let (cs, p2) ← cells (k + 1) p1 []
      if cs.flatten.mergeSort (fun a b => decide (a ≤ b)) == List.range (n + 1) then some p2
      else none
    else none

/-- A separate rejection record. -/
def reject7 (rest : Std.HashMap String Strm) (st : St7) : Bool :=
  match rest[st.key]? with
  | none => false
  | some d => Option.isSome do
    let (tag, p1) ← rd d 0
    if tag = -1 then
      let (w, p2) ← rdNats d (st.r + 1) p1
      if price7 k st st.r w && p2 == d.size then some () else none
    else if tag = -4 then
      let (a, p2) ← rd d p1
      if 0 < a && a ≤ k * (k - 1) then
        let rec tails : Nat → Nat → Nat → Option Nat
          | 0, _, pos => some pos
          | c + 1, i, pos => do
            let q ← check7 k d 100000 st i pos
            tails c (i + 1) q
        let p3 ← tails a.toNat 0 p2
        let (cnt, p4) ← rd d p3
        let p5 ← linLeaf k st st.r false a.toNat d cnt p4
        if p5 == d.size then some () else none
      else none
    else none

/-- Place item `st.r` into bin `j` (`State::place`). -/
def place (st : St7) (j : Nat) : St7 :=
  let n := st.r
  let no' := (List.range j).foldl (fun no h =>
      let a := st.bins.getD h []
      if a.length < k - 1 then
        no.filter (fun f => !(f.length == a.length + 1 && a.isPrefixOf f)) ++ [a ++ [n]]
      else no) st.no
  let bins' := if j = st.bins.length then st.bins ++ [[n]]
    else st.bins.set j (st.bins.getD j [] ++ [n])
  { r := n + 1, key := st.key.push (Char.ofNat (48 + j)), bins := bins', yes := st.yes, no := no' }

def visit7 (pref rest : Std.HashMap String Strm) : Nat → St7 → Strm → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, st, d, pos =>
    if st.r = k * (k - 1) then some pos else do
    let (tag, p1) ← rd d pos
    if tag ≠ 0 then linLeaf k st st.r true 0 d tag p1 else do
    let p2 ← if st.bins.length = k + 1 then do
        let (t2, q1) ← rd d p1
        if t2 ≠ 0 then linLeaf k st st.r false 0 d t2 q1
        else if reject7 k rest st then some q1 else none
      else some p1
    let rec kids : Nat → Nat → Nat → Option Nat
      | 0, _, pos => some pos
      | c + 1, j, pos =>
        if j < k + 1 && j ≤ st.bins.length then
          if j < st.bins.length && (st.bins.getD j []).length = k - 1 then kids c (j + 1) pos
          else
            let st' := place k st j
            if st'.r = 12 then
              match pref[st'.key]? with
              | some z => do
                let e ← visit7 pref rest fuel st' z 0
                if e == z.size then kids c (j + 1) pos else none
              | none => none
            else do
              let q ← visit7 pref rest fuel st' d pos
              kids c (j + 1) q
        else some pos
    kids (k + 2) 0 p2

def check (pref rest : Std.HashMap String Strm) : Bool :=
  match pref["-"]? with
  | some z => visit7 k pref rest 100 ⟨0, "", [], [], []⟩ z 0 == some z.size
  | none => false

/-! ### Untrusted parser for `key n v₁ … vₙ` records -/

def parseFile (s : String) : Std.HashMap String Strm := Id.run do
  let b := s.toUTF8
  let mut m : Std.HashMap String Strm := {}
  let mut i := 0
  let sz := b.size
  let mut fuel := sz + 1
  while i < sz && fuel > 0 do
    fuel := fuel - 1
    -- skip whitespace
    while i < sz && (b[i]! == 32 || b[i]! == 10 || b[i]! == 13 || b[i]! == 9) do i := i + 1
    if i ≥ sz then break
    -- key
    let st := i
    while i < sz && !(b[i]! == 32 || b[i]! == 10 || b[i]! == 13 || b[i]! == 9) do i := i + 1
    let key := String.fromUTF8! (b.extract st i)
    -- integers
    let mut vals : Array Int := #[]
    let mut first := true
    let mut cnt := 0
    let mut need := 1
    while cnt < need && i < sz do
      while i < sz && (b[i]! == 32 || b[i]! == 10 || b[i]! == 13 || b[i]! == 9) do i := i + 1
      let mut neg := false
      if i < sz && b[i]! == 45 then neg := true; i := i + 1
      let mut v : Int := 0
      while i < sz && b[i]! ≥ 48 && b[i]! ≤ 57 do
        v := 10 * v + (b[i]!.toNat - 48 : Nat)
        i := i + 1
      let val := if neg then -v else v
      if first then need := val.toNat + 1; first := false
      else vals := vals.push val
      cnt := cnt + 1
    m := m.insert key vals
  return m

end Mirup.Seven
