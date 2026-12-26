import Mirup.Cert.Linear

/-!
# The comparison-tree checker (executable)

Mirrors `verify.py` for tags 0 (linear), 1 (price), 2 (split) and 3 (placement).
Nothing here is trusted: `Mirup.Cert.Sound` proves that acceptance implies the theorem.
-/

namespace Mirup.Cert

/-- JSON-like nested arrays of naturals. -/
inductive J where
  | num : ℕ → J
  | arr : List J → J
deriving Inhabited

/-- Parser for nested arrays of natural numbers (untrusted). -/
partial def parseAux (cs : List Char) : Option (J × List Char) :=
  match cs with
  | '[' :: rest =>
    if rest.head? = some ']' then some (.arr [], rest.tail) else
    let rec items (cs : List Char) (acc : Array J) : Option (J × List Char) :=
      match parseAux cs with
      | some (x, ',' :: r) => items r (acc.push x)
      | some (x, ']' :: r) => some (.arr (acc.push x).toList, r)
      | _ => none
    items rest #[]
  | c :: _ =>
    if c.isDigit then
      let ds := cs.takeWhile Char.isDigit
      some (.num (ds.foldl (fun a d => 10 * a + (d.toNat - '0'.toNat)) 0), cs.dropWhile Char.isDigit)
    else none
  | [] => none

def parse (s : String) : J := match parseAux (s.toList.filter (· ≠ '\n')) with
  | some (x, _) => x
  | none => .arr []

def J.nums : J → Option (List ℕ)
  | .arr xs => xs.mapM fun | .num a => some a | _ => none
  | _ => none

/-- Dense row over variables `0..V-1` from positive and negative label lists. -/
def denseOf (V : ℕ) (pos neg : List ℕ) : List ℤ :=
  (List.range V).map fun i => (pos.count i : ℤ) - neg.count i

def mkRow (V : ℕ) (pos neg : List ℕ) (rhs : ℤ) (strict : Bool) : Row :=
  ⟨denseOf V pos neg, rhs, strict⟩

variable (k : ℕ)

/-- Rows of `verify.py`'s `linear`. Variables: sizes `0..n` (index `n` is the last explicit item;
the rejected item is `rej = ∑ |bin|`), then the `k+1` eventual bin loads. With `dummy > 0` the
volume row is strengthened by `dummy` further items of size above `1/k`. -/
def linRows (n : ℕ) (b F G : List (List ℕ)) (last : Bool) (dummy : ℕ) : List Row :=
  let H := k + 1
  let V := n + 1 + H
  let rej := (b.map List.length).sum
  (List.range n).map (fun i => mkRow V [i + 1] [i] 0 false) ++
  F.map (fun f => mkRow V f [] 1 false) ++
  G.map (fun g => mkRow V [] g (-1) true) ++
  [mkRow V [] (List.replicate k n) (-1) true] ++
  (List.range H).flatMap (fun j =>
      (if j < b.length then [mkRow V (b.getD j []) [n + 1 + j] 0 false] else []) ++
      [mkRow V [] [rej, n + 1 + j] (-1) true]) ++
  [mkRow V (List.replicate k (List.range' rej (n + H + 1 - rej))).flatten [] (k * k - dummy)
    (decide (0 < dummy))] ++
  (if last then b.map (fun a => mkRow V [] (a ++ [rej]) (-1) true) else [])

/-- Pairs `(row, weight)`; weights other than the volume row's are multiplied by `k`. -/
def pairsOf (volIdx : ℕ) : List ℕ → List (ℕ × ℕ)
  | i :: w :: rest => (i, if i = volIdx then w else w * k) :: pairsOf volIdx rest
  | _ => []

def linOK (n : ℕ) (b F G : List (List ℕ)) (last : Bool) (dummy : ℕ) (cert : List ℕ) : Bool :=
  cert.length % 2 == 0 &&
  checkLin (linRows k n b F G last dummy)
    (pairsOf k (n + F.length + G.length + 1 + b.length + (k + 1)) cert)

def J.lin? (node : J) : Option (List ℕ) :=
  match node with
  | .arr (.num 0 :: rest) => (J.arr rest).nums
  | _ => none

/-- Prices from suffix sums of differences. -/
def pricesOf (d : List ℕ) : List ℕ := d.tails.dropLast.map List.sum

/-- `verify.py`'s pruned scan over nondecreasing index tuples. `active` holds the nonfits still
dominated by the chosen prefix. -/
def scan (n : ℕ) (p : List ℕ) (mass : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ℕ) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, first, depth, cost, active =>
    decide (k * cost < mass) &&
    (List.range' first (n + 1 - first)).all fun i =>
      -- an index past a `break` is covered by the bound
      decide (k * (cost + (k - 1 - depth) * p.getD i 0) < mass) ||
      (let still := active.filter fun g => decide (depth < g.length) && decide (i ≤ g.getD depth 0)
       still.any (fun g => g.length == depth + 1) ||
       scan n p mass fuel i (depth + 1) (cost + p.getD i 0) still)

def priceOK (n : ℕ) (G : List (List ℕ)) (d : List ℕ) : Bool :=
  let p := pricesOf d
  let mass := p.sum
  d.length == n + 1 && decide (0 < mass) && scan k n p mass (k + 1) 0 0 0 G

def validTuple (n : ℕ) (p : List ℕ) : Bool :=
  decide (0 < p.length) && decide (p.length ≤ k - 1) && p.all (· ≤ n) &&
  decide (p.Pairwise (· ≤ ·))

def J.cells? (node : J) : Option (List (List ℕ)) :=
  match node with
  | .arr xs => xs.mapM J.nums
  | _ => none

/-- Rejection branches: linear (last), price, split, or (with a known tail) a packing. -/
def final : ℕ → J → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → ℕ → Bool → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, node, n, b, F, G, dummy, tk =>
    match node with
    | .arr (.num 0 :: rest) =>
        match (J.arr rest).nums with | some c => linOK k n b F G true dummy c | none => false
    | .arr (.num 1 :: rest) =>
        match (J.arr rest).nums with | some d => priceOK k n G d | none => false
    | .arr [.num 2, pj, yes, no] =>
        match pj.nums with
        | some p => validTuple k n p && final fuel yes n b (F ++ [p]) G dummy tk &&
            final fuel no n b F (G ++ [p]) dummy tk
        | none => false
    | .arr [.num 4, cj, .arr proofs] =>
        match cj.cells? with
        | some cells =>
          tk && cells.length == k + 1 && proofs.length == k + 1 &&
          (cells.flatten.mergeSort (fun a b => decide (a ≤ b)) ==
            List.range (n + 1) ++ List.replicate dummy n) &&
          (cells.zip proofs).all fun (a, pr) =>
            match pr.lin? with
            | some c => linOK k n b F (G ++ [a]) true dummy c
            | none => false
        | none => false
    | _ => false

/-- Placement children, bin by bin, accumulating first-fit failures. -/
def loop (rec : J → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool)
    (n : ℕ) (b F : List (List ℕ)) : ℕ → List (List ℕ) → List J → Bool
  | j, G, cs =>
    if h : j < b.length then
      let a := b[j]
      if a.length = k - 1 then loop rec n b F (j + 1) G cs
      else match cs with
        | c :: cs' => rec c (n + 1) (b.set j (a ++ [n])) (F ++ [a ++ [n]]) G &&
            loop rec n b F (j + 1) (G ++ [a ++ [n]]) cs'
        | [] => false
    else if b.length < k + 1 then
      match cs with
      | [c] => rec c (n + 1) (b ++ [[n]]) (F ++ [[n]]) G
      | _ => false
    else cs.isEmpty
  termination_by j => b.length - j

/-- The refined rejection record (tags 5 and 6 or a plain final proof). -/
def rejOK (n : ℕ) (b F GG : List (List ℕ)) (fail : J) : Bool :=
  match fail with
  | .arr (.num 6 :: parts) =>
      match parts.getLast? with
      | some lastp =>
        let A := parts.length - 1
        (match lastp.lin? with | some c => linOK k n b F GG true A c | none => false) &&
        ((parts.dropLast.zipIdx).all fun (part, d) => final k 100000 part (n + d) b F GG 0 true)
      | none => false
  | .arr (.num 5 :: parts) =>
      match parts.getLast? with
      | some lastp =>
        (lastp.lin?.isSome) &&
        ((parts.zipIdx).all fun (part, d) => final k 100000 part n b F GG d true)
      | none => false
  | _ => final k 100000 fail n b F GG 0 false

def visit : ℕ → J → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, node, n, b, F, G =>
    if k * (k - 1) ≤ n then true else
    match node with
    | .arr (.num 0 :: rest) =>
        match (J.arr rest).nums with | some c => linOK k n b F G false 0 c | none => false
    | .arr (.num 3 :: children) =>
        if b.length = k + 1 then
          match children with
          | fail :: rest =>
            let GG := G ++ (b.filter (fun a => a.length < k - 1)).map (· ++ [n])
            let failOK := match fail.lin? with
              | some c => linOK k n b F G true 0 c
              | none => rejOK k n b F GG fail
            failOK && loop k (visit fuel) n b F 0 G rest
          | [] => false
        else loop k (visit fuel) n b F 0 G children
    | _ => false

def checkTree (node : J) : Bool := visit k 200 node 0 [] [] []

end Mirup.Cert
