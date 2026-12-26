import Mirup.Seven.Check
open Mirup.Seven
def main (args : List String) : IO UInt32 := do
  let p ← IO.FS.readFile (args.getD 0 "data7/prefix.dat")
  let t ← IO.FS.readFile (args.getD 1 "data7/tails.dat")
  let pm := parseFile p
  let tm := parseFile t
  IO.println s!"records {pm.size} {tm.size}"
  let ok := check 7 pm tm
  IO.println s!"accepted {ok}"
  return if ok then 0 else 1
