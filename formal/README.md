# Lean formalization: how small can a MIRUP counterexample be?

Lean 4.38.0-rc2 with Mathlib v4.38.0-rc2. This Lake project verifies every labelled result of
[How Small Can a Counterexample to the Modified Integer Round-Up Property Be?](../papers/01-smallest-mirup-counterexamples/How-Small-Can-a-Counterexample-to-the-Modified-Integer-Round-Up-Property-Be.pdf)
([source](../papers/01-smallest-mirup-counterexamples/paper.tex)). Table 2 of the paper lists the Lean names, and
[PROOF-AUDIT.md](../papers/01-smallest-mirup-counterexamples/PROOF-AUDIT.md) classifies every claim.

`Mirup/Paper.lean` states the main results in the namespace `Mirup.Paper`:

| Declaration | Statement | Axioms beyond the standard three |
|---|---|---|
| `mirup_lp_le_seven` | LP ≤ 7 implies OPT ≤ ⌈LP⌉ + 1 | trees for ceilings 2–7 |
| `counterexample_bounds`, `least_lp_attained_of_exists` | A counterexample has LP > 7 and OPT ≥ 10; if one exists, a least LP value is attained | trees for ceilings 2–7 |
| `explicit_counterexample`, `not_mirup` | The explicit counterexample: LP = K, OPT = K + 2, exactly d distinct rational sizes | none |
| `least_lp_attained` | A least LP value exists and lies in (7, K] | trees for ceilings 2–7 |
| `ffd_lp_le_five` | LP ≤ 5 implies that first-fit decreasing uses at most ⌈LP⌉ + 1 bins | trees for ceilings 2–5, and that they have no packing leaves |
| `least_opt`, `twelve_size_opt` | OPT* = ⌈LP*⌉ + 2; a smallest 12-size counterexample has OPT = 10 | trees for ceilings 2–7; also the two-discard certificate for the second |
| `twelve_sizes` | A counterexample has at least 12 distinct sizes | trees for ceilings 2–7, two-discard certificate |
| `twelve_size_structure`, `twelve_size_structure_optimal` | Structure of a smallest 12-size counterexample, including its basic optimal LP solution; `Π(7,4)` on 12 profiles would exclude it | trees for ceilings 2–7, two-discard certificate |
| `deficiency_theorem`, `large_items_bound`, `deficiency_inequality`, `cyclic_balancing`, `clipped_savings` | Deficiency theorem and its lemmas | none |
| `size_criterion` | If the relevant `Π(k-1, m-k)` hold, MIRUP holds for at most D sizes | trees for ceilings 2–7 |
| `barrier_scope`, `clipped_savings_delete`, `heavy_pattern`, `case_two_range` | Statements made in remarks | none |
| `type_lp_iff_label_lp` | The LP on distinct sizes and the label LP have the same feasible costs | none |
| `ordered_slots`, `compression`, `ordered_charging` | Ordered slots; compression; ordered charging | none |
| `one_discard_iff` | `Π(L,2)` holds iff L ≤ 10 | none |
| `two_discards_iff` | `Π(L,3)` holds iff L ≤ 8 | two-discard certificate |
| `three_slot_profiles` | `Π(3,5)` and `Π(3,6)` hold | two profile certificates |
| `exact_volume_fourteen`, `exact_volume_max_gap` | Exact-volume triples: OPT ≤ m + 1 for at most 14 nonintegral coefficients; the maximum gap is 1 over instances with at most k nonintegral coefficients, 6 ≤ k ≤ 14, and over instances of dimension at most d, 5 ≤ d ≤ 13 | trees for ceilings 2–7, two profile certificates |
| `harmonic_instance` | The harmonic instance | none |
| `barrier_instance` | The 13-size barrier instance | enumeration of eleven-column multisets |
| `barrier_basic` | Its LP solution is basic, with coefficients in (0, 1) | none |
| `three_discards_of_light`, `rounding_first_failure` | Light vectors in `Π(L,4)`; where the rounding method first fails | none; two-discard certificate |

The LP bound comes from `Mirup.mirup_of_tree`: any comparison tree the checker accepts yields the
theorem at that ceiling, and this implication is fully kernel-checked. Ceiling 7 uses a separate
stream format with its own checker, `Mirup.Seven.check_sound`.

## Definitions (`Mirup/Basic.lean`)

- `LPle s c`: finitely many patterns (multisets of item labels, repetition allowed, total size
  ≤ 1) with nonnegative weights of total ≤ c covering every item at least once.
  This is the unrestricted Gilmore–Gomory LP with every item as its own type. `type_lp_iff_label_lp` proves
  that it agrees with the LP on distinct sizes (`TypeLPle`).
- `Packs s H`: an assignment of items to `H` bins with every bin load ≤ 1.

## Trust tiers

| Tier | What | How |
|---|---|---|
| Kernel | Definitions, weak duality, volume bound, LP monotonicity under deletion, small-item reinsertion, linear-certificate soundness, full soundness of the tree checker (`checkTree_sound`), sorting and relabelling glue | `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` |
| Kernel (ceiling 7) | `Seven.check_sound` (soundness of the checker for the ceiling-7 stream format), `packed_of_strict` (rescaling to strict volume), `mirup_of_sorted` | standard axioms only |
| Kernel (rest of the paper) | Deficiency theorem, type LP, ordered slots, compression, `Π(L,2)`, failure of `Π(9,3)`, harmonic instance, soundness of the two-discard checker (`Pair.check_sound`) and of the profile checker (`Boxes.check_sound`), the first-fit soundness theorem (`Cert.firstFit_sorted`), the explicit counterexample | standard axioms only |
| Native | `tree2_accepted`–`tree7_accepted`, `pair_accepted`, `box35_accepted`, `box36_accepted`: the checkers accept the supplied certificates; `noPack2_accepted`–`noPack5_accepted`: the trees for ceilings 2–5 have no packing leaves; `eleven_accepted`: the 1,352,078 eleven-column multisets of the barrier instance all fail | `native_decide` under `set_option trustEvalAsAxioms true`; each adds one named axiom `…_native.native_decide.ax_1_1` |

The parser is untrusted by design: soundness holds for *any* tree the checker accepts.
The certificates are in `data/` (ceilings 2–6, the two-discard certificate `pair.cert`, and the profile certificates `box-3-5.cert` and `box-3-6.cert`) and
`data7/`. `data/bad_*.json` are corrupted trees for testing the checker. The ceiling-7 files (about 190 MB) are stored compressed in
`data7/*.xz`; run `bash scripts/fetch-data.sh` from the repository root to decompress them and check

```
c9eb739c4eb2c0af642951a7f1bfe0b0e530ff5f3cdc389e1ca6ce4f82e3042c  data7/prefix.dat
a814ccd10d239d9301274042789c28c792d3cca2708c4ace81adb2393580419f  data7/tails.dat
```

## Layout

| File | Content |
|---|---|
| `Mirup/Basic.lean` | Instances, patterns, `LPle`, `Packs`, `price_bound`, `volume_le`, `LPle.comap` |
| `Mirup/Reinsert.lean` | Greedy reinsertion of items ≤ 1/k |
| `Mirup/Cert/Linear.lean` | Linear-contradiction certificates and their soundness |
| `Mirup/Cert/Check.lean` | Executable checker for all tags 0–6 (linear, price with the pruned scan, split, placement, packing, dummy and explicit tails), mirrors `verify.py` |
| `Mirup/Cert/Sem.lean` | Semantic invariants; the future-run lemma |
| `Mirup/Cert/Rows.lean` | Every constructed row is a true inequality |
| `Mirup/Cert/Sound.lean` | Pruned price scan (exactness of the pruning), packing leaves (dummy substitution), tail records, placement loop, tree walk: `checkTree_sound` |
| `Mirup/Ceiling5.lean`, `Mirup/Ceiling6.lean` | Native evaluation on the data |
| `Mirup/Main.lean` | Sorting, list-to-assignment conversion, `mirup_of_sorted`, `mirup_of_tree`, `mirup_le_five` |
| `Mirup/Cert/LinearCore.lean` | Mathlib-free executable core of the linear checker |
| `Mirup/Seven/Check.lean` | Mathlib-free checker for the ceiling-7 stream format (mirrors `replay.cpp`), precompiled |
| `Mirup/Seven/Rows.lean` | Rows in gap variables `y_j = x_j - x_{j+1}`, so prefix-sum nonnegativity becomes coefficient nonnegativity; truth of every row |
| `Mirup/Seven/Sound.lean` | Linear leaves (prefix rows use bin excesses `u_j`), interval-skipping price scan |
| `Mirup/Seven/Walk.lean` | Splits, packings, tail records, placements with nonfit pruning, the visit recursion: `check_sound` |
| `Mirup/Seven/Scale.lean` | Rescaling by a factor `c < 1` to make total volume strictly below `k` |
| `Mirup/Ceiling7.lean` | Native evaluation on the ceiling-7 data, `mirup_le_seven` |
| `Mirup/CeilingSmall.lean` | Ceilings 2–4 (`data/ffd2.json`–`ffd4.json`), `mirup_le_two`…`mirup_le_four` |
| `Mirup/Seven/Main.lean` | Optional native executable `check7` (`lake build check7`) |
| `Mirup/Paper.lean` | The main results of the paper |
| `Mirup/Paper/Corollaries.lean` | `MIRUP`; the LP bound in real form, LP > 7 and OPT ≥ 10 for counterexamples |
| `Mirup/Attain.lean`, `Mirup/OptStar.lean` | Attainment of the least LP value; the least optimum |
| `Mirup/TypeLP.lean`, `Mirup/Slots.lean`, `Mirup/Support.lean` | Type LP, ordered slots, support reduction |
| `Mirup/Profile/*` | The profile problem `Π(L, r)`: compression, ordered charging, one and two discards, failure of `Π(9,3)`, light vectors in `Π(L,4)` |
| `Mirup/Pair/*` | Checker for the two-discard certificate `data/pair.cert` and its soundness |
| `Mirup/Boxes/*`, `Mirup/Profile/Triple.lean` | Checker for certificates of `Π(L, r)`, its soundness, `Π(3,5)` and `Π(3,6)` |
| `Mirup/FFD.lean` | First-fit decreasing for LP ≤ 5 |
| `Mirup/ExactVolume/Defs.lean` | The definitions of Yuan and Sun, the dimension count and the bound for 14 coefficients |
| `Mirup/ExactVolume/Remainder.lean`, `Core.lean` | Packing the fractional remainder; adding back the integer parts |
| `Mirup/ExactVolume/Example.lean` | The eighteen-item instance with gap 1 and the maximum gaps |
| `Mirup/Sizes.lean`, `Mirup/Twelve.lean` | At least 12 sizes; the reduction of the 12-size case |
| `Mirup/Deficiency/*` | The deficiency theorem, its lemmas and the bound on the number of large items |
| `Mirup/Harmonic.lean`, `Mirup/BarrierData.lean`, `Mirup/BarrierInstance.lean` | The harmonic and barrier instances |
| `Mirup/Remarks.lean` | Statements made in the remarks of Sections 5 and 6 |
| `Mirup/Upper/Tree.lean`, `Count.lean`, `Request.lean` | Slot trees: geometry, staggering, counts of starts, ends, durations and requests |
| `Mirup/Upper/Descent.lean` | Cut bound and the seven-step descent |
| `Mirup/Upper/Encode.lean`, `Enum.lean` | Encoding by weights up to 15; sorted enumerations |
| `Mirup/Upper/Forest.lean` | The three trees; K + 1 bins do not suffice |
| `Mirup/Upper/Plan.lean` | LP = K and a packing into K + 2 bins |
| `Mirup/Upper/Value.lean`, `Distinct.lean`, `Theorem.lean` | The numbers K and N (generated polynomial identities), the count of distinct sizes, the final theorem |
| `Audit.lean`, `AXIOM-AUDIT.txt` | Axiom audit and its recorded output |

Build, from the repository root: `bash scripts/fetch-data.sh && cd formal && lake exe cache get && lake build`.
Interpreted, the checker accepts `data/ffd5.json` in about 8 s and `data/ffd6.json` in about
2.5 min. The ceiling-7 checker is precompiled (`MirupCore`, `precompileModules = true`) and accepts
the 2,282,416-state certificate in about 5 min, so `lake build Mirup.Ceiling7` takes about 6 min
and needs about 5 GB of memory. Corrupted copies (a wrong multiplier, price, structure, packing
cell or tail record; for ceiling 7 a wrong row index and a damaged tail record) are rejected.

The ceiling-7 manuscript assumes total size strictly below 7 by rescaling; 72 of the 3,986,964
linear leaves use that strictness. `packed_of_strict` formalizes the rescaling.

## Relation to the paper

Every labelled result of the paper is formalized. `Mirup/Upper` formalizes exactly the
instance of Appendix B, with the same slot lengths and item sizes.

Open: decide `Π(7,4)` on twelve profiles (the open problem of the paper). If it holds, `twelve_size_structure` gives at least
13 sizes.
