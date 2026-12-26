# MIRUP

How small can a counterexample to the modified integer round-up property be? A research paper, its certificates and its Lean formalization.

## Paper I — How small can a counterexample to the modified integer round-up property be?

Nick Etz. [Hexagon 2612.08641](https://hexagonmath.org/2612.08641v1).

[Read the paper (PDF)](papers/01-smallest-mirup-counterexamples/How-Small-Can-a-Counterexample-to-the-Modified-Integer-Round-Up-Property-Be.pdf) · [LaTeX source](papers/01-smallest-mirup-counterexamples/paper.tex) · [Formalization guide](formal/README.md) · [Proof audit](papers/01-smallest-mirup-counterexamples/PROOF-AUDIT.md) · [Checkers and search programs](papers/01-smallest-mirup-counterexamples/experiments/README.md)

The modified integer round-up property (MIRUP) for bin packing says that

$$
\mathrm{OPT}\le\lceil \mathrm{LP}\rceil+1,
$$

where $\mathrm{LP}$ is the value of the Gilmore–Gomory configuration LP. It was disproved in 2026 by constructions of enormous size. We bound the smallest counterexample from below.

- MIRUP holds whenever $\mathrm{LP}\le7$. So every counterexample has $\mathrm{LP}>7$ and needs at least 10 bins.
- MIRUP holds for at most 11 distinct item sizes. So every counterexample has at least 12.
- The least LP value $\mathrm{LP}^*$ of a counterexample exists, and the least optimum is $\mathrm{OPT}^*=\lceil\mathrm{LP}^*\rceil+2$.
- For $k\ge7$ and $\mathrm{LP}\le k$, an instance packs into $k+1$ bins if at least $k(k-1)-\lfloor(k+1)/3\rfloor$ of its items exceed $1/k$.
- If $\mathrm{LP}\le5$, first-fit decreasing already uses at most $\lceil\mathrm{LP}\rceil+1$ bins.

As an application, we extend a result of Yuan and Sun on exact-volume three-item instances. The maximum gap over instances of pattern dimension at most $d$ is 1 for every $5\le d\le13$. They had proved this for $d\le10$ and left $d=11$ open.

The LP bound rests on comparison trees with exact integer certificates. The size bound rests on exact thresholds for discarding bins from a rounded LP solution. We also give an explicit counterexample with $\mathrm{LP}\approx4.3\cdot10^{37}$ and $\mathrm{OPT}=\mathrm{LP}+2$. It has $1.29\cdot10^{38}$ items, about 95 orders of magnitude fewer than the smallest previously published example we know. It adapts Ripatti's slot trees and the shared duration list of Jansen, Ohnesorge and Pirotton.

## Main formal statements

| Result | Lean declaration |
| --- | --- |
| MIRUP for LP ≤ 7 | [`Mirup.Paper.mirup_lp_le_seven`](formal/Mirup/Paper.lean) |
| At least 12 distinct sizes | [`Mirup.Paper.twelve_sizes`](formal/Mirup/Paper.lean) |
| Least LP value and least optimum | [`Mirup.Paper.least_lp_attained`, `least_opt`](formal/Mirup/Paper.lean) |
| Discard thresholds | [`Mirup.Paper.one_discard_iff`, `two_discards_iff`](formal/Mirup/Paper.lean) |
| First-fit decreasing for LP ≤ 5 | [`Mirup.Paper.ffd_lp_le_five`](formal/Mirup/Paper.lean) |
| Exact-volume triples | [`Mirup.Paper.exact_volume_fourteen`, `exact_volume_max_gap`](formal/Mirup/Paper.lean) |
| Near-maximum cardinality | [`Mirup.Paper.deficiency_theorem`](formal/Mirup/Paper.lean) |
| Explicit counterexample | [`Mirup.Paper.explicit_counterexample`](formal/Mirup/Paper.lean) |

These results are formalized in Lean 4.38.0-rc2 with Mathlib v4.38.0-rc2. The near-maximum theorem, the one-discard threshold, the explicit counterexample and the soundness of every certificate checker depend only on propositional extensionality, classical choice and quotient soundness. The LP bound, the statements about the least LP value and optimum, the first-fit bound, the 12-size bound, the two-discard threshold and the exact-volume results also trust `native_decide` to evaluate the checkers on stored certificates. The [axiom audit](formal/AXIOM-AUDIT.txt) lists the axioms of each result, and the proof audit separates formalized claims from written and cited ones.

## Reproduce

Install [elan](https://github.com/leanprover/elan). You also need `python3`, `g++` with C++20, and `xz`. From the repository root, check file integrity, run the independent checkers, build the library, and compare the printed axiom dependencies with the recorded audit.

```sh
bash scripts/verify.sh
```

The script keeps a separate log for each step, prints the log directory and preserves it even if a command fails. Set `VERIFY_LOG_DIR` to choose a directory. The CI workflow retains these logs as artifacts. To run only the integrity check and the independent Python and C++ checkers, without Lean, use `bash scripts/verify.sh --checks-only`.

For the Lean build alone:

```sh
bash scripts/fetch-data.sh
cd formal
lake exe cache get
lake build
lake env lean Audit.lean
```

The ceiling-seven certificate is stored compressed, and `fetch-data.sh` expands it to about 190 MB. Checking it in Lean needs about 5 GB of memory.

Build the manuscript with a TeX distribution providing the AMS packages, Latin Modern and latexmk.

```sh
cd papers/01-smallest-mirup-counterexamples
latexmk -pdf -halt-on-error paper.tex
```

## Scope and credits

The work has not been externally reviewed.

Nick Etz conceived and directed the research project and takes responsibility for the content of the paper. Astra 6.3 (OpenAI) and Claude Opus 5.6 (Anthropic) contributed substantially to the proof strategy, search programs and certificates, the Lean 4 formalization, and the drafting of the manuscript.

The Lean formalization, code and certificate data are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
