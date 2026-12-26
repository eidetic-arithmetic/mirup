# Proof audit: How Small Can a Counterexample to the Modified Integer Round-Up Property Be?

Each claim of [paper.tex](paper.tex) is classified by the evidence for it. Numbers refer to the compiled paper.

- **[L]** Proved in [formal](../../formal/) (Lean 4.38.0-rc2, Mathlib v4.38.0-rc2, no `sorry`) with only the axioms `propext`, `Classical.choice` and `Quot.sound`, as recorded in [AXIOM-AUDIT.txt](../../formal/AXIOM-AUDIT.txt).
- **[L+N]** Proved in Lean, and also trusting `native_decide` to evaluate a checker on stored data or a finite enumeration.
- **[E]** Computed by programs in [experiments](experiments/), not formalized.
- **[C]** Cited from the literature, not proved here.
- **[W]** Written argument or observation in the paper only.

Lean names are in the namespace `Mirup`.

| Claim | Status | Evidence |
|---|---|---|
| Prior bounds, constructions and gap records (Section 1) | [C] | — |
| Theorems 1.1 to 1.4, Corollary 1.5, Proposition 1.6 | [L+N] | Restatements of the results below; Theorem 1.4 and Proposition 1.6 are [L] |
| Lemma 2.1 (label and type LPs agree) | [L] | `Paper.type_lp_iff_label_lp` |
| Lemma 2.2 (price bound) | [L] | `price_bound`, `volume_le` |
| Lemma 2.3 (monotonicity) | [L] | `LPle.comap`, `Seven.LPle_mono` |
| Lemma 2.4 (reinsertion) | [L] | `PacksOn.reinsert` |
| Lemma 2.5 (sorting) | [L] | `mirup_of_sorted` |
| Lemma 2.6 (rescaling) | [L] | `Seven.exists_scale`, `Seven.packed_of_strict` |
| Theorem 3.1 (MIRUP for LP ≤ 7) | [L+N] | `Paper.mirup_lp_le_seven`; `mirup_le_two` to `mirup_le_seven` |
| Lemma 3.2 (gap variables) | [L] | `Cert.dot_nonneg`; at ceiling seven, `Seven.telescope` |
| Lemma 3.3 (price leaves) | [L] | `Cert.price_sound` |
| Lemma 3.4 (exact interval scan) | [L] | `Cert.scan_sound`, `Seven.scan7_sound` |
| Theorem 3.5 (soundness) | [L] | `Cert.checkTree_sound`, `Seven.check_sound` |
| Counts in Table 1 | [E] | The node, leaf and split counts are printed by the checkers in `experiments/comparison-trees` |
| 72 leaves need strict volume (Remark 2.7); distribution of repairs by cardinality (Section 3.4) | [W] | — |
| Example 3.6 (ceiling two) | [L+N] | `tree2_accepted`; the explanation in words is written only |
| Corollary 3.7 (LP > 7, OPT ≥ 10, least LP value attained) | [L+N] | `Paper.counterexample_bounds`, `Paper.least_lp_attained_of_exists`, `Paper.least_lp_attained` |
| Corollary 3.8 (OPT* = ⌈LP*⌉ + 2) | [L+N] | `Paper.least_opt`, from `opt_star`, which is [L] |
| Search method and timings (Section 3.5) | [E] | `experiments/comparison-trees/ceiling-seven/discovery` |
| Corollary 3.9 (first-fit decreasing for LP ≤ 5) | [L+N] | `Paper.ffd_lp_le_five`; `native_decide` also checks that the trees for ceilings 2–5 have no packing leaves |
| Lemma 4.1 (ordered slots) | [L] | `Paper.ordered_slots` |
| Lemma 4.3 (compression) | [L] | `Paper.compression` |
| Lemma 4.4 (ordered charging) | [L] | `Paper.ordered_charging` |
| Theorem 4.5 (one discard) | [L] | `Paper.one_discard_iff` |
| Theorem 4.6 (two discards) | [L+N] | `Paper.two_discards_iff`, which also contains the failure for L ≥ 9 |
| The smaller certificate for L ≤ 7 | [E] | `experiments/profile-boxes` |
| Theorem 4.7 (at least 12 distinct sizes) | [L+N] | `Paper.twelve_sizes` |
| Theorem 4.8 (exact-volume triples) | [L+N] | `Paper.exact_volume_fourteen` |
| Lemma 4.9 (Π(3,5) and Π(3,6)) | [L+N] | `Paper.three_slot_profiles`; also two checkers in `experiments/profile-boxes` |
| Corollary 4.10 (Δ_d = 1 for 5 ≤ d ≤ 13, Φ_s = 1 for 6 ≤ s ≤ 14) | [L+N] | `Paper.exact_volume_max_gap`, with the definitions of Yuan and Sun and their eighteen-item instance |
| Example 5.1 (harmonic instance) | [L] | `Paper.harmonic_instance` |
| Proposition 5.2 (13-size barrier instance) | [L+N] | `Paper.barrier_instance`, `Paper.barrier_basic`; also `experiments/two-discard/barrier.py` |
| Remark 5.3 (scope of the barrier) | [L] | `Paper.barrier_scope` |
| Theorem 6.1 (near-maximum cardinality) | [L] | `Paper.deficiency_theorem` |
| Corollary 6.2 (number of large items) | [L] | `Paper.large_items_bound` |
| Lemmas 6.3–6.5 | [L] | `Paper.deficiency_inequality`, `Paper.cyclic_balancing`, `Paper.clipped_savings` |
| Remarks 6.6 and 6.7 | [L] | `Paper.clipped_savings_delete`, `Paper.heavy_pattern`, `Paper.case_two_range` |
| Corollary 7.1 (structure of a smallest 12-size counterexample) | [L+N] | `Paper.twelve_size_structure`, `Paper.twelve_size_structure_optimal`, `Paper.twelve_size_opt` |
| Π(7,4) on twelve profiles implies MIRUP for at most 12 sizes | [L+N] | First part of `Paper.twelve_size_structure` |
| Proposition 7.2 (criterion for at most D sizes) | [L+N] | `Paper.size_criterion` |
| Remark 7.3 (light vectors) | [L] | `Paper.three_discards_of_light` |
| First failure of the rounding method (Section 7) | [L+N] | `Paper.rounding_first_failure` |
| Search results and cost estimates (Section 9) | [E] | Exploratory; `experiments/greedy-search` |
| Lemma A.1 (price leaves of the two-discard certificate) | [L] | `Pair.leaf_sound` |
| Theorem A.2 (Π(8,3)) | [L+N] | `Profile.pair_accepted`, `Profile.pi_eight_three_of_check`; also `experiments/two-discard/verify.cpp` |
| Theorem B.1 (explicit counterexample) | [L] | `Paper.explicit_counterexample`, `Paper.not_mirup` |
| Lemma B.2 (staggering) | [L] | `Upper.stagger` |
| Lemma B.3 (encoding) | [L] | `Upper.wt_le_of_fits`, `Upper.fits_of_wt_le`, `Upper.job_of_fits`, `Upper.fits_of_job` |
| Lemma B.4 (LP = K) | [L] | `Upper.lp_le`, `Upper.le_lp` |
| Geometry, cut bound and descent (Sections B.1 and B.3) | [L] | `Upper.Core.cut`, `Upper.Core.descent`, `Upper.not_packs` |
| Values of K, N and d | [L] | `Paper.explicit_counterexample`; also `experiments/explicit-counterexample/verify_gap.py` |

## Notes

1. **Appendix B.** The paper and Lean use the same slot lengths, item sizes and trees.
2. **Certificates.** The programs in `experiments` replay every comparison tree and the two-discard certificate independently of Lean. For ceilings 2–6 one checker is in Python and one in C++. For ceiling seven both are in C++.
