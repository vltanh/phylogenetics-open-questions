# Testing equal substitution rates and ordered walks on a hemoglobin triplet

An odds bound and a binomial tail give a finite test of equal substitution rates from site equality. For a shared path, a swap of endpoint pairs and a conditional moment bound give a test uniform over orderings and adjacent rates. In modern horse, chimpanzee and rhesus hemoglobins the strongest discrepancies concern a common path and uniform stationary mismatch labels. The historical pair differences leave the equality test undetermined.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/neyman1971.8.json) · [Published comparisons](../neyman1971.8-model-adequacy/README.md)

## Scope of the tests

The equality test permits site-specific names for the states. The repeated-pair test uses a common amino acid alphabet with uniform ancestry. The ordered-walk test permits any common order, adjacent rates and ancestral distribution. Each pooled comparison assumes a common law across chains. The manuscript reports separate chain results, a multiplicity adjustment and a sensitivity analysis for the pair totals in Neyman’s equation (8).

## Data and computation

The [aggregate data](observations.json) derive from UniProtKB records by the UniProt Consortium under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). In horse, chimpanzee and rhesus order, the alpha records are [P01958](https://www.uniprot.org/uniprotkb/P01958/entry), [P69907](https://www.uniprot.org/uniprotkb/P69907/entry) and [P63108](https://www.uniprot.org/uniprotkb/P63108/entry). The beta records are [P02062](https://www.uniprot.org/uniprotkb/P02062/entry), [P68873](https://www.uniprot.org/uniprotkb/P68873/entry) and [P02026](https://www.uniprot.org/uniprotkb/P02026/entry). The [extraction script](extract.py) checks sequence versions, removes a leading methionine where present and compares aligned positions within chains. To verify the aggregates run `python3 -B extract.py DIRECTORY` with the corresponding FASTA files named by accession and extension `.fasta`. The recorded hashes cover each sequence before trimming.

With Python 3.10 or later, `python3 -B calculate.py` checks the [tables](results.json) by exact arithmetic before rounding. Each path row reports mismatches, minimum steps and upper bounds for tilts 2, 4 and 8. Each repeat row gives the maximal mismatch multiplicity and its adjusted tail over unordered labels. Run `python3 -B check.py` for direct state enumeration, exhaustive small order comparisons and checks of the conditional moments within strata.

## Verification

[Transitions](lean/PathAdequacy/Reset.lean) · [Path constraint](lean/PathAdequacy/Minors.lean) · [Endpoint exchange](lean/PathAdequacy/Switch.lean) · [Conditional tests](lean/PathAdequacy/Tests.lean) · [Prefix optimization](lean/PathAdequacy/Prefix.lean)

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/PathAdequacy/Solution.lean). The independent [Challenge](lean/palomar/PathAdequacy/Challenge.lean) contains statement placeholders.

Lean uses an entrywise Euler limit for the transition law and verifies finite weights on ordered vertex indices. The manuscript identifies the limit, derives sampling multiplicities and translates label orders into prefix cuts. Empirical observations and computation are separate from the formal proofs.

## Proof map

| Declaration in `PathAdequacyChallenge` | Manuscript or source |
|---|---|
| `reset_law` | Section 2, equal-choice transition and site probabilities |
| `reset_mul` | Section 2, equal-choice transition and site probabilities |
| `sister_law` | Section 2, equal-choice transition and site probabilities |
| `triple_law` | Section 2, equal-choice transition and site probabilities |
| `distinct_law` | Section 2, equal-choice transition and site probabilities |
| `odds` | Section 2, equal-choice transition and site probabilities |
| `early` | Section 2, equal-choice transition and site probabilities |
| `uniform_mismatch` | Section 2, repeated labeled pairs |
| `path_balance` | Section 3, stationary balance and instantaneous support |
| `geometric` | Section 3, stationary balance and instantaneous support |
| `counterexample` | Section 3, stationary balance and instantaneous support |
| `wag_excluded` | Section 3, stationary balance and instantaneous support |
| `yang_comparisons` | Section 6, likelihood gains for mitochondrial proteins |
| `tp_mul` | Theorem 2, nonnegative minors and the pair constraint |
| `band_step` | Theorem 2, nonnegative minors and the pair constraint |
| `path_tp` | Theorem 2, nonnegative minors and the pair constraint |
| `pair_bound` | Theorem 2, nonnegative minors and the pair constraint |
| `switched` | Theorem 3, exchange of endpoints |
| `shifted` | Theorem 3, exchange of endpoints |
| `edge_product` | Theorem 3, exchange of endpoints |
| `elsewhere` | Theorem 3, invariants of the exchange |
| `same_margins` | Theorem 3, invariants of the exchange |
| `ratio_step` | Theorem 3, adjacent weighted mass inequality |
| `compare_rows` | Theorem 1, comparison of increasing scores |
| `fisher_bound` | Theorem 1, adjacent comparisons of conditional and binomial weights |
| `bino_bound` | Theorem 1, adjacent comparisons of conditional and binomial weights |
| `weighted_step` | Theorem 3, a single tilt with invariant weight |
| `within_stratum` | Theorem 3, conditional product bound |
| `tail_calibration` | Theorem 1, rejection regions from reference tails |
| `tilt_valid` | Theorem 3, normalization and probability calibration |
| `markov` | Theorem 3, normalization and probability calibration |
| `optimum` | Section 4, prefix optimization and deletion of unused labels |
| `cut_identity` | Section 4, prefix optimization and deletion of unused labels |
| `extreme` | Section 4, prefix optimization and deletion of unused labels |
| `union_bound` | Sections 1, 2, 4 and 5, finite calibration |
| `strata` | Sections 1, 2, 4 and 5, finite calibration |
| `ordered_test` | Theorem 3, test for a reported value dominating the true-order bound |
