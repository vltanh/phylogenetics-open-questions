# Weighted induced length from incomplete gene trees and short alignments

A modification of wASTRID scores each gene against the candidate restricted to its observed taxa. On exact MSC gene trees it allows conditional calibration and known selection probabilities. For DNA alignments a support-weighted quartet rule is consistent at fixed positive sequence length under a strict Jukes-Cantor clock, independent deletion and decisive coverage. There are masks observing every pair for which pooled weighted BME is inconsistent on the same estimated splits.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/liu2023-weighted.5.json) · [Sources](docs/SOURCES.md)

## Scope

The fixed-length method uses within-locus quartet plurality and requires no calibration pilot. Matched tests on a decisive coverage panel favor induced scoring over wASTRID. With uniform masks the pooled method can be competitive and raw weighting can trail unweighted scoring. The results concern exact optimization. General substitution models, unknown gene-dependent deletion and heuristic search require separate assumptions.

## Exact scoring for small taxon sets

Run `python3 -B scorer.py checks/example.json` with the standard library. Supply a JSON list of loci mapping each observed taxon to an aligned string of uppercase A, C, G or T. Omit missing taxa. The output gives all minimizing trees and the total induced score. The program enumerates unrooted binary trees. The search grows as a double factorial.

The default mark is the winning site count divided by locus length. `--mix 1/32` shrinks marks toward one. `--mix 0` gives every chosen split unit weight. Tied calls are averaged unless `--seed` specifies a random seed for uniform selection. The [Python API](scorer.py) accepts marked splits and supplied calibration factors for the gene-tree model.

Run `python3 -B checks/verify.py` for exact examples and target checks. See the [replication protocol](docs/EXPERIMENTS.md) for the matched [simulation records](checks/results.csv). The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/CalibratedInduced/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/CalibratedInduced/Solution.lean) imports [Main](lean/CalibratedInduced/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/CalibratedInduced/comparator.json) specifies the targets.

Lean proves recursive split bounds, calibration, weighted gap and finite-law risk inequalities, quartet obstructions, Jukes-Cantor site comparisons, plurality and tie averaging, exchangeable mixture and coverage implications and a pooled scoring counterexample. The manuscript supplies the MSC genealogy and sampling arguments, the interpretation of coloured trees and sites, and limiting arguments. The empirical comparisons are executable tests.

[Defs](lean/CalibratedInduced/Defs.lean) gives the conditional score and finite-law model. [Colours](lean/CalibratedInduced/Colours.lean) defines the recursive split score. [Witness](lean/CalibratedInduced/Witness.lean) specifies the trees and masks for the pooled comparison.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `additive_gap` | [Additive](lean/CalibratedInduced/Additive.lean) | Theorem 2, internal lengths and missing splits |
| `exact_calibration` | [Calibration](lean/CalibratedInduced/Calibration.lean) | Theorem 2, conditional cancellation |
| `approximate_calibration` | [Calibration](lean/CalibratedInduced/Calibration.lean) | Theorem 3, calibration error |
| `quartet_coverage` | [Coverage](lean/CalibratedInduced/Coverage.lean) | Theorem 5, population minimizers |
| `estimated_quartet_risk` | [Coverage](lean/CalibratedInduced/Coverage.lean) | Theorem 5, risk across loci |
| `fork_score` | [Dichotomy](lean/CalibratedInduced/Dichotomy.lean) | Lemma 1, binary fork identity |
| `split_dichotomy` | [Dichotomy](lean/CalibratedInduced/Dichotomy.lean) | Lemma 1, displayed and absent splits |
| `finite_sample` | [Finite](lean/CalibratedInduced/Finite.lean) | Theorem 3, finite-law sampling bound |
| `jc_informative_gap` | [JC](lean/CalibratedInduced/JC.lean) | Theorem 5, site patterns |
| `quartet_mixture` | [JC](lean/CalibratedInduced/JC.lean) | Theorem 5, coalescent mixture comparison |
| `plurality_gap` | [Plurality](lean/CalibratedInduced/Plurality.lean) | Theorem 5, count exchange |
| `blended_mark_gap` | [Plurality](lean/CalibratedInduced/Plurality.lean) | Theorem 5, shrunken support and uniform ties |
| `plurality_mark_gap` | [Plurality](lean/CalibratedInduced/Plurality.lean) | Theorem 5, plurality frequency |
| `multinomial_plurality_gap` | [Plurality](lean/CalibratedInduced/Plurality.lean) | Theorem 5, multinomial sum |
| `pooled_coverage` | [Pooled](lean/CalibratedInduced/Pooled.lean) | Proposition 6, cut and mask checks |
| `pooled_gap` | [Pooled](lean/CalibratedInduced/Pooled.lean) | Proposition 6, exact separation |
| `pooled_norm` | [Pooled](lean/CalibratedInduced/Pooled.lean) | Proposition 6, coefficient norm |
| `pooled_robust` | [Pooled](lean/CalibratedInduced/Pooled.lean) | Proposition 6, distance perturbations |
| `pooled_failure` | [Pooled](lean/CalibratedInduced/Pooled.lean) | Proposition 6, caller error and support bounds |
| `raw_quartet_reversal` | [Quartets](lean/CalibratedInduced/Quartets.lean) | Proposition 4, raw reversal |
| `unknown_selection` | [Quartets](lean/CalibratedInduced/Quartets.lean) | Section 3, observational equivalence |
| `split_deficit_from_orders` | [Splits](lean/CalibratedInduced/Splits.lean) | Lemma 1, cyclic-order representation |
| `population_gap` | [Splits](lean/CalibratedInduced/Splits.lean) | Theorem 2, aggregation over masks |
