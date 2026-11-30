# Verification and exact statement correspondence

## Status

**Source-reviewed, uncompiled Lean draft.** No `lake build`, Lean elaboration, kernel verification, executed axiom audit, Comparator, NanoDa or registry submission was performed. The requested deliverable is a reviewed proof draft. Independent computation and source comparison do not replace kernel verification.

The project is pinned to Lean/Mathlib `v4.37.0-rc1`; `lake-manifest.json` follows the Fischer reference. The proof library and Solution contain no `sorry`, `admit` or custom `axiom` declarations. The independent Challenge has 26 intentional proof holes. `scripts/Audit.lean` contains commands for a future axiom audit; the permitted/expected set in metadata is not a computed result.

## Numbered paper results

All names below are in namespace `UMDCBias`; Challenge/Solution restatements use `UMDCBiasChallenge`.

| Paper | Exact public targets | Source module |
| --- | --- | --- |
| Lemma 1 | `Tree.root_rotation_nondecreasing`; `Tree.common_clade_root_clamp` | `RootMovement.lean` |
| Theorem 2 | `Tree.rooted_graft_cost`; `Tree.umdc_graft` | `Grafting.lean` |
| Theorem 3 | `all_shapes_at_least_six_have_bad_core`; `six_tip_core_threshold_sharp` | `Shapes.lean` |
| Proposition 4 | `five_cost_table`; `five_pointwise_dominance`; `five_expected_gaps`; `five_gaps_positive`; `five_laws_normalize`; `half_parameter_gaps`; `five_candidate_rooting`; `Tree.grafted_candidate_rooting`; `Tree.grafted_candidate_same_score` | `Five.lean` |
| Theorem 2 / Proposition 4 | `Tree.five_grafted_gaps` | `Five.lean` |
| Theorem 5 | `Tree.full_umdc_budget` | `Five.lean`, supported by `Budget.lean` |
| Lemma 6 | `collapse_tail_bound`; `mixed_collapse_tail_uniform`; `isolation_union_bound` | `CollapseTail.lean`; `Probability.lean` |
| Theorem 7 | `finite_mixture_gap`; `grafted_expected_advantage` | `Probability.lean` |
| Corollary 8 | `isolation_threshold` | `Probability.lean` |
| Theorem 9 | `sample_umdc_truth_probability_bound` | `Statistics.lean` |
| Theorem 10 | `iid_umdc_eventually_wrong`; `strict_witness_excludes_minimizer` | `Statistics.lean` |

The exact target types and explicit binder order are recorded in the independent interfaces. `python3 lean/scripts/sync_interfaces.py --check` compares canonical definitions and all 26 complete statement headers. `checks/package.py` also checks agreement with the comparator list and metadata.

## Substantive definitions and hypotheses

`Tree.lineages` recursively counts maximal descendant components inside a species clade. `Tree.dc` sums their extra lineages. `Tree.placements` enumerates an attachment root and every root inside a component; `Tree.rootings` combines both sides. `Tree.umdc` takes the actual finite minimum. `Tree.graft` substitutes arbitrary rooted blocks. These are substantive tree definitions, not abstract scores assumed to have the desired contraction property.

The root-clamp theorem assumes a valid species tree, that the moving block is one of its clades, disjoint attachment components and an actual interior/attachment placement. The graft identity assumes separated block supports, equal gene/species support inside each block, complete valid macro trees and valid grafted trees. The all-shape theorem uses recursive pendant collapse, with no deleted tips. The score budget requires a valid full gene representative but does not assume it respects the species blocks.

The finite expected-score theorem explicitly quantifies a finite probability law, actual gene trees, a good event, a good-event block graft, and exact conditional quotient cell probabilities. The positive score gap is derived from the literal UMDC functions. The full-data linear budget is proved, not supplied as a favorable-event assumption.

The collapse tail is proved from a continuous first-holding-time recurrence by integration; finite mixtures over entering counts and a union bound need no independence of stem failures. The statistical statements use actual score differences, with square integrability and pairwise independence for the finite bound, and integrability, pairwise independence and identical distribution for the strong law. The finite bound controls the probability that **truth beats or ties the competing root**, hence the probability of returning truth.

## Identified application/background boundary

The paper's unnumbered MSC application supplies the following bridges with full mathematical explanations and citations:

- The published quintet vector is the genuine MSC topology law at the specified lengths.
- The first-holding-time recurrence describes the Kingman population process.
- Conditioning on complete block collapse leaves an independent quintet process above the block tops; this gives the exact finite cell laws.
- A pendant quotient of the unlabeled shape selects literal disjoint labeled blocks covering all leaves. Unrooted observations permit compatible root/child-order representatives.
- Positive internal lengths and long separate isolation stems can be completed to positive ultrametric lengths by extending terminal single-lineage edges.

These steps do not appear as new numbered Lean theorems or custom axioms. The encoded model does not construct a general tree-valued continuous-time MSC probability space. The source-proved conditional statements and the complete hand instantiation are distinguished throughout.

## Independent exact computation

Run `python3 checks/verify.py` from this directory. The checker uses only the Python standard library and exact `Fraction` arithmetic. It does not call Lean or estimate probabilities by simulation.

| Check | Coverage | Purpose |
| --- | ---: | --- |
| Actual quintet UMDC costs | 45 cells | Recomputes the published five-taxon input |
| Quintet MSC laws | 54 laws | 27 rational exponential parameter triples for each of two shapes, via labeled Kingman histories |
| Graft identities | 11,700 cases | Includes conflicting gene/species block topologies |
| All-shape extraction | 19,759 shapes | Every unlabeled binary shape with 6–16 tips; literal block substitution and same unrooted splits |
| Six-to-eight certificates | 40 shapes | Complete requested finite range, saved in `results.json` |
| Full-data score budgets | 630 cells | 105 six-tip unrooted gene trees against each of six species shapes |
| Genuine finite-length MSC counterexamples | 6 shapes | All six-tip shapes, core lengths `log 2`, isolation length `log 65536`, exact positive expected advantage |

The checker compares recursive root placement against an independent graph-edge enumeration and compares maximal-clade counts against an LCA-path reconciliation cost. The mathematical unrestricted proofs are not inferred from these finite counts.

The witness command was also exercised on the saved six-tip example. It checks identical unrooted splits, positive branch lengths and a positive certified margin. Invalid/unterminated quoted labels and empty labels are rejected.

## Source and document review

Independent agents checked root-clamp case coverage, actual-minimum graft contraction, the shape threshold and its limited sharpness claim, exact quintet gap algebra, linear common-clade cancellation, finite good-event factorization and the direction of the statistical event. Pinned Mathlib signatures for finite minima, bounded variance, variance of independent sums, Chebyshev and the strong law were inspected. Source hardening made the source species tree explicit in a clade inference and reversed the `Finset.sum_apply` rewrite to match a pointwise variance sum.

The paper was built with `latexmk` and every page was rendered with Poppler for visual inspection. The final PDF has no overfull boxes, clipped equations or duplicate equation numbers. The reproducible archive includes the paper, all sources, the witness command, exact check output, pinned dependency files, official v0.4 metadata and a SHA-256 manifest. Its deterministic integrity checker verifies file contents and the complete 26-target alignment.

## Reproduction commands

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
cd docs
latexmk -pdf paper.tex
```

To rebuild the archive after intentional edits, use `python3 checks/package.py`. Future formal validation commands appear in the README and are explicitly unexecuted.
