# Verification record and paper–Lean correspondence

**Source-reviewed draft; not compiled.** The user requested no compilation. No Lean kernel-check, successful `lake build`, comparator execution, or human peer review is claimed. The library and Solution have complete proof scripts with no placeholders or custom axioms; this is a source-level statement. A future dependency audit is supplied for use after building.

## Matching statements

| Paper | Lean declarations in `SpeciesSplit.Main` / `SpeciesSplit.Represented` | Exact boundary |
|---|---|---|
| Lemma 1 | `duplication_triplet`, `mono_cut_identity`, `mono_clone_identity`, `neutral_match_value`, `neutral_penalty_value`, `pair_count_value` | Literal binary-tree recursion, eight Boolean assignments, nine-outcome neutral experiment, actual two-element subsets. |
| Theorem 2 | `profile_signed_cut` | Exact canonical-row score equals constant plus signed edge rows. The collected graph formula appears immediately afterward as an unnumbered interpretation. |
| Theorem 3 | `clone_score_formula`, `aligned_score`, `clone_score_lower`, `clone_alignment_strict`, `default_alignment` | Exact two-copy score and lower bound; no desired reduction inequality is a hypothesis. |
| Theorem 4 | `default_reduction`, with `proper_of_positive_cut`, `proper_sum_lift` | Both directions of the finite threshold equivalence, including nontrivial colorings. No NP-completeness axiom. |
| Proposition 5 | `cut_capacity_nonnegative`, `residual_score_identity`, `unary_shift`, `conditional_minimum_lifts` | Exact residual substitution and optimality transfer. Standard max-flow correctness is an external algorithmic ingredient. |
| Theorem 6 | `represented_count_clone`, `structure_count_clone`, `represented_clone_formula`, `represented_small_forces_agreement`, `represented_agrees_formula` | Actual per-species presence and pair counts, clone score, forced agreement below one. |
| Lemma 7 | `ratio_lower`, `ratio_upper`, `represented_threshold_gap` | Both ratio bounds, including zero numerator/denominator cases, and strict rational threshold gap. |
| Theorem 8 | `represented_padding_reduction`, with `padded_card`, `padded_cut_extension`, `padded_cut_bound`, `cutMass_eq_cast`, `polynomial_padding_size` | Full finite iff for explicit disjoint-edge padding and integer cut threshold; no desired reduction inequality assumed. |

All numbered paper results have this correspondence. The Palomar Challenge repeats the canonical definitions exactly and exposes every named declaration above. The Solution repeats the same theorem signatures and supplies the library proofs. `lean/scripts/check_package.py` checks both definition and signature equality without compiling.

## What is outside Lean

- Translation from arbitrary raw biological tree files to valid distinct canonical rows. The paper supplies the shared-label/component argument, and independent Python starts from literal trees to test it.
- Canonical-row validity for arbitrary user input: the solver validates three distinct labels, sorts cherry labels, and groups equal rooted topologies. The Lean algebra permits degenerate rows, which are not silently treated as biological inputs.
- The standard NP-completeness of simple unweighted Max Cut (Garey–Johnson–Stockmeyer 1976), the polynomial encoding/verification argument, padding to other fixed weights, and the max-flow algorithm's complexity.
- Generic gene-tree scoring, species-tree search outside the single initial species, finite-precision execution, and realized simulated null lookup tables. The exact-neutral species-specific denominator is now included.

These are explicit boundaries rather than assumed premises disguised as proved conclusions. The corresponding complexity conclusions in the paper are ordinary mathematical proofs using the cited standard results.

## Executed independent checks

`python checks/verify.py` completed successfully:

| Check | Cases |
|---|---:|
| Literal-tree score versus coefficient formula, arbitrary profiles and several rational weights | 1,488 |
| Exact negative-cover solver versus exhaustive proper splits, arbitrary profiles | 56 optima |
| Exact solver versus the Max-Cut optimum formula, every nonempty graph on four vertices | 63 optima |
| Separate parent-agent nested-tree reduction check | 63 graphs; 4,306 proper assignments |
| Separate parent-agent signed-cut check | 40 profiles; 1,280 assignments |
| Represented-locus literal score versus implementation | 808 arbitrary assignments |
| Represented-locus reference oracle versus literal exhaustive optimum | 28 profiles |
| Independent represented-locus reduction audit | 136 literal profiles; 56 actual padded witnesses |
| All realizable padding-color counts in small examples | 2,736 threshold cases |
| Independent rational padding-gap checks | 465 cases |

The literal scorer computes LCA images and strong duplications recursively, extracts maximal intraspecific components, and compares common-label rooted triplets. It does not merely evaluate the formula under test. The solver uses exact `Fraction` capacities; each conditioned-flow result is checked against the original signed objective. These finite checks are useful evidence but do not replace the unbounded proof.

## Source review

The root agent independently checked the reduction, score conventions, and Boolean algebra and supplied the independent tree checker. Pinned Mathlib source `v4.37.0-rc1` was inspected for finite-sum, pair-count, and ordered-division APIs. The review corrected explicit classical decidability for arbitrary pinned sets and expanded finite-sum algebra. Possible elaboration issues remain until the requested future build.

A separate bootstrap-question agent independently reviewed `Defs.lean`, `Main.lean`, and the paper. It found no mathematical issue in the finite algebra or default-weight reduction, including the zero-denominator algebra convention and the positive-threshold properness argument. Its correspondence review prompted Theorem 2 to state the exact row-wise Lean identity, with collection of parallel edges presented separately. The continuation adds a second independent review of `Represented.lean`, including exact represented-locus counts, rational gap bounds, integrality, and explicit padding. Pinned APIs for disjoint sums, finite-sum bounds, and division inequalities were inspected. These were source reviews, not compilations or kernel checks.

## Reproduce and perform the deferred checks

```sh
python checks/verify.py
python lean/scripts/check_package.py
python lean/scripts/build_submission.py
```

For the subsequent Lean review, from `lean/`:

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Use `palomar/SpeciesSplit/comparator.json` with the official comparator. It permits only `propext`, `Quot.sound`, and `Classical.choice`. Actual transitive dependencies are unmeasured until the audit executes. Only Challenge contains intentional `sorry` holes; proof files must not import Challenge.
