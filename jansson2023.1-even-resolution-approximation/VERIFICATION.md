# Mathematical correspondence and verification

## Outcome and status

The claimed advance is an **absolute approximation guarantee** for every even `q ≥ 4`, for every feasible `n ≥ q+1`. It improves the published unweighted guarantee and applies to nonnegative rational weights. The paper does not claim a sharp universal bound, an optimal relative approximation, a first weighted algorithm, a biological benchmark, or a completed Lean build.

The proof was reviewed mathematically and against the Lean source. A separate research agent independently reviewed the paper, solver, concrete definitions, moment proof, derandomization and hierarchy semantics, and found no mathematical blocker. Its review specifically checked the empty-group, normalized-star and zero-weight cases, exact-q refinement, strict improvement and operation bound. This is **source review of an uncompiled draft**, not kernel verification. No Lean, Lake build, axiom-printer execution, Comparator, or NanoDa was run. Draft tactic elaboration may still require correction.

## Paper-to-Lean correspondence

All names below are in `WeightedSmall` in the library and `WeightedSmallChallenge` in the independent Solution.

| Paper claim | Formal declaration | Quantifiers and boundary |
| --- | --- | --- |
| Cyclic orientation identity | `base_cyclic` | All natural-number group indices, including equal indices |
| General star-group moment | `base_moment` | Any finite number of groups and arbitrary real masses; no normalization assumption |
| Odd-resolution moment | `odd_moment` | Every positive group count |
| Special-group moment | `even_moment` | Every `h ≥ 0` and real `c,a,b` with `h*c+a+b=1` |
| Chosen masses are stochastic | `optimal_even_stochastic` | Includes the two-node case `h=0` |
| Improved even moment | `optimal_even_moment` | Exact real square root and formula |
| Strict comparison | `even_strict_improvement` | Every `h ≥ 0`; published even baseline is relevant for `h ≥ 1` |
| Two-node boundary | `two_node_ratio` | Exactly `4/27` |
| One-coordinate averaging | `potential_update_average` | Actual triples have three distinct labels; finite weighted sums |
| A nondecreasing greedy choice exists | `coordinate_step` | Any stochastic rows and any real input weights |
| A complete assignment attains the mean | `weighted_completion` | All finite taxon and row types, signed weights allowed before refinement |
| Concrete cluster budget | `base_budget`, `even_budget` | Images of actual fibers and suffixes; repeated or empty sets cause no increase |
| Concrete laminarity | `base_laminar`, `even_laminar` | Inclusion/disjointness of finite subsets, not an assumed tree certificate |
| Literal cluster display semantics | `base_display_iff`, `even_display_iff` | Both directions; distinct taxon labels |
| Full taxon set included | `base_full` | Positive number of groups; inherited by the even hierarchy |
| Main finite-hierarchy guarantees | `odd_hierarchy_guarantee`, `even_hierarchy_guarantee` | Actual `Finset (Finset α)` with full set, laminarity, cluster budget and score bound |

The main Lean theorem is not a tautological theorem about an abstract supplied certificate. It constructs a finite group assignment by conditional expectations, constructs its explicit cluster family, and proves its structural and displayed-triplet properties. It does not assume the new approximation bound.

## Identified external background

The paper's literal rooted-tree conclusion uses two standard results outside the formalized core:

1. **Hierarchy representation:** finite laminar families, after adjoining singleton taxa and deleting empty/duplicate entries, represent rooted phylogenetic trees. The nontrivial clusters correspond to internal vertices. Source: Semple and Steel, *Phylogenetics* (2003), rooted trees and hierarchies. The source formalization proves the hypotheses, including laminarity and the concrete cluster count; it does not add this graph equivalence as a Lean axiom.
2. **Refinement to exact resolution:** grouping two children at a multifurcation adds one internal vertex and preserves displayed rooted triplets. Repetition reaches any count up to `n−1`. Source: Jansson, Mampentzidis and Sandhya (2023), Lemma 3.1. The paper directly proves that the same operation covers a one-internal-vertex star, below that lemma's stated starting range. Nonnegative input weights make the objective nondecreasing under this operation. The graph operation is implemented and independently checked in Python.

Runtime, bit complexity and the exact arithmetic implementation are proved/explained in the paper. The Python program is not extracted from Lean, and those operational claims are not declared kernel checked. This is the same formal boundary in the paper, README and metadata.

## Executed checks

`python checks/verify.py` uses an independent ordinary-tree cluster routine. The recorded successful run is in `checks/report.json`.

| Check | Cases | What it checks |
| --- | ---: | --- |
| Exact template moments | 39 | All `2 ≤ q ≤ 40`; mass sum, positivity, exact moment and strict even comparison |
| Exhaustive assignments | 1,012 | Five small `(n,q)` pairs; empty groups, unary suppression, exact leaf set, exactly `q` internal vertices, preservation of every template-displayed triplet |
| Weighted solver inputs | 440 | Rational weights, all feasible `q` for `3 ≤ n ≤ 12`, monotone potential, threshold and actual-tree score |
| Quadratic-field arithmetic | 1,000 | Exact inversion and nonnegative squares; no floating-point branch decisions |

`python lean/scripts/sync_targets.py --check` checks all 20 Challenge signatures, all definitions and the complete Solution proof text against the canonical sources. It rejects `sorry`, `admit` or `axiom` in the library/Solution; only the Challenge has 20 deliberate placeholders. This is textual checking, not Lean elaboration.

The Mathlib APIs used by the draft were checked against source for the pinned toolchain, including function updates, finite maxima, finite-sum reindexing and insertion bounds. During review, `macro` was renamed to `macroIndex`, stale function-update names were replaced, finite-sum orientation was corrected and denominator algebra was rewritten into explicit identities.

The v0.4 metadata was checked against the official JSON schema. The PDF was rebuilt from its final TeX source and all pages visually inspected. Archive manifests are produced by `checks/package.py` and verified against the archive contents. These checks do not establish publication priority or replace independent proof review.

## Remaining proof work

The stronger all-topology extremal argument is parked in `RESEARCH.md`, explicitly outside the paper and Challenge. It needs a complete structural proof for zero masses and boundary cases, finite-size asymptotics, and independent review. The original approximation-ratio question remains partially open.
