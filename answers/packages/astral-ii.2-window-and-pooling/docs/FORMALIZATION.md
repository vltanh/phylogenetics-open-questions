# What the proofs establish

[Manuscript](paper.pdf) · [Statements](../lean/WindowPooling/Main.lean) · [Definitions](../lean/WindowPooling/Defs.lean) · [Integer evaluation](../lean/WindowPooling/PackDefs.lean) · [Copy model](../lean/WindowPooling/CopyDefs.lean)

In `WindowPooling`, the three split labels are indexed from zero, so the correct label is 0. Site category 0 is uninformative and category $i+1$ favors split $i$. The hard call assigns equal mass to all labels of maximum count, including when every count vanishes. The reference law uses weights 93 for the uninformative category, 17 for the displayed split and 9 for each rival, normalized by 128. The [checks](../checks/verify.py) derive these weights by summing sign-pattern probabilities.

## Theorem 1 and the full-tree extension

| Lean results | Role |
|---|---|
| `mismatch_lower`, `four_point_anchor_margin` | The Jukes–Cantor transform retains a gap on a bounded distance interval. Four-point is stable under bounded perturbations of its summands. |
| `mismatch_noise`, `anchor_error_budget`, `shrinking_window_budget` | For a fixed genealogy, the independent bounded observations for each pair give the exponential term of (1). The error budget combines it with given breakpoint and metric terms and tends to the metric term. |
| `stable_quartet_margin`, `plurality_failure`, `quartet_plurality_bound` | Control the change in the quartet margin, then bound the probability that a rival matches or beats the truth under independent bounded vote differences. |
| `species_candidate_positive`, `astral_unique_score` | A lower bound on topology probability remains positive. An eligible tree uniquely maximizes the score given strict quartet modes and injective quartet views. |

[Concentration](../lean/WindowPooling/Concentration.lean) uses Hoeffding bounds for independent random variables on a probability space. Independence is required across sites for a fixed taxon pair, or across loci for a fixed rival. Dependence between taxon pairs and between rivals is allowed. The paper supplies the graph intensity estimate, the marginal MSC law and metric tails, the conditioning argument and the ultrametric interpretation. The neighbor-joining radius, quartet identification and eligibility argument for the actual search space are manuscript steps.

## Theorem 2 and the tie rules

| Lean results | Role |
|---|---|
| `reference_emission` | [Pattern probabilities](../lean/WindowPooling/ReferenceDefs.lean) sum over both internal states for each split. Category zero has topology-independent pattern probabilities. Each informative pattern has half its category probability. |
| `exact_digit`, `vote_channels` | Evaluate the sum over all sequences using a digit of an integer for arbitrary segment lengths and distinct target and rival labels. Identify the conditional laws of clean and equal-length pooled calls. |
| `pool_derivative`, `cone_increasing`, `local_pooling_comparison` | Differentiate (3) at the star. The plurality cone has strictly increasing probability under a shift for any fully supported probability law. Compare the proposed Gaussian limits. |
| `reference_crossover`, `reference_positive` | Check the exact squared-coefficient signs and positivity at each reference length from 1 through 15. |
| `one_site_pool`, `one_site_abstention` | The pooling multiplier for the reference law and the square-root inequality for any informative probability in $(0,1]$. |
| `long_segment_splitting`, `reference_tails`, `reference_eventual` | A general limit implication, the explicit finite bounds (5), and the eventual comparison for the reference sequences themselves. |

[Integer evaluation](../lean/WindowPooling/Packing.lean) proves that coefficient extraction gives the exhaustive sequence sum with ties measured in sixths. [Finite comparisons](../lean/WindowPooling/Exact.lean) reduce the rational inequalities in the kernel. [Tilting](../lean/WindowPooling/Tilt.lean) bounds errors directly from the sequence weights. The paper derives the same emission weights by sign moments, interprets the maximizing counts, gives the central limit argument and treats general symmetric emissions and abstention.

## Theorem 3

| Lean results | Role |
|---|---|
| `dependent_votes`, `dependent_variance`, `dependent_response` | The marginal and null joint laws, contrast second moment, exact pooled gap (7) and scaled gap limit. |
| `dependent_comparison`, `copy_half`, `copy_short`, `copy_threshold` | The sign test for (6), monotonicity, positivity at one half, the short-segment signs and the unique crossing in $(0,1/2)$ for each length from 7 through 15. |
| `copy_bracket` | The signs at the tabulated rational endpoints place the unique root strictly between them. |
| `one_region_advantage`, `copy_eventual` | The exact comparison of single-region success probabilities at the reference lengths and the limiting advantage $\rho-1$ as length grows. |

[CopyLaw](../lean/WindowPooling/CopyLaw.lean) sums over pairs of labels. The second is either copied or sampled independently. The manuscript connects the moments to a central limit theorem for independent regions. The reference comparisons use the [crossover](../lean/WindowPooling/Crossover.lean) and [limit](../lean/WindowPooling/Limits.lean) proofs. The [table in Lean](../lean/WindowPooling/ReferenceDefs.lean) gives lower endpoints in thousandths. The independent Python count convolution checks the displayed table against exact arithmetic.

## Reproduction

From the package directory run `python3 checks/verify.py`. The program compares integer count convolution with coefficient extraction, enumerates probability laws for representative parameter values, and verifies the bracket table in the TeX file. In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [audit](../lean/scripts/Audit.lean) traverses the library and [Solution](../lean/palomar/WindowPooling/Solution.lean), including private declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [Challenge](../lean/palomar/WindowPooling/Challenge.lean) contains statement placeholders and is excluded from that traversal.

The [Comparator specification](../lean/palomar/WindowPooling/comparator.json) pairs the statement and proof modules. The verified con-ron kernel, NanoDa and the Lean default kernel accept the local Solution export.

Each target in `WindowPoolingProof` cites its TeX label. The audit writes the proof dependencies to `.lake/route_deps.tsv` for comparison with the [manuscript routes](paper_routes.tsv). In `lean/`, `python3 scripts/sync_targets.py` regenerates both wrappers, the Comparator target names and the audit lists from `WindowPooling/Main.lean`. The [alignment](../lean/palomar/WindowPooling/formalization.yaml) lists the corresponding numbered results.
