# Research record: farach1995.2

Date: 2026-11-29. Decision: preserve a partial positive result for a precise bounded-rate model, and stop an invalid hardness route. No claim that the original open question is fully settled.

## Original question and direct source status

The catalogue row asks for intermediate evolutionary models between additive and ultrametric trees, with bounded rate variation and tractable tree fitting. It identifies **Farach, Kannan and Warnow, Algorithmica 13 (1995), 155–179, Section 10 (Open Problems), p.178**, DOI [10.1007/BF01188585](https://doi.org/10.1007/BF01188585).

The [Springer landing page](https://link.springer.com/article/10.1007/BF01188585) supplied the journal abstract and metadata. The journal's full text was not available in this session; the Section 10/page178 locator is from `questions.tsv`, not a claim of direct journal-page inspection.

The corresponding question was read directly in the **STOC 1993 extended abstract, Section 7, p.144**, through the [author-uploaded full text](https://www.researchgate.net/publication/225928856_A_Robust_Model_for_Finding_Optimal_Evolutionary_Trees). The upload is attributed to Martin Farach-Colton. Its open-problems discussion requests bounded variations in evolutionary rates and intermediate models for which the fitting problems are tractable. This supports studying actual branch rates under consistent dates; it does not identify our recognition problem with their full noisy fitting task.

Our model has contemporaneous leaves and a single assignment of internal dates, with every positive branch's rate in `[1,R]`. Optimizing `R` is equivalent to minimizing the ratio of largest to smallest branch rates, after a common rescaling of dates. This is stronger than bounding just the longest-to-shortest root-to-tip distance. The latter misses descendant constraints, as the paper's long-stem counterexample shows.

## Selection and novelty check

Before development, the parent checked repository branches and existing PRs and reported that `farach1995.1`, BIONJ `.2/.3`, and several other distance-estimation questions had already been attempted or parked. Those were excluded. This question had no existing completed question directory in the inspected fetched branches. Our branch is isolated from main; no existing result is revised.

Primary-source searches included these query families:

- `"bounded" "rates" "tree fitting" NP-hard`, `"near ultrametric" "NP-hard"`, and `"relaxed" "molecular clock" "NP-hard"`;
- `"phylogenetic" "minimax" "rooting"`, `"rooting" "bounded" "clock" algorithm`, and `phylogenetic rooting "rate ratio" algorithm`;
- `phylogenetic rooting "maximum" "minimum" "rates" bounded`, `"rooting" "rate variation" "minimax"`, and `"phylogenetic" "bounded rates" dates algorithm`.

The closest sources inspected were:

| Source | What it establishes / distinction |
|---|---|
| [Dechter, Meiri and Pearl (1991), Temporal constraint networks](https://doi.org/10.1016/0004-3702(91)90006-6); [paper PDF](https://cse.unl.edu/~choueiry/Documents/DechterMeiri-AIJ.pdf) | Temporal difference constraints and interval propagation are classical. We do not claim those generic techniques as new. Publisher-indexed abstract and bibliographic record checked; the tree-specific theorem is proved independently. |
| [Mai, Sayyari and Mirarab (2017), minimum variance rooting](https://pmc.ncbi.nlm.nih.gov/articles/PMC5553649/) | Optimizes root-to-tip variance. The open full text was inspected; its objective is different from a global range of actual branch rates under simultaneous dates. |
| [Tria, Landan and Dagan (2017), minimal ancestor deviation](https://www.nature.com/articles/s41559-017-0193) | Uses pairwise ancestral-deviation information. Publisher-indexed abstract and metadata checked; the direct publisher fetch encountered its access redirect. No full-text comparison is claimed. |
| [Tamura, Tao and Kumar (2018), RelTime theory](https://pmc.ncbi.nlm.nih.gov/articles/PMC5995221/) | Relative-rate framework based on sister-lineage comparisons and minimum rate change. Open full text inspected. This differs from the global min/max edge-rate objective here. |

No exact match for the all-node criterion together with nearest-leaf root balancing and the full free-root algorithm was found. This is a **provisional novelty assessment**, not an exhaustive priority search. A specialist could identify an earlier equivalent result. The fixed-root interval argument is elementary; the useful proposed contribution is the combined explicit characterization, optimal rooting, all-root intervals and practical rational algorithm.

## Rejected route: pendant padding and hardness

We initially considered transferring additive-tree fitting hardness by adding a large common amount to every pendant edge, making root-to-tip distances nearly equal. Forward padding is easy. The reverse implication fails without proof: an arbitrary fitted tree can have short pendant edges, so subtracting the padding can create negative lengths. Neither rate control nor approximate root-to-tip balance automatically prevents this.

A proposed same-topology repair is specifically false, even for a strict metric. The following rational primal/dual certificate is implemented and checked in `checks/verify.py`.

Use taxa `0,…,5`, internal vertices `6,…,9`, and edge order

```text
(0,6), (1,6), (6,7), (2,7), (7,8), (3,8), (8,9), (4,9), (5,9).
```

In lexicographic pair order `(0,1),(0,2),…,(4,5)`, take off-diagonal dissimilarities

```text
[3,2,8,7,8,1,10,10,10,10,9,10,1,0,1] + 1/10.
```

All distances are positive and every triangle is strict. Signed edge lengths

```text
[11/20,31/20,0,11/20,8,11/20,0,-9/20,11/20]
```

achieve maximum error `1`. Requiring nonnegative edge lengths on the same topology has optimum `11/10`, with a primal optimum

```text
[2/5,8/5,0,3/5,39/5,3/5,0,0,3/5], error=11/10.
```

For reproducibility, let `P` be the 15-by-9 path incidence matrix. The first 15 inequalities are `[P,-1] z ≤ d`; the next 15 are `[-P,-1] z ≤ -d`, with `z≥0` and error coordinate cost1. A dual vector, indexed from0, has nonzero entries

```text
3:−2/9, 5:−2/9, 13:−1/9, 15:−2/9, 24:−1/9, 26:−1/9.
```

The checker verifies its sign, `Uᵀy≤c`, primal feasibility, and equality of primal/dual objectives at `11/10`, all with exact fractions. This refutes the same-topology positivity repair only. It does not show that another topology could not repair a signed fit, and yields **no hardness theorem**.

The parent obtained Agarwala et al.'s additive-fitting hardness paper, but its geometric construction does not by itself repair the missing reverse implication. The hardness route was stopped after this issue was isolated.

## What is established

For a nontrivial supplied positive weighted tree, the draft gives a necessary and sufficient every-node criterion for actual bounded rates, all feasible root ages, constructive dates, a three-number component summary, exact minimum rate range on each root edge, the global optimum, all feasible roots at a requested bound, and a two-pass algorithm. Arbitrary multifurcations and degree-two vertices are covered. Rooting at a sampled leaf is automatically infeasible; zero-length pieces at an internal endpoint collapse consistently. Positive rational inputs yield explicit rational output by the displayed arithmetic.

The source-reviewed Lean draft represents actual dates and stems, proves the cached traversal equal to mathematical edge enumeration, and proves the global optimum and its attainment. No compilation was performed. Independent rational tests passed on the cases recorded in `checks/verification.json`; the source synchronization check passed for 16 Palomar targets.

## What remains open / next decision

The intended broader problem is fitting this bounded-rate family to noisy pairwise data while choosing topology and lengths. Fixed-topology fitting can be formulated with linear constraints for a fixed rate bound and rooting, but searching topologies or obtaining a useful exact/approximation guarantee is not settled here. No complexity dichotomy, hardness result, statistical consistency guarantee or biological performance claim follows from our recognition theorem.

Before any publication claim, independently compile and audit Lean, run Comparator/NanoDa, review the graph/expression correspondence and formalization limits in `COVERAGE.md`, and obtain a specialist novelty assessment. The current package preserves a concrete partial result and the failed route rather than continuing indefinitely on the invalid reduction.
