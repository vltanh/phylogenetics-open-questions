# Recovering multistate compatible characters by state-pair counts

**Result: Partial.** The compatibility recovery theorem is proved under explicit balance conditions; the general multistate parsimony comparison remains open.

This directory addresses the **compatibility side of `scotland2015.1`**, the 2015
request to extend Scotland and Steel's binary signal/noise analysis to unordered
multistate characters. It proves a uniform recovery theorem for every alphabet
size `r ≥ 2`, supplies an observed-data algorithm, and packages 16 matching Lean
draft targets for Palomar.

**Status:** mathematical and source review with exact computational checks. Lean
is **uncompiled**. No kernel, Comparator, NanoDa, human peer review or external
acceptance is claimed. The broader multistate parsimony comparison remains open.

A [parked noise-comparison calculation](docs/NOISE_COMPARISON_CHECKPOINT.md)
records the exact six-taxon multistate bias and explains why it does not yet
extend the simultaneous compatibility/parsimony comparison.

## Result

Suppose an alignment contains an unknown indexed family of `K` jointly compatible
signal columns and `M` uniform random `r`-state columns on `n` taxa. Two distinct
signal column indices must have **every state class of size at least `m`**.
The noise columns need only be pairwise independent; repetitions of signal
patterns are allowed.

Construct a graph on the observed columns. Join two different columns when they
realize at most `2r − 1` distinct pairs of states. Define

```text
h = largest k such that at least k vertices have degree at least k − 1
recovered family = all vertices of degree at least h − 1.
```

The procedure recovers exactly the signal columns and their unknown count with
failure probability at most

\[
2M B_r a_r^m+\binom M2 B_r b_r^n,
\qquad
B_r=\binom{r^2}{2r-1},\quad
a_r=\frac{2^{r-1}}{r^r},\quad
b_r=\frac{2r-1}{r^2}.
\]

On the same success event the signal is the **unique maximum clique** of this observed
graph and the **unique largest jointly compatible family**. The algorithm needs
only the alignment and alphabet size. It is not given the signal size, noise
count, anchor identities, class-size bound, or a tree. The direct degree rule
takes `O(L²(n+1)+r²)` deterministic operations with a state-pair array for
`L = K+M` columns. The supplied hash-set implementation takes expected
`O(L²(n+1))` time; sorting reduces its final degree step to `O(L log L)`.

For example, with four states, 60 taxa, two anchors with every class of size at
least 10, and 1,000 noise columns, the bound is below **2.033 × 10⁻⁸**. With fixed
alphabet size and anchor classes proportional to `n`, the theorem permits
exponentially many noise columns. These are sufficient conditions, not a claimed
exact recovery threshold.

## Why this handles the multistate obstacle

Two compatible characters have an acyclic bipartite state-intersection graph,
so they realize at most `2r−1` state pairs. The test is a necessary condition;
passing it does not certify pairwise or joint compatibility.

With high probability, noise vertices have no edges among themselves and each
misses both anchors. Every signal vertex then has degree at least `K−1`, while
every noise vertex has degree at most `K−2`. This strict degree gap identifies
the signal without knowing `K`. Any clique containing a noise vertex has fewer
than `K` vertices. Because the recovered family is exactly the planted,
jointly compatible signal, the proof never infers joint compatibility merely
from pairwise tests.

The pair bound comes from finite occupancy: a word using at most `k` letters of a
`q`-letter alphabet is contained in one of `C(q,k)` allowed `k`-sets. Its count is
between `kⁿ` and `C(q,k)kⁿ`, so the pair test's exponential base is sharp. The
anchor bound uses the integer inequality

```text
d₁ + ... + dᵣ ≤ 2r−1  ⇒  d₁ ... dᵣ ≤ 2^(r−1)
```

for nonnegative row degrees. All counts and probabilities are finite and literal
in the proof source.

## Run the algorithm

Input JSON uses one list per character column:

```json
{"states": 3, "columns": [[0,0,1,1,2,2], [0,0,1,1,2,2]]}
```

```sh
python3 src/recover.py input.json --output result.json
```

The output includes the selected column indices, inferred signal count, degrees,
and a deterministic certificate for uniqueness of the maximum sparse-pair
clique. It explicitly reports that joint compatibility has not been checked by
the executable. Under the theorem's model and good event, exact recovery
supplies that conclusion.

## Scope and prior work

The original problem is [Scotland and Steel (2015)](https://doi.org/10.1093/sysbio/syv008).
Their binary signal/noise model, compatibility-graph approach and observation
that pairwise independence suffices are credited. The standard two-character
forest characterization is [Shutters, Vakati and Fernández-Baca (2013),
Corollary 1](https://doi.org/10.1186/1748-7188-8-11).

[Meacham (1981)](https://doi.org/10.1016/0025-5564(81)90002-X)
studies an ordered state-tree/fixed-frequency model.
[Hoyal Cuthill (2015)](https://doi.org/10.1016/j.jtbi.2014.10.033) studies unordered
multistate occupancy relative to a specified two-taxon grouping. Those probability
ideas are not claimed as new. The contribution is the all-`r` recovery theorem
for the stated planted family class, the state-pair-count algorithm, its unknown
size guarantee, and the explicit finite probability bounds.

The result does **not** settle the entire catalogue question. Remaining issues
include the general multistate maximum-parsimony comparison, recovery without
balanced anchors, and sharp global recovery thresholds. Character recovery also
does not identify a unique tree when the signal leaves tree structure unresolved.
The earlier `scotland2015.2` binary parsimony obstruction is excluded from this
contribution. [docs/RESEARCH_LOG.md](docs/RESEARCH_LOG.md) records the exclusion and
literature checks.

## Paper and proof alignment

[docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex) contain the
complete argument. The Lean representation uses finite words, literal support
sets, finite graph degrees, and real-weighted finite probability laws. The main
theorem requires only pairwise sparse signal columns, a broader condition than
joint compatibility. A separate general feasible-family theorem transfers the
unique-clique conclusion to joint compatibility using its known necessary pair
condition and feasibility of the signal. No recovery or optimality conclusion is
supplied as a structure field.

| Paper | Palomar target suffix |
| --- | --- |
| Necessary pair test | `paper_compatibility_filter` |
| Exact finite occupancy law | `paper_occupancy_exact` |
| Sharp finite occupancy sandwich | `paper_occupancy_upper`, `paper_occupancy_lower` |
| Row-degree product budget | `paper_degree_product` |
| Fixed anchor count and bound | `paper_anchor_exact`, `paper_anchor_count` |
| Two-anchor degree separation | `paper_anchor_separation` |
| Unknown signal size and actual recovery rule | `paper_signal_size`, `paper_recovery` |
| Unique maximum clique / feasible family | `paper_unique_clique`, `paper_unique_feasible` |
| Pair and anchor probability bounds | `paper_pair_probability`, `paper_anchor_probability` |
| Bad-event bound and actual classifier guarantee | `paper_bad_probability`, `paper_recovery_probability` |

All targets are in `MultistateRecoveryChallenge`. The standard equivalence between
tree convexity and an acyclic two-character intersection graph is credited prior
mathematics, not re-formalized. The support-partition formula is formalized; its
Stirling notation and the elementary interpretation of exponential rates are
explanatory consequences. Python interpreter semantics, sorting internals and
operation-cost models are not Lean claims.

## Verification and Palomar

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
```

Independent exact checks passed for **26,219 words**, **66,064 state-pair boards**,
**31 anchor-class-size vectors**, and **34,730 separated graphs**. The smaller
graphs also undergo independent enumeration of all cliques. Results are in
[checks/results.json](checks/results.json). The synchronizer verifies exact
target and definition copies, and scans definitions and Solution for prohibited
proof placeholders. Those checks are not Lean elaboration.

The project path for Palomar is
`scotland2015.1-multistate-compatibility-recovery/lean`. The submission contains
independent Challenge and Solution sources, Comparator configuration, schema
v0.4 metadata, an axiom-audit script, and pinned dependencies. The Challenge's
16 intentional holes are the only proof placeholders. Compilation was not
requested and has not been run. For a later build:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MultistateRecovery/comparator.json
```

`docs/SOURCE_REVIEW.md` records the source audit and its limits. Rebuild the paper
with `latexmk -pdf paper.tex` in `docs/`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT (GPT-6 Astra Pro), using parallel
research agents, developed the mathematics, manuscript, code and draft proof.
No independent human review or endorsement by the original authors is claimed.
Apache-2.0, following the repository license.
