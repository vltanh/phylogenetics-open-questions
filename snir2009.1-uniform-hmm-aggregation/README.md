# Exact state aggregation while NET-HMM transition rates are fitted

**Question:** `snir2009.1`, Snir–Tuller (2009), network estimation.

**Catalogue outcome:** **partial**. The unrestricted network-search problem remains open.

**Formal status:** complete, source-reviewed Lean **drafts**; no compilation, kernel check,
axiom-audit execution, NanoDa, or Comparator run has been performed.

The [paper](docs/paper.pdf) ([TeX](docs/paper.tex)) classifies exactly which state mergers remain
valid throughout transition fitting in three families of switching HMMs. The theorem is uniform
in the number of reticulations and the sequence length.

| Transition family | All parameter-uniform exact partitions | Coarsest partition retaining emissions `E` |
| --- | --- | --- |
| Freely fitted source-specific single-bit rates | Discrete partition or one block | Discrete unless `E` is constant |
| Direction-specific rates for each coordinate, tied across the other coordinates | Coordinate projections | Retain precisely the emission-essential coordinates |
| Symmetric rate for each coordinate, independently variable across coordinates | Cosets of binary linear subspaces | Cosets of the full translation-period subspace of `E` |

The development also proves **exact full-likelihood preservation for every initial distribution
and site-varying transition sequence**. It includes a rooted four-taxon network with two stacked
reticulations whose switching displays form a `2+1+1` partition. Equal displayed trees cannot
be merged in that switching chain: one flip takes the two members of the merged block to
different tree blocks. The proof uses clade sets, so it distinguishes ordinary unordered rooted
trees, not just different child orders in a drawing.

## Relation to the source problem

Snir and Tuller ask for more efficient NET-HMM computations
([journal paper](https://doi.org/10.1142/S021972000900428X);
[preceding conference paper](https://doi.org/10.1007/978-3-540-87361-7_30)). Their source already
uses transitions at Hamming distance at most one. We do not claim the usual sparse
`O(r·2^r)` update as a new result.

The classification concerns a **full switching-cube implementation**. NET-HMM can instead be
defined directly on distinct displayed trees; the obstruction does not invalidate such a
directly specified HMM. The coordinate-tied families are explicit additional assumptions,
not consequences of unrestricted sparse transition fitting. Uniformity means validity for
every independently varied rate vector, not just one fitted transition matrix. For instance,
equal symmetric rates admit Hamming-weight aggregation, which generally fails when one
coordinate rate changes.

General HMM aggregation is established work
([White–Mahony–Brushe, 2000](https://doi.org/10.1109/9.895565)); product/symmetry lumpings also
predate this package ([D'Angeli–Donno, 2013](https://arxiv.org/abs/1304.4180)). The proposed
contribution is the explicit parameter-uniform cube classification and its phylogenetic
application. Historical priority has not been established by an exhaustive literature review.

## Exact definitions and proof boundary

The canonical [definitions](lean/CubeHMM/Defs.lean) contain no solution theorems. All scalar
identities use rational numbers. A finite set of very lazy diagnostic chains, with total event
weight at most `1/4`, separates the event coefficients. This is a **probe domain**, not a global
constraint on general NET-HMM transition matrices. `events_mass_eq` proves sufficiency for
arbitrary rational weights; the program checks actual per-row stochasticity.

An emission signature may contain all site-pattern probabilities, structural identifiers known
to determine them, or just the emissions for the supplied data. The last option certifies that
data's likelihood. It does not certify unseen site patterns or later branch-length/substitution
changes. Those changes require a renewed emission check or a structural certificate valid
throughout the parameter family.

The formal recurrence applies a transition before a site's emission. Set the first transition
weights to zero for the conventional HMM initial-emission convention. It preserves sum-based
likelihoods; a Viterbi maximum-path claim is not included.

The finite stacked-network display is implemented explicitly by pruning unlabelled dead ends
and suppressing unary vertices. The formal `SameTree` relation allows child swaps anywhere;
`sameTree_invariants` proves that leaf sets and clades survive such swaps. A general graph-to-HMM
compiler and phylogenetic pruning likelihoods are outside this package. The Python solver is
separately checked reference code, not extracted or formally refined code.

## Paper-to-Lean map

| Paper | Declarations in `CubeHMM` |
| --- | --- |
| Proposition 2.1: finite diagnostic and stochastic masses | `uniform_iff_events`, `events_mass_eq`, `mass_nonnegative`, `mass_sum_one` |
| Theorem 3.1: complete trichotomy | `symmetric_uniform_iff`, `directed_uniform_iff`, `source_uniform_iff`, `periods_closed` |
| Theorem 4.1: coarsest symmetric quotient | `profile_compatible`, `profile_refines`, `profile_cosets`, `profile_coarsest` |
| Theorem 4.2: coarsest directed quotient | `coordinates_minimal` |
| Theorem 5.1: arbitrary initial law and changing rates | `descend_events`, `backward_lift`, `likelihood_exact` |
| Proposition 6.1: actual displayed-tree obstruction | `stacked_display_table`, `sameTree_invariants`, `stacked_clades_table`, `stacked_clades_not_uniform` |

There are **20 independent Palomar targets**. The extra ordered-display obstruction target is a
supporting computational statement; the paper's non-plane tree claim uses clades.

## Reference implementation

```sh
python3 checks/quotient.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/check_draft.py
```

The example reduces eight switching states to two parity classes, with a nonuniform initial
distribution and changing transition rates. Inputs and outputs use exact rational strings.
`quotient.py` produces a partition, descended event maps, and the exact reduced likelihood.
Its certificate checker returns a conflicting state pair and event if a proposed merger fails.

Maximal symmetric-period search currently uses up to `O(4^r)` signature comparisons. Directed
essential-coordinate detection uses `O(r·2^r)`. Certifying a supplied partition takes
`O((1+|J|)·2^r)`, and reduced likelihood propagation then uses
`O(L·(1+|J|)·|Q|)` rational arithmetic operations. Input validation and quotient construction
have their own preprocessing costs. These are reference-program loop counts, not formal
bit-complexity claims. The implementation
does not remove worst-case exponential dependence on reticulation number.

### Checks performed

- **4,158** partitions exhaustively checked on all cubes through three coordinates.
- **834** binary-emission/family cases checked for coarsest-quotient minimality.
- **105** exact-rational likelihood comparisons with literal transition matrices.
- **9** explicit sums over all hidden paths.
- Four displays derived independently from the eleven-vertex edge list.
- Common-rate Hamming-weight exceptions and source-row rates outside the global probe bound.
- Challenge/Solution header equality, theorem-free definition closure, and a textual
  placeholder/axiom scan.

These checks support the mathematics and source review. They do not establish Lean elaboration
or kernel acceptance. The reproducible output is in [results.json](checks/results.json).

## Palomar package and later kernel verification

Project path: `snir2009.1-uniform-hmm-aggregation/lean`.

The [Challenge](lean/palomar/CubeHMM/Challenge.lean) imports only canonical definitions;
its 20 `sorry` placeholders are intentional. The [Solution](lean/palomar/CubeHMM/Solution.lean)
repeats the statement headers exactly and uses the proof library. The proof library, Solution,
and canonical definitions have no proof placeholders or custom axioms in their source.

[Comparator configuration](lean/palomar/CubeHMM/comparator.json) and
[formalization.yaml v0.4](lean/palomar/CubeHMM/formalization.yaml) are prepared. The latter records
proof-written/compilation-pending status. The intended permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`; no executed dependency audit is claimed.

Lean and dependencies are pinned to the reference layout's `v4.37.0-rc1` toolchain and manifest.
The following commands are provided for **future execution** and were not run for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CubeHMM/comparator.json
```

No external Palomar submission has been made. Source and mathematical review were performed
by collaborating GPT-6 Astra Pro agents; no human proof review is claimed.

## Remaining work

The most useful next step is to characterize phylogenetic networks whose full weighted
emission signatures have nontrivial translation periods, and to certify those periods across
branch-length fitting. Approximate aggregation, general network search, and empirical
performance remain open. The main 2009 optimization question is not marked solved.
