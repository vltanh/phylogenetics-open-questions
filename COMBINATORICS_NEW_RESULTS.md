# Combinatorics research: new questions, 29 November 2026

## Selection

Starting revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The repository now stores `questions.tsv` and the reference directory
`fischer2025-perfect.3-fixing-taxon-extremum` at its root; the older
`random-notes/` prefix is not present in this checkout.

At that revision, the combinatorics hub contains 626 theoretical questions:
430 open, 96 partial, 67 solved, and 33 claimed. Selection also checked the
open PRs: an entry that still says open on `main` can already have a research
package on another branch. In particular, this work does not repeat PR #12's
network-counting/haplotyping results, PR #23's distinct-row matrix lower bound,
or PR #22's expected-subtree and sparse-quartet work.

Three agents pursued different question families in parallel. The 2010
enumeration question was selected for its age and a concrete algorithmic
obstruction, the 2018 balance-index conjecture for a possible unrestricted
answer, and the LCA question for a broader structural bound with an exact
algorithm. Each primary question has one directory.

| Priority | Question | Result developed | Scope |
| --- | --- | --- | --- |
| 1 | `gusfield2010.2` | A compatible partial binary matrix whose legal minimal separators have an exact exponential classification, even with arbitrarily small fixed missing fractions in every row and column. | An output-size obstruction to explicitly listing all legal separators; no hardness claim for deciding compatibility or for an implicit representation. |
| 2 | `mir2018.2` (also `fischer2023-balance.31`) | No nonnegative rational-valued internal weight function gives a sound Colless-like index. Witnesses use outdegrees at most four, with two nonisomorphic fully symmetric subtrees having equal leaf counts. An affine commensurability extension allows additional real-valued weights. | A claimed resolution of the natural-valued conjecture, with stronger weight and degree restrictions. |
| 3 | `lindeberg2025.4` (advancing `.3` and `.5`) | Minimal LCA and unique-LCA witnesses have size at most `max(2, omega)`, where `omega` is the overlap-clique number. The bound is sharp; obstruction sets give exact minimum-witness computations and common-size criteria. | Broad structural and algorithmic progress. General efficient optimization and the full classification requested by the authors remain open. |

## Packages

- [Missing-data separators](gusfield2010.2-missing-data-separators/README.md)
- [Colless-like balance obstruction](mir2018.2-rational-colless-obstruction/README.md)
- [Overlap and LCA witnesses](lindeberg2025.4-overlap-lca-witnesses/README.md)

Each package follows the reference layout: a manuscript in `docs/`, a pinned
Lean project in `lean/`, a paper-to-declaration map, independent Challenge
statements and a matching Solution, a Comparator configuration, v0.4 registry
metadata, and executable mathematical checks. The reference's successful
compilation claims are not inherited by these new packages.

## Attribution and boundaries

The graph with exponentially many separators is classical. The separator
package credits that construction and the literature on missing-data
phylogeny; its refinement is the concrete compatible binary character matrix,
exact separator classification, and padding that bounds missingness in every
row and column. The original enumeration question is about explicitly
finding all legal minimal separators, not merely finding a perfect phylogeny.

The balance-index package uses the original definition: a subtree's size is
the sum of the weights of all vertex outdegrees, and the index sums the
dissimilarities of child-subtree sizes. It defines actual finite rooted trees,
isomorphism, symmetry, and the index. The counting argument produces two
distinct symmetric shapes with the same number of leaves and the same
weighted size. Joining them gives a nonsymmetric tree on which every local
dissimilarity is zero. Known real-valued sound choices are not contradicted:
the obstruction is restricted to the stated commensurability condition.

The LCA package models the finite reachability partial order of an arbitrary
DAG and defines leaves as its minimal vertices. It distinguishes a minimal
common ancestor from a unique one, proving the finite-order bridge used in
the latter case. The upward closure of feasible witness sizes and the general
hardness results are credited to prior work. The 2026 papers on regularization
and the I-lca framework were checked when assessing the new overlap bound.
The cached implementation's cost is distinguished from the direct Lean
recurrence and from preprocessing/bit-operation costs.

## Screened or parked directions

| Direction | Finding | Decision |
| --- | --- | --- |
| `gusfield1991.1` | A dedicated draft already exists in open PR #23. | Avoid duplicate work. |
| `bandelt1992.1` | The existing combinatorics PR records the published Berry-Bryant answer. | Do not claim a new solution. |
| `ng2000.2`, `ng2000.3` | Covered by the open hardness PR #22. | Avoid duplicate work. |
| Old galled-network consistency and level-1 cluster counting | Source/literature screening found existing algorithmic/counting results. | Pivot to the LCA witness question. |
| `bryant2001.1` | The source's degree-three/four algorithm is verified as the stated target; no proof extending its decomposition bound to all fixed degrees was obtained. | Park the extension without a claim. |
| `lafond2019.1` | The source's five-taxon example was checked. A larger-taxon route would need a proved tree-profile padding construction and careful treatment of ties in quartet frequencies. | Park; no arbitrary-taxon resolution is claimed here. |

## Verification status

The user requested verified **draft** Lean proofs and explicitly said that
compilation is not needed. Accordingly, these are manually audited proof
drafts, accompanied by independent mathematical computations and static
packaging checks. **Lean compilation, kernel axiom audits, and Comparator/
NanoDa execution were not run.** The code and metadata disclose this status;
no catalogue row is promoted to published/solved or kernel-verified on the
basis of this work.

The Challenge's proof holes are deliberate submission targets. The proved
library and Solution sources contain no intended proof holes or new axioms.
Static checks of source text and equality of statements do not establish
elaboration or kernel acceptance. Each README gives the commands for that
next verification step. Palomar packages are prepared; no external submission
or acceptance is claimed.

| Package | Executed independent checks | Palomar targets |
| --- | --- | --- |
| Separators | Full vertex-subset enumeration on 9 small cases; 24 dense matrix and parent-tree cases; 504 separator witnesses. | 10 |
| Colless obstruction | All 225 arithmetic-certificate cells checked by a separate multinomial formula; 28 small word families; 4 explicit equal-leaf, zero-index witnesses using exact arithmetic. | 7 |
| LCA witnesses | 1,109 topologically ordered DAGs; 11,130 vertex/mode decisions against direct ancestor enumeration; 689 mask instances; sharp examples of sizes 3 through 12. | 15 |

All three v0.4 metadata files validated against the published schema. Canonical
definitions and independent Challenge copies agree; all 32 Challenge/Solution
target signatures match. Static source scans found no proof holes, added
axioms, `native_decide`, or `unsafe` declarations in the proof libraries or
Solutions. Each package received a second research agent's mathematical
cross-review. All 16 manuscript PDF pages were rendered and visually inspected.

Catalogue updates retain the distinction between claimed resolutions and
partial progress: `gusfield2010.2`, `mir2018.2`, and its survey repetition
`fischer2023-balance.31` are claimed; the broader weight classification and
the three LCA questions remain partial. No published-work attribution or
original question wording was changed.
