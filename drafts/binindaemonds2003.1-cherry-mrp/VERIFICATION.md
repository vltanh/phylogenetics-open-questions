# Verification and alignment

Status: **source-reviewed, independently tested, uncompiled Lean draft**.
No kernel-verification claim is made. The broad question is Partial; the
scoped finite results are Claimed.

## Mathematical review

The primary agent derived the results and inspected the pinned Mathlib APIs.
A separate statistical-consistency research agent reviewed the literal
parsimony, binary avoiding-refinement proof, and source-profile bridge.
The parent agent separately reviewed the manuscript, constrained minima,
worked example and matching-call bounds. No mathematical blocker was found.
These are AI-agent source reviews, not human peer review or author endorsement.

The fixed state-zero artificial outgroup is essential to the convention.
Trees are finite laminar cluster families, with the full-set edge representing
the edge to that outgroup. Binary means maximal hierarchy, the standard
cluster characterization of a fully bifurcating rooted tree. The general
graph/hierarchy representation theorem is background, not a new formal target.

Every character is scored by the minimum number of changing edges. One change
produces exactly its descendant cluster; two pendant changes realize any pair.
This derives the matching objective from literal parsimony. Profile aggregation
is proved from the actual nontrivial source columns, and every pair-weight
graph is realized by a profile of one-cherry source trees.

## Exact executable checks

`python checks/verify.py` passed. The independent oracle recursively enumerates
rooted trees and runs an ancestral-state dynamic program with the explicit
zero outgroup. It does not use the matching identity to score trees. A separate
Newick parser evaluates the trees returned by the implementation.

| Taxa | All rooted trees | Binary trees | Weight profiles |
|---:|---:|---:|---:|
| 3 | 4 | 3 | 27 |
| 4 | 26 | 15 | 729 |
| 5 | 236 | 105 | 20 |
| 6 | 2,752 | 945 | 8 |

The report records 43,808 literal pair scores, 784 weighted profiles,
8,319 clade queries, 4,775 exclusion queries, 9,103 delivered-tree checks,
236 direct source-column aggregation checks, and three malformed-input
rejections. Binary and unrestricted optima/strict consensuses were compared
separately for all 784 profiles. Larger profiles use a fixed random seed and
exact rational weights. Finite checks do not prove the general results.

## Paper-to-Lean map

All names below are in `CherryMRP`; independent Palomar copies use the
`CherryMRPChallenge` namespace.

| Manuscript statement | Source declarations |
|---|---|
| Source class and arbitrary-weight realization | `star_matching_source`, `source_clusters_eq_cherries`, `profile_score_bridge`, `profile_weight_nonnegative`, `pair_sources_realize` |
| Lemma 1 and score identity | `pair_character_cost`, `mrp_score_identity` |
| Theorem 2, all optimal trees | `minimum_mrp_score`, `optimizer_characterization` |
| Theorem 3, forcing penalty and possibility | `split_number`, `forced_clade_minimum`, `clade_cost_decomposition`, `clade_possible_iff` |
| Theorem 4, exclusion and strict consensus | `forbidden_pair_minimum`, `strict_consensus_characterization` |
| Lemma 5, binary completion/avoidance | `exists_binary_refinement`, `matching_binary_avoiding` |
| Corollary 6, binary equivalence | `binary_optimal_iff`, `binary_minimum_mrp_score`, `binary_forced_clade_minimum`, `binary_forbidden_pair_minimum`, `binary_clade_possible_iff`, `binary_strict_consensus_characterization` |

The formal statements sometimes include harmless stronger boundary cases,
such as forcing the full set, while the manuscript focuses on proper clades.
Nonnegative weights are explicit where refinement or adding a clade requires
them. No optimization theorem is disguised as an assumption. Algorithmic
running times, the blossom implementation and its extraction are not Lean
claims; they use credited classical matching results.

## Source and package checks

`lean/scripts/sync_targets.py` constructs a Mathlib-only independent Solution
by combining the seven canonical modules. It copies the same definitions and
exact target headers into Challenge, with 23 intentional holes. Its `--check`
mode detects definition, statement and proof drift and lexically rejects
`sorry`, `admit`, custom `axiom`, `sorryAx`, `unsafe` or `native_decide` in the
canonical development and Solution. This is a source check, not elaboration.

`checks/package.py --check` validates the metadata against the included
official v0.4 schema, verifies the pinned project and Mathlib revision,
checks target synchronization, and compares the deterministic ZIP and SHA-256
manifests with the complete current source tree. Python 3.12.14, NetworkX 3.7,
PyYAML 6.0.3 and jsonschema 4.26.0 were used for executable/package validation.

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest resolves Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. No compilation was run. The
prepared axiom-report script, Comparator's permitted standard-axiom policy,
and NanoDa setting are future checks, not observed results. Only a successful
future run can establish elaboration and kernel correctness.

The paper PDF was built from its included LaTeX source and all five pages were
rendered and visually inspected. No environment-specific format or font cache
is included.
