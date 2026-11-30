# Degree-five quartet optimization from weak hierarchies

**Question:** `bryant2001.1` — Bryant and Steel (2001), extension of their
`O(n^(d+2))` split-constrained quartet optimization bound beyond degree four.

**Draft result:** degree **five** has an exact `O(n^7)` algorithm, including
signed rational quartet weights and infeasible inputs. The input assumption
can be weakened to a rooted weak hierarchy. For every fixed `d >= 5`, the
new bound is

`O_d(n^7 sum_{j=0}^{d-5} binom(k,j)) <= O_d(n^(2d-3))`,

where `k` is the allowed split count. The original `O(n^(d+2))` conjecture
for every fixed `d >= 6` remains open here. Catalogue status should therefore
remain **partial**, with degree five identified as the answered case.

## What changes

The quartet dynamic program is Bryant–Steel's published algorithm. The new
work makes its decomposition table smaller. After a four-taxon signature
fixes a parent and two child clusters, the final two children belong to a
residual list of size at most twice the number of residual taxa. For `r >= 4`
children this gives at most `2(n-1)^5 binom(k,r-4)` candidates.

The linear residual bound works even when the residual set is not an input
cluster. Its proof uses a finite Boolean-cube classification followed by a
laminar-family argument. The explicit input class is broader than weakly
compatible split systems; the paper gives a five-taxon witness.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: six-page draft, with complete mathematics,
  original-source credit, and the formalization boundary.
- `checks/solver.py`: exact rational optimizer returning an attaining tree.
- `checks/verify.py`, `checks/verification.json`: independently enumerated finite
  checks and their recorded output.
- `lean/DegreeFive/`: complete, source-reviewed **uncompiled** proof drafts.
- `lean/palomar/DegreeFive/`: 13 independent Challenge/Solution targets,
  Comparator configuration and v0.4 metadata.
- `RESEARCH.md`: source and novelty audit, attempted routes and remaining work.
- `SUBMISSION.md`: pinned project, verification commands and submission handoff.
- `palomar-submission.zip`, `PAYLOAD.sha256`: deterministic deliverable package.

## Verification status

Passed 302 weak-hierarchy family checks, 4,997 exact decomposition comparisons,
2,823 pair-generation checks and 4,555 residual-list checks. The finite residual
audit checks all 32,906 candidate families through five taxa and all 256 cube
masks. The optimizer matches direct tree scores across 48 signed-rational
profiles, considering 27,188 literal trees and scoring 1,122 feasible trees.

The source interfaces are synchronized, the metadata is checked against the
official v0.4 schema, and the PDF is rendered for visual inspection. These
checks do not establish Lean elaboration. No Lean compilation, kernel check,
executed axiom audit, Comparator/NanoDa run, or external Palomar submission
has occurred. Proof holes occur only in the intentionally incomplete Challenge.

The new finite-set theorems follow the paper's proofs. The algorithmic corollary
uses the cited published tree/decomposition-table correspondence and quartet
DP. Those pre-existing results, RAM cost interpretation and Python-to-Lean
program extraction are outside this formal layer. They are not hidden hypotheses
of the new residual or enumeration theorems.

## Run the exact prototype

```sh
python checks/solver.py checks/example.json
python checks/verify.py
python lean/scripts/check_interfaces.py
python checks/package_submission.py
```

Input taxa are integers `0,...,n-1`, with outgroup `0`. Every cluster excludes
`0`; all non-root singleton clusters and the full non-root set are required.
The `degree` is the maximum **unrooted vertex degree**, so each child partition
has at most `degree-1` parts. Omitted quartet weights are zero. Integers and
fraction strings such as `"7/2"` are accepted; negative weights are supported.

The example uses a rooted weak hierarchy that is not a weakly compatible split
system. The implementation uses Python integers and dictionaries; the paper's
deterministic time analysis can use an explicit bitset trie. No performance
claim for large biological datasets is made.

## Main Lean map

| Paper content | Source theorem |
| --- | --- |
| Pair closure generators and `k <= |U|^2` | `pair_generated`, `cluster_count` |
| Crossing residual rigidity | `cube_classification`, `crossing_residual_classification` |
| Linear residual lists | `residual_entries_count` |
| Four-taxon signatures | `two_child_signature` |
| Complete candidate enumeration | `decomposition_signature`, `enumeration_exact` |
| Explicit table counts | `decomposition_count`, `degree_five_decompositions` |
| Scalar runtime envelopes | `degree_five_budget`, `degree_exponent` |
| Strictly broader input family | `strict_scope_example` |

The code uses an explicit finite ambient set and concrete cluster partitions,
not an abstract assumed optimization oracle. The original DP is cited as such.

## Credits and license

The-Anh Vu-Le directed the research. ChatGPT agents drafted the new proof,
formalization, software and paper, and independently reviewed key arguments.
No person has endorsed the manuscript or checked every line. Bryant and Steel
are credited for the original question, closure/signature background and DP.
This package follows the repository's Apache-2.0 license.

## Reproducible handoff

`PALOMAR.json` records the immutable scoped source revision and exact submission
paths. `palomar-submission.zip` and `PAYLOAD.sha256` contain the source package;
`palomar-submission.zip.sha256` records its hash. Run
`python checks/check_submission.py` and
`python checks/package_submission.py --check` for static/package checks.
See `REVIEW.md` for independent checks and explicit verification limits.
