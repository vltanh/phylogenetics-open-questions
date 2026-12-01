# Fixed-degree quartet optimization from weak hierarchies

**Question:** `bryant2001.1` — Bryant and Steel (2001), extension of their
`O(n^(d+2))` split-constrained quartet optimization bound to larger fixed degrees.

**Claimed resolution, verified in pinned Lean:** an exact **`O_d(n^(d+2))` algorithm for every fixed
`d >= 4`**, including signed rational quartet weights and infeasible inputs,
under the broader assumption of a rooted weak hierarchy. Combined with the
published weakly-compatible degree-three case, this answers the original
all-fixed-degree conjecture. This revision strengthens the earlier degree-five
partial result in the same question directory.

The mathematical proof and exact prototype have independent cross-reviews.
The full pinned Lean build passes; an enforcing module-aware audit checks all
217 library/Solution declarations with only standard axioms. Comparator accepts
all 24 original targets with both NanoDa and Lean default kernels. All 69
original public and private theorem statements are preserved, and the shared
definition module is byte-identical to the original PR archive. This unpublished
complete result remains Claimed. No human specialist endorsement or external
Palomar submission is claimed.

## What establishes the bound

Encode a partition into `r` children as an `(r+1)`-coloring, using color zero
outside its parent. In a Natarajan-shattered set, each color occurs in at most
two of the available label pairs. Three occurrences would give three input
clusters with all three pairwise-only intersections nonempty. For color zero,
use the parent complements. Double-counting bounds the dimension by `r+1`.

A self-contained multiclass Sauer proof then bounds the complete table by
`O_r(n^(r+1))`. A binary trie enumerates all valid prefix colorings, with
constant work per fixed-degree fiber transition, and constructs the table in
`O_d(n^(d+1))` time. Bryant–Steel's existing quartet recurrence supplies the
claimed `O_d(n^(d+2))` optimizer. It retains arbitrary signed weights and exact
infeasibility handling.

The earlier residual-list method remains in the appendices and as an independent
implementation. Its `2|U|^5 binom(k,r-4)` bound can be useful on sparse families.
An explicit example shows that rooted weak hierarchies strictly extend the
original weakly-compatible split input class.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: nine-page draft with full proofs, source
  credit, and the formalization boundary.
- `checks/solver.py`: exact rational optimizer with the new trie enumerator.
- `checks/verify.py`, `checks/verification.json`: independent finite checks.
- `lean/DegreeFive/`: verified proof sources, including the generic
  multiclass counting lemma and actual partition-labeling/decoding bridges.
- `lean/palomar/DegreeFive/`: **24** independent Challenge/Solution targets,
  Comparator configuration and v0.4 metadata.
- `RESEARCH.md`, `REVIEW.md`: source audit, proof route, cross-review and limits.
- `SUBMISSION.md`, `PALOMAR.json`: pinned submission handoff and source coordinates.
- `palomar-submission.zip`, `PAYLOAD.sha256`: deterministic source payload.

## Verification status

The new trie, previous residual enumerator and literal set partitions agree on
302 weak-hierarchy families and 4,997 decompositions. The checks also cover
1,033 recognition instances, 1,279 prefix families, 2,823 generating clusters,
4,555 residual lists, all 32,906 candidate residual families through five taxa,
and all 256 Boolean-cube masks. The optimizer matches direct tree scoring on
64 signed-rational profiles, considering 39,256 literal trees and scoring
1,744 feasible trees. Degree six is included.

The proof interfaces and copied definitions are synchronized. The pinned full
build, enforcing audit, Comparator, metadata validation, exact checks and
rendered-PDF review passed during integration on 30 November 2026. The audit
allows only `propext`, `Classical.choice` and `Quot.sound`. Proof holes occur
only in the intentional Challenge. [REVIEW.md](REVIEW.md) records scope and
[docs/CREDITS.md](docs/CREDITS.md) records the integration work.

The published tree/decomposition correspondence and quartet recurrence, RAM
accounting, the standard interval example and Python-to-Lean extraction remain
outside the formal targets. They are stated openly in the paper; the new
multiclass count and exact table enumeration do not assume their conclusions.

## Run the prototype and checks

```sh
python checks/solver.py checks/example.json
python checks/verify.py
python lean/scripts/check_interfaces.py
python checks/check_submission.py
python checks/package_submission.py --check
```

Taxa are `0,...,n-1`, with outgroup `0`. Clusters exclude `0`; all non-root
singletons and the full non-root set are required. `degree` is the maximum
**unrooted vertex degree**, giving at most `degree-1` child clusters. Omitted
quartet weights are zero; signed integers and fraction strings such as `"7/2"`
are supported. The example is a rooted weak hierarchy outside weak split
compatibility and returns score `7/2`.

The complexity bound counts arithmetic operations, following the source model; rational bit complexity is outside the claim. The implementation uses an actual binary prefix trie and exact Python rational
arithmetic. Its purpose is a reproducible small-instance optimizer; no claim of
large biological-dataset scalability is made.

## Main Lean map

| Paper content | Source declarations |
| --- | --- |
| Classical multiclass count, reproved | `multiclass_sauer` |
| Per-label obstruction and dimension | `cube_label_degree`, `weak_hierarchy_ndim` |
| All-degree complete-table bound | `coloring_count`, `all_degree_decomposition_count` |
| Prefix trace closure and exact enumeration | `weak_trace`, `prefix_step_exact`, `prefix_enum_exact`, `colored_enumeration_exact`, `prefix_count` |
| Fast recognition criterion | `weak_iff_pair_closure` |
| Generating pairs and specialized residual method | Earlier 13 targets, retained in Appendices A–C |

`partition_has_coloring` and `decoded_partition` provide explicit coverage and
soundness for actual unordered cluster partitions. The source checker matches
Challenge and Solution target headers to the library; it does not run Lean.

## Credits and reproducible handoff

The-Anh Vu-Le directed the research. ChatGPT agents drafted and cross-reviewed
the mathematics, Lean, software and paper. Bryant and Steel are credited for
the question and quartet recurrence; Haussler and Long are credited for the
classical multiclass counting framework. No person has endorsed the manuscript
or certified every proof. The package follows the repository's Apache-2.0 license.

`PALOMAR.json` identifies the integrated package and submission paths. The archive contains the full payload and `PAYLOAD.sha256`;
`palomar-submission.zip.sha256` records its hash. Regenerate with
`python checks/package_submission.py` only after deliberate source changes,
then select the final reviewed commit as described in `SUBMISSION.md`.
