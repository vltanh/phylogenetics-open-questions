# Agglomeration orders: exact counts and unique minimizers

**Question:** `davidson2020.1`, Problem 3.5 of Ruth Davidson and Abraham Martín del Campo, *Combinatorial and Computational Investigations of Neighbor-Joining Bias* (2020), [DOI](https://doi.org/10.3389/fgene.2020.584785).

For an unrooted binary phylogeny with `n` taxa, let `H` be its internal skeleton, with `m = n − 2` vertices. The source paper's agglomeration orders are exactly the orders obtained by repeatedly removing an internal-skeleton leaf, with the final vertex receiving infinity.

This identification gives:

- An exact finite enumeration and leaf-deletion recurrence for every input tree.
- A practical exact count: sum the rooted hook-length counts over all infinity vertices, evaluated by a reroot pass in `O(m)` integer arithmetic operations.
- The sharp minimum `2^(n − 3)`, attained exactly by caterpillars (internal skeleton a path).
- The stronger lower bound `L × 2^(n − 4)` for `n ≥ 4`, where `L` is the number of leaves of the internal skeleton.

The hook-length formula and linear arithmetic reroot method are classical, including their rumor-centrality formulation in [Shah and Zaman (2011)](https://doi.org/10.1109/TIT.2011.2158885). They are credited as such. The package connects them to the precise source question and gives a self-contained extremal proof; it makes no priority claim for the underlying general graph-counting extremum.

Gao and Peng’s published edge-shelling formula gives the same exact count.
For an internal skeleton with at least two vertices, reversing a pruning order
gives connected vertex prefixes. An edge shelling determines precisely two
such vertex orders, one for each choice of the first vertex on its first edge.
Thus the agglomeration count is twice their edge-shelling count. Their
degree-factorial lower bound implies the caterpillar minimum and the leaf
factor. The draft supplies an independent Lean proof of the rank-to-pruning
correspondence, recurrence and extremal results. [Gao and Peng](https://doi.org/10.1007/s10801-020-00965-0)

## Contents

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Draft paper, proofs, examples, credit and exact formal scope |
| `lean/Agglomeration/` | Concrete graph/list definitions and Lean proofs |
| `lean/palomar/Agglomeration/` | Independent Challenge, matching Solution, comparator config and v0.4 metadata |
| `checks/agglomeration.py` | Exact integer counting CLI |
| `checks/verify.py`, `checks/results.json` | Independent exhaustive finite checks and saved results |
| `checks/static_check.py` | Definition/signature synchronization and admission scan |
| `selection.md` | Priority decisions and deferred older candidates |
| `scripts/package.py` | Reproducible submission archive builder |

## Formal status

The pinned Lean build and sandboxed Comparator passed all 17 targets with
both Lean and NanoDa. The enforcing audit checked 158 declarations in the
library and Solution for the permitted standard axioms.

The draft proves the source rank/path/list correspondence, the cardinality of a separately defined enumerator, the numerical recurrence, the finite-tree leaf identity, the lower bounds, and the path equality classification. It works with actual `SimpleGraph` adjacency and induced-tree connectivity/acyclicity; it does not assume the counting conclusion or its minimum as a model hypothesis. The phylogenetic corollary takes the internal skeleton and `m + 2 = n` as inputs; the paper explains the standard passage from a binary phylogeny to that skeleton.

The fast hook-length evaluator and its complexity are explicitly classical background. That Python implementation has independent exact checks; it is not a Lean-verified implementation. The statistical cone-volume/probability questions are not resolved by counting orders.

The pinned project uses Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The shipped Comparator configuration enables NanoDa.

## Run the count and checks

All Python programs use only the standard library, except optional metadata schema validation, which uses PyYAML and jsonschema.

```bash
python3 checks/agglomeration.py checks/path4.json
python3 checks/agglomeration.py checks/star4.json
python3 checks/verify.py
python3 checks/static_check.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The example skeletons have four internal vertices, so six taxa. Their counts are 8 for the path and 12 for the three-leaf star. Input is a JSON adjacency list on vertices `0,...,m−1`; edge lengths and taxon labels are unnecessary. For a general tree of maximum degree greater than three, the general count is still returned, while phylogenetic interpretation fields are `null`.

The exhaustive script checks all 987 unlabelled trees with at most twelve vertices. For each, it compares the hook/reroot count against an independent subset recurrence and checks the lower bound and exact equality class. For all 25 trees with at most seven vertices it also enumerates every permutation and compares counts separately by the infinity vertex. Full subcubic count spectra through fourteen taxa are saved in `checks/results.json`.

The operation bound counts arbitrary-precision integer arithmetic operations. Integer multiplication and division have their ordinary bit costs; no constant-time claim for those operations is made.

## Palomar package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. `Challenge.lean` imports Mathlib and a byte-identical copy of shared definitions, without importing the implementation. `Solution.lean` supplies exactly the same 17 target signatures from the proof development. The v0.4 metadata records the verified results and formal scope.

```bash
python3 scripts/package.py
```

This writes `submission.zip` containing the paper, complete pinned Lean source, comparator files, metadata, license, checks and provenance. The repository includes the reproducible archive. No Palomar submission is made by these scripts.

To validate the metadata against a local copy of the official v0.4 schema:

```bash
python3 checks/static_check.py --schema /path/to/v0.4.schema.json
```

Reproduce the pinned build and dependency audit from `lean/` with
`lake build` and `lake env lean scripts/Audit.lean`. For NanoDa replay,
put the pinned toolchain’s `bin` directory first on `PATH`.

## Review and provenance

The mathematical arguments and code were drafted with an OpenAI research assistant. They require maintainer review before publication attribution. The cited paper authors have not been contacted. `docs/paper.tex` has the result-to-declaration correspondence. `selection.md` records why older candidates were deferred instead of being represented as solved.
