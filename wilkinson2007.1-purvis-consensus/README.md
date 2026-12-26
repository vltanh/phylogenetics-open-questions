# Five Purvis MRP* failures and an exact weight region

**Question:** `wilkinson2007.1`, specifically the five unknown Purvis MRP* entries in Wilkinson et al. (2007), Table 2. **The overall catalogue question remains partial:** other methods' unknown cells are not settled here.

Three equally weighted binary trees on six ingroup taxa have a unique Purvis MRP optimum. Every input displays `01|2`; the optimum displays `12|0`. Its clade `{1,2,4}` is absent from all three inputs. Strict consensus therefore preserves all five violations:

| Property | Relationship | Original Purvis MRP* cell | Result |
|---|---|---|---|
| co-Pareto | Components | `?` | **No**: new clade `{1,2,4}` |
| co-Pareto | Triplets | `?` | **No**: `12|0` absent from all inputs |
| co-Pareto | Nestings | `?` | **No**: `{1,2} < {0}` absent from all inputs |
| sub-Pareto | Triplets | `?` | **No**: contradicts unanimous `01|2` |
| sub-Pareto | Nestings | `?` | **No**: contradicts unanimous `{0,1} < {2}` |

The result is stronger than selecting one problematic optimal tree: **the optimal topology is unique over all 2,752 rooted topologies, including every multifurcation**, with score 17 versus at least 18 for all others.

## Exact weighted characterization

For nonnegative weights `(a,b,c)` on the three input matrices, the same topology is optimal exactly when

```
-2a + 3b ≥ 0     3b - 2c ≥ 0
a + b - c ≥ 0    2a - b + 2c ≥ 0.
```

It is uniquely optimal exactly when **all four inequalities are strict and `a > 0`**. The zero-weight boundary is included. If `a=c=1`, the exact interval for uniqueness is `2/3 < b < 4`. Explicit competitors prove every necessary inequality and the extra condition `a>0`; rational conic certificates prove sufficiency.

## Contents

- [Manuscript PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Primary-source and novelty audit](docs/sources.md).
- [Verification and formal boundary](docs/verification.md).
- [Research log and remaining work](docs/research.md).
- `checks/verify.py`: exact exhaustive checker and deterministic Lean certificate generator.
- `lean/PurvisConsensus/`: the complete matching Lean proof draft, literal coloring objective, structural cover, finite certificates, and cone proof.
- `lean/palomar/PurvisConsensus/`: independent Challenge, full Solution, comparator configuration, and schema-validated `formalization.yaml`.
- [Submission instructions](submission/README.md) and reproducible package/hash manifest.

## Verification status

**Exact Python checks passed. Lean is source reviewed but uncompiled, as requested.** Neither the Lean kernel, Nanoda nor the Palomar comparator has run. Zero proof holes or custom axioms occur in the library or Solution; the Challenge contains only its ten intentional target holes. Do not treat this as a kernel-verified theorem or an accepted Palomar submission.

The independent computation checked 33,024 character scores using raw-vertex Sankoff dynamic programming against exhaustive vertex colorings, all 16,694 disjoint family joins, all 54 exact conic certificates, and 1,331 nonnegative integer weight triples. The two tree enumerators independently generate the same 2,752 topologies.

From this directory:

```bash
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/package.py --check
```

`checks/verify.py --write` regenerates the finite data and computation report. `lean/scripts/sync_palomar.py` regenerates the independent interfaces and full solution. `python checks/package.py` refreshes the submission archive and manifest after changes. The latter needs `PyYAML` and `jsonschema`.

The optional later build is documented in `submission/README.md`; no compilation was performed in this research pass. A large `decide +kernel` reduction may need substantial memory/time.

## Attribution and scope

Unstarred Purvis MRP failures and starred triplet/nesting Pareto failures were already known and are not novelty claims. The five formerly unknown starred cells and the complete weight region are the target contribution. A bounded primary-source/literature audit found no previous resolution, without claiming an exhaustive priority guarantee.

This draft was generated with AI assistance for the repository maintainer; author review is pending. The retained-fork cover implementation pattern follows the earlier `wilkinson2007.2-mss-pareto` repository work; the objective, matrix, witness and cone are different. The directory follows the reference `fischer2025-perfect.3-fixing-taxon-extremum` layout. Lean and Mathlib are pinned to `v4.37.0-rc1`.
