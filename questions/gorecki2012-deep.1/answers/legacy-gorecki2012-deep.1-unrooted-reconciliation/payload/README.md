# Complementary hulls for jointly rooting gene and species trees

**Question:** `gorecki2012-deep.1`, Górecki and Eulenstein (2012), §4: extend
linear-time deep-coalescence reconciliation to an unrooted gene tree and an
unrooted species tree.

**Status: partial progress.** This package provides an unbounded, verified
combinatorial reduction and an audited `O(n log n)` implementation. It does not
establish the requested linear bound, missing-taxon extensions, or a complete
Lean refinement of the Python program. The catalogue question should remain
open/partial.

## Main result

For a proper species clade `A`, mark the complementary gene leaves. Write `b`
for their number, including multiplicities, and `H` for the number of original
gene-tree edges in their Steiner hull. Then

```
minimum lineage count over gene rootings = H - 2b + 3.
```

The minimum extra-lineage contribution is therefore `H - 2b + 2`. Summing these
weights over the proper clades of each species rooting gives its exact optimum
over gene rootings. Minimizing those species-root scores attains the joint
optimum. The proof uses literal inductive binary trees, actual clade-cover
counts, taxon-preserving edge root rotations, and a constructive two-color
root-existence argument. It assumes no numerical cost matrix or unproved
simultaneous-attainment theorem.

The mathematical results permit repeated gene labels, provided the gene and
species taxon sets agree. The joint-root theorem requires distinct species
labels. The executable currently supports complete, single-copy binary trees.

## Verified statements

The [draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex) contain seven
numbered results, with matching independent Palomar statements:

| Result | Lean theorem |
|---|---|
| Complementary-hull minimum, arbitrary numbers of leaves | `Tree.minimum_cover_hull` |
| Exact rooted-species reconciliation hull score | `Tree.literal_reconciliation_hull_minimum` |
| Joint optimum over both trees' edge roots | `Tree.joint_optimum_by_hull_scores` |
| Local species-root score update | `Tree.edgeScore_root_rotation` |
| Sparse segment union semantics | `Segment.merge_contains` |
| Exact amortized merge potential | `Segment.merge_amortized` |
| Total merge calls at height `h`: at most `2n(h+1)+n-1` | `Segment.singleton_build_bound` |

All names are under `UnrootedMDC`. The shared definitions are theorem-free.
The Challenge imports those canonical definitions and no proof module; Solution
forwards all arguments explicitly. The audit checks the entire proof library,
not merely the seven targets.

## Run the implementation

Input uses nested binary lists with string labels. The initial list roots only
encode the input unrooted trees; the program optimizes both roots.

```sh
python3 algorithm.py checks/example.json
python3 checks/verify.py --max-taxa 6
```

The example returns **4 extra lineages**. Every common pendant rooting of these
same eight-taxon trees costs **5**, showing why a same-outgroup shortcut is
insufficient. This last obstruction is exact computational evidence, not a
Lean theorem.

The implementation computes every species-root score, returns a jointly
optimal pair of rooted trees, and reports segment allocation/merge counts.
See [implementation and complexity](docs/implementation.md) for the algorithm,
its test coverage, and the unverified interfaces.

## Reproduce the formal checks

```sh
cd lean
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
```

The pinned environment is Lean/Mathlib `v4.37.0-rc1`. All proof modules,
Challenge, Solution, and the audit have passed local compilation. The audit
checked **442 library declarations**, using only `propext`, `Classical.choice`,
and `Quot.sound`; there are no admitted proofs in the library or Solution.
The Challenge contains the seven deliberate submission placeholders.

Exact independent enumeration passed all unrooted binary tree pairs through
six taxa. At six taxa this includes **11,025 pairs**, **99,225 rooted-species
optima**, and **6,510 complementary-hull identities**. The recovered gene root
was checked against the literal reconciliation cost for every species root.

## Novelty and limits

Yu, Warnow, and Nakhleh's 2011 simultaneous-attainment result is background,
reproved here; it is not claimed as new. The new candidate contribution is the
complementary-hull reduction and the all-side near-linear computation. The
2013 unified framework and 2020 median-tree paper keep species trees rooted;
the both-unrooted isometric algorithms optimize a different model.
See [literature audit](docs/literature-audit.md).

The formal cost is the standard rooted-clade extra-lineage objective. The
equivalence with general coalescent-history optimization is cited background;
no stochastic MSC law is formalized. The Python program, DFS-tour/Steiner
identity, RMQ implementation, and whole-program time/memory bounds are outside
the seven Lean theorem claims. The formal minimum selector is an enumerative
specification, not an extracted near-linear implementation.

The [Palomar package](lean/palomar/UnrootedMDC/) and
[submission notes](submission/README.md) are prepared for review. No author has
endorsed this draft, no human mathematical review is claimed, and no Palomar
submission or acceptance has occurred.
