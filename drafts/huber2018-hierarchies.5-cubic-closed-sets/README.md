# Closed sets of nonbinary triplet systems in optimal cubic time

**Question: `huber2018-hierarchies.5`. Result status: Claimed.**

The draft gives a complete mathematical answer to the original dense-triplet algorithm
question: compute **all generalized SN-sets in `O(n³)` time and `O(n²)` auxiliary space**,
then answer a seed-closure query in `O(seed size + output size)` time. It includes an exact
matching cubic lower bound for deterministic mask-query algorithms on arbitrary dense
triplet tables.

The original question is in Huber, Moulton and Wu, *Hierarchies from Lowest Stable Ancestors
in Nonbinary Phylogenetic Networks*, Section 8, p. 230
([2018 online / 2019 issue](https://doi.org/10.1007/s00357-018-9279-5)).

## Result and prior work

Replace every unresolved triplet `a|b|c` by all three resolved triplets. This preserves
**every closed set and every seed closure**, even on nondense systems. For dense systems,
the published binary SN-tree algorithm of
[Jansson, Nguyen and Sung (2006), Section 3.1](https://doi.org/10.1137/S0097539704446529)
then applies. The binary cubic algorithm and its SCC characterization are already answered
in that literature and are explicitly credited; this draft supplies the exact nonbinary
adapter, a practical implementation and the query lower bound.

The implementation generates pair-graph neighbours on demand. It stores no graph edges or
expanded triplet list, giving quadratic workspace once the dense input is supplied.

For any closed set `A` and a disjoint set `B`, every exact deterministic algorithm must
inspect at least `choose(|A|,2) * |B|` mask cells. Otherwise a star can be added at an unread
crossing triple, making `A` nonclosed while leaving the algorithm's transcript unchanged.
Balanced sets give `Ω(n³)`.

## Files

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Implementation](src/snsets.py), [independent checks](checks/verify.py) and [recorded results](checks/results.json).
- [Lean definitions](lean/ClosedSets/Defs.lean), [reduction](lean/ClosedSets/Reduction.lean)
  and [query lower bound](lean/ClosedSets/Adversary.lean).
- [Independent Challenge](lean/palomar/ClosedSets/Challenge.lean),
  [Solution](lean/palomar/ClosedSets/Solution.lean), comparator and v0.4 metadata.
- [Prior-work search](PRIOR_WORK.md), [proof scope and statement map](PROOF_SCOPE.md),
  [status](STATUS.md) and [submission instructions](SUBMISSION.md).
- [Submission archive](palomar-submission.zip), [source hashes](SHA256SUMS),
  [independent review](REVIEW.md), and [selection audit](SELECTION.md).

## Run

```sh
python3 src/snsets.py --demo
python3 src/snsets.py examples/two_star_blocks.json
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
```

Input JSON contains `n` and `masks`, with one integer in `1,...,15` per triple.
For sorted taxa `a<b<c`, the mask bits are `1: ab|c`, `2: ac|b`, `4: bc|a`, `8: a|b|c`.
Stars may coexist with binary shapes. Cells are stored in colex order at index
`choose(c,3) + choose(b,2) + a`. Output gives every cluster and its hierarchy parent.

## Verification and limits

The independent literal-definition oracle agrees on **51,092 dense tables and 781,434
seed-closure queries**, including every dense table through four taxa. Expansion is also
checked on all **65,536 possibly nondense four-taxon tables**; **924** one-cell adversary
perturbations pass. These are reproducibility checks, not finite replacements for the proofs.

The pinned Lean build and the local Comparator check passed for all **14 finite targets**.
The bundled axiom audit accepted **100 library and Solution declarations** using only standard
axioms. The binary SN-tree theorem is a cited premise of the adapter. The paper analyzes the
algorithm and its running time, and the Python oracle checks the implementation.
The local Comparator run used Lean's default kernel. NanoDa replay remains pending.

The lower bound applies to arbitrary dense table input. It does not claim that every perturbed
table is network-realizable, or bound algorithms that receive a compressed network directly.
The graph algorithm requires density; the exact reduction itself does not. Time bounds count
word operations; the input table's cubic storage is excluded from the auxiliary-space bound.
