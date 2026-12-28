# Counting distinct trees and clusters in a phylogenetic network

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source conventions](PRIOR_WORK.md) · [Verification](VERIFICATION.md)

Descendant-set keys enumerate the distinct rooted trees and nonempty proper clusters of a network. On binary temporal tree-child inputs, r reticulations give 2^r trees. Counting distinct proper softwired clusters is #P-complete even for temporal normal inputs of reticulation depth at most two. On general binary networks the cluster count is #·NP-complete, even for temporal inputs without reticulation stacks and with reticulation depth at most three.

## Enumerate a network

```sh
python3 -B checks/enumerate_outputs.py checks/example.json --sets
```

The [input](checks/example.json) gives each vertex a list of children, empty at a leaf. Supply distinct strings in the label map exactly at the leaves. The [enumerator](checks/enumerate_outputs.py) accepts rooted acyclic inputs with arbitrary parent counts. It visits all inheritance profiles, so large networks can require exponential time and space. It prunes empty descendant sets and collapses equal sets along unary chains. The full set identifies the root in a tree key and is omitted from the proper cluster dictionary.

## Counting reductions

For the temporal normal construction the number of proper clusters is
$2\sum_A 2^{|\delta(A)|}+\sum_v 2^{\deg(v)}+m$.
The [graph tests](checks/verify.py) evaluate this formula on labelled edge occurrences and decode independent sets by integer division.

In the [projected construction](checks/projected.py), each input has a positive and a negative bit. Gate rows test complementation and clause satisfaction. The low-order bits of the oracle count absorb clusters below the marker spines and readings with a forced row. The quotient counts visible assignments that admit a full satisfying assignment.

Lean proves the hierarchy key and multiplicity formula, tree-child membership, distinct parent choices under incomparability, the explicit switching paths and contraction argument, the independent-set decoder and the projected-model decoder for arbitrary interior traces below the marker spines. Realization of the traces by binary fan-outs, general pruning semantics, bit costs and complexity-class foundations are manuscript arguments.
