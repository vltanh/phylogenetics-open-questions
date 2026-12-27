# From rooted restrictions to semi-directed encoding at every bounded level

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Lean](lean/OutgroupRestriction/) · [Source archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

For each $k\ge2$, ordinary rooted encoding on simple networks by $k+1$ leaves implies semi-directed encoding by $k+2$ leaves. This is the outgroup reduction asked for by [Holtgrefe, Huber, van Iersel and Moulton](https://arxiv.org/abs/2610.07855v1). The paper proves the rooted input by aligning the reticulation permutations of a marked generator. The semi-directed bound holds against competitors of arbitrary level. Both arities are sharp at levels two and three. Optimality at higher levels remains open.

A single marked restriction can conceal a rooted block. The family of marked restrictions recovers reduced rooted inputs by reading the ordered chains of hidden blocks in ordinary two-leaf restrictions. On unreduced inputs, even the full marked network can lose a redundant block. Simple pieces without an eligible leaf are reconstructed by matching orbits of sides and comparing pairs of labels.

## Executable checks

Run with Python 3.10 or later.

```sh
python3 -B outgroup.py examples/no-level-two-outgroup.json
python3 -B outgroup.py --cards examples/diamond-cards.json
python3 -B checks/verify.py
python3 -B checks/decks.py
python3 -B checks/generators.py
python3 -B checks/placements.py
python3 -B checks/words.py
```

[The word decoder](checks/words.py) reads the order and multiplicity of hidden blocks from binets and reduced views with independently renamed vertices. It tests nested chains and the strict charge bound for a hidden block.

The network example has no eligible leaf. The marked example supplies all single deletions of a simple piece. Deleting `x` hides a diamond above the cluster `a,b`. The decoder assumes a realized family of the kind in Theorem 10. The generator check exhausts the rooted generator shapes and side lengths at the boundary $n=\max(4,r+2)$ for positive ranks $r\le3$.

## Formal scope

The [Challenge](lean/palomar/OutgroupRestriction/Challenge.lean) and [Solution](lean/palomar/OutgroupRestriction/Solution.lean) expose the reduction on restriction families, the loss decoder and finite witnesses. The transfer theorem takes ordinary rooted encoding and structural graph laws as explicit hypotheses. The all-level theorem derives ordinary encoding from the low-rank trinet theorem and generator readout laws. The manuscript supplies their graph interpretations, including normalization, cut detection, eligibility and the classification of pieces without an eligible leaf. The [proof map](docs/FORMALIZATION.md) describes the exact scope and build commands.

The-Anh Vu-Le directed this research with assistance from OpenAI Codex.
