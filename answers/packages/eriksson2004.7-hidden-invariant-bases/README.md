# Invariants with hidden vertices in the homogeneous binary tree model

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

This package computes the full polynomial invariant ideal for any rooted tree and any set of observed vertices in Eriksson's binary model with four free transition entries shared across all edges and the uniform root. The degree-wise mode returns a vector-space basis in a prescribed degree without attempting elimination. The full mode eliminates linear dependencies first, then computes a Gröbner basis with four parameter variables and the independent observed variables.

Eriksson's original hidden-node question is in Section 1, p. 150, beside Equation (1). Pachter and Sturmfels give sum–product and study Newton polytope vertices for the homogeneous model in Section 5 and Proposition 14. The general Markov ideal of Allman and Rhodes, Theorem 4, allows unrelated edge matrices. The present procedure computes all equality constraints with the transition parameters tied across edges. [Eriksson](https://doi.org/10.1145/1005285.1005308) · [Pachter and Sturmfels](https://pmc.ncbi.nlm.nih.gov/articles/PMC528960/) · [Allman and Rhodes](https://arxiv.org/abs/math/0410604)

## Run the generator

Install the pinned Python packages in your environment using `python -m pip install -r checks/requirements.txt`. With two children of a hidden root, vertex 0 is the root and both leaf labels are observed.

```sh
python checks/invariants.py --parents 0 0 --observed 1 2
python checks/invariants.py --parents 0 0 1 1 2 2 --observed 3 4 5 6 --degree 2
python checks/verify.py
```

The first command gives `p10 - p01`. The second gives the 115-dimensional space of quadrics in the balanced four-leaf tree before removing the linear redundancies. Omitting `--degree` computes the full ideal. The Gröbner step can be expensive. The checker verifies coefficient arrays against all complete assignments for 326 observation sets and checks the two small ideals in the paper and the balanced quartet rank.

## Lean draft

The Lean statements cover reverse pruning, the coefficient criterion, separation by degrees, compression and graph elimination, and the two small examples. The five proof placeholders are identified in `lean/HiddenInvariants/Proof.lean`. The toolchain and dependency commits are pinned. Lean compilation and Comparator are deferred.

The-Anh Vu-Le directed the work. OpenAI Codex prepared the source comparison, algorithms, checks and statements. Nicholas Eriksson supplied the mathematical model and question.
