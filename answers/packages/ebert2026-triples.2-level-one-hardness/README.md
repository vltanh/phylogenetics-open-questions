# Required and forbidden LCA triples at bounded level

[The manuscript](docs/paper.pdf) studies the restriction question in Section 7 of [Ebert, Lindeberg and Hellmuth](https://arxiv.org/abs/2606.24415). Under their condition (T1), a rooted triple has a unique LCA for each pair, equal cross LCAs and a close-pair LCA strictly below them.

Deciding agreement is NP-complete for rooted cactus networks, including the semi-binary and binary level-one classes. Two required triples suffice. Positive instances of the reduction have binary normal witnesses with exactly one reticulation. For every fixed higher level k, a separate reduction forces a block of rank k. This yields NP-completeness at level at most k and at level exactly k, including for binary normal networks. The rank convention counts indegree excess in each block. Unrestricted binary networks and counting reticulation vertices with unbounded indegrees are separate questions.

At level zero the forbidden-only problem is NP-complete for every fixed maximum outdegree at least two. The mixed problem on trees of unrestricted outdegree has the polynomial algorithm of [He et al.](https://doi.org/10.1142/S0219720006001709).

See the [source audit](SOURCE_AUDIT.md), [TeX](docs/paper.tex), [proof map](docs/FORMALIZATION.md), [Lean statements](lean/palomar/LevelOneTriples/Challenge.lean) and [comparator configuration](lean/palomar/LevelOneTriples/comparator.json). Lean proves the explicit satisfiability equivalences. The complexity and certificate-size arguments are in the paper.

```sh
python3 checks/verify.py
python3 checks/reduction.py 3 '[[1,2,3]]' --style reduced --assignment '[0,1,0]'
python3 checks/reduction.py 3 '[[1,2,3]]' --style tree --degree 5
python3 checks/reduction.py 3 '[[1,2,3]]' --style fixed-level --degree 4 --assignment '[1,0,0]'
python3 checks/sync_palomar.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The Python commands use the standard library of Python 3.10 or later. The reducer takes one-based variable indices and emits labelled triple sets and an optional network for a supplied satisfying assignment. The finite tests cover Boolean constraints, decoded assignments, graph and display checks and a survey of anchor placements. The Lean project pins the toolchain and Mathlib revision in [lean-toolchain](lean/lean-toolchain) and [lakefile.toml](lean/lakefile.toml).

Patricia A. Ebert, Anna Lindeberg and Marc Hellmuth posed the question. The-Anh Vu-Le directed the research. The package is licensed under Apache-2.0.
