# Required and forbidden LCA triples are NP-complete at level one

Draft answer to `ebert2026-triples.2`, the restriction question in Section 7 of [Ebert, Lindeberg and Hellmuth](https://arxiv.org/abs/2606.24415).

Deciding agreement is NP-complete for semi-binary level-one phylogenetic networks, where reticulations have indegree two and outdegree one. The reduction uses two required triples. It also proves hardness for binary level-one networks and for binary normal networks with exactly one reticulation. It uses the source's LCA test, with three unique pairwise LCAs and equal cross-pair LCAs above the close pair LCA.

At level zero, for every fixed maximum outdegree at least two, the forbidden-only problem is NP-complete. Bryant proved the binary endpoint. With unbounded outdegree, the mixed problem has the polynomial algorithm of He et al. The questions for unrestricted binary networks, higher fixed levels, and broader reticulation degree conventions remain open here. [Bryant, Theorem 2.20](https://doi.org/10.26021/2479) · [He et al., Theorem 1](https://doi.org/10.1142/S0219720006001709)

- [Draft manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Source audit](SOURCE_AUDIT.md).
- [Exact reducer and witness generator](checks/reduction.py) and [executable checks](checks/verify.py).
- [Lean definitions](lean/LevelOneTriples/Defs.lean), [theorem targets](lean/LevelOneTriples/Main.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/reduction.py 3 '[[1,2,3]]' --assignment '[0,1,0]'
python3 checks/reduction.py 3 '[[1,2,3]]' --style tree --degree 5
```

The first command requires Python 3.10 or later and only the standard library. It checks the truth relation, witness agreement and decoded choices, and a finite survey of anchor placements. The reducer uses one-based positive input variables. Its JSON output records labelled vertices and triple sets, and optionally emits the agreeing network for a supplied satisfying assignment.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All three theorem targets contain unfinished proofs. Lean and Comparator checks are deferred. The manuscript proves the graph-theoretic, certificate-size and complexity statements. The draft Lean targets state correctness of the explicit reductions.

Patricia A. Ebert, Anna Lindeberg and Marc Hellmuth posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, reductions, manuscript, checks and Lean draft. The package is licensed under Apache-2.0.
