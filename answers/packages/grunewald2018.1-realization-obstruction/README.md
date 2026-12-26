# Strict 2-tree decompositions do not guarantee triplet-cover realization

**Question:** `grunewald2018.1`
**Status:** **Claimed** negative answer. The pinned Lean build passed. All twelve Solution targets passed the standard-axiom audit.

The eight-vertex graph formed from a four-cycle by attaching one private vertex to each edge is 2-connected and has a strict decomposition into four triangle blocks. Distinct blocks meet in at most one vertex. It has only four triangles, so cannot cover the six interior vertices of a binary eight-leaf tree. The same construction works for every cycle length at least four.

A second graph has 21 vertices and exactly 19 triangles, so adding the natural missing global count does not repair the proposed criterion. Its 15 Kneser-graph triangles lie on only 15 vertices and violate the necessary Hall surplus of two.

The paper corrects the decomposition count to `|E| = 2q + m`, where `q = sum_i (|W_i| - 2)`. The claimed formula `|E| = 2|V| - 4 + m` additionally needs `q = |V| - 2`.

## Prior work and scope

- The original 2018 definition and question have no global triangle-count hypothesis. See [SOURCE_AUDIT.md](SOURCE_AUDIT.md).
- Dress–Steel (2009), Theorem 1.1 already characterizes injective tree-median realizations by Hall surplus. The exact sparse graph criterion is also already stated in the repository's `huber2017-minimum.1-minimal-triplet-cover-graphs` paper. These are **credited background**, not new results here.
- The new claims are the counterexamples to this specific 2018 sufficiency question, their stronger hypotheses, and the diagnosis of the missing count. The supplied polynomial recognizer implements consequences of the known Hall theorem; it does not claim a new optimal running time or construct a realizing tree.
- Targeted literature, branch/directory and PR searches did not identify an earlier treatment of this specific counterexample question. This is a bounded search, not an exhaustive novelty guarantee.

## Contents

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper with proofs and explicit formal boundary |
| [recognize.py](recognize.py) | Exact sparse-cover-graph recognizer and negative certificates |
| [checks/verify.py](checks/verify.py) | Graph certificates and 4,972 exhaustive Hall/matching comparisons |
| [lean/TripletRealization](lean/TripletRealization) | Graph, path, binary-shape and finite Hall proof sources |
| [lean/palomar/TripletRealization](lean/palomar/TripletRealization) | Independent Challenge, Solution, comparator and v0.4 metadata |
| [THEOREM_MAP.md](THEOREM_MAP.md), [TREE_INTERFACE.md](TREE_INTERFACE.md) | Exact formal scope and published dependency |
| [SUBMISSION.md](SUBMISSION.md) | Palomar packaging and reproduction commands |
| [RESEARCH_CHECKPOINT.md](RESEARCH_CHECKPOINT.md) | Uniform family, rejected routes and remaining work |

## Reproduce the checks

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/source_audit.py
python3 recognize.py
```

The twelve intentional Challenge placeholders are benchmark goals. The tree-median necessity theorem is an explicit hypothesis for the corresponding targets. See [TREE_INTERFACE.md](TREE_INTERFACE.md).

Prepared with OpenAI Codex assistance. Independent agent review checked the original definitions, all literal graph certificates, and the source-level proof interfaces. This is not peer review. The package is prepared for submission; it has not been submitted to Palomar.
