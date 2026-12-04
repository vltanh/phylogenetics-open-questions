# Exact Cactus chain-threshold filtering for short collinear rows

For `paten2011.1`, an MSLC refinement of forward collinear rows with shared stubs and fewer than $2\alpha$ available positions per row reduces exactly to weighted Simplex Matching. Here $\alpha$ is the minimum number of blocks in a chain. This gives a polynomial-time optimum and a witness refinement. The proof tracks the adjacency and 3-edge-connected quotients after the equivalence relation is refined. The general complexity remains open in this draft. [Paten et al., pp. 1514–1515](https://doi.org/10.1101/gr.123356.111) [Anshelevich and Karagiozova, Theorem 5.1](https://doi.org/10.1137/090752699)

The source release checks the minimum positive chain length and skips stub-only cycles. Under a literal threshold that includes those cycles, this same input class is feasible exactly when all rows share at least $\alpha$ columns. For every $\alpha\ge2$ there are three rows for which every initial chain is short and an optimum after rebuilding retains $2\alpha$ positions. [Pinned threshold scan](https://github.com/ComparativeGenomicsToolkit/cactus/blob/5062e324d84340b95e97f5030e4261059ddcea87/core/impl/cactus_core.c#L306-L322)

## Run

Use Python 3.11 or newer with NetworkX 3.5.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/optimize.py checks/example.json
python3 checks/optimize.py checks/example.json --include-empty-cycles
python3 checks/verify.py
```

The example has threshold two and rows with available column IDs `[0,1,2]`, `[0,1,3]`, and `[0,2,3]`. Column IDs are in the common forward order. The solver returns the optimum weight four and a list of retained columns with their row indices. Every occurrence absent from the output is a singleton. The stub-inclusive variant returns JSON `null` when infeasible.

The independent verifier rebuilt the Cactus graph for all 12,374 refinements of 1,332 test inputs, checked their optimum scores under both threshold conventions, and checked the short-chain family at 17 thresholds.

## Source and draft proofs

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean definitions](lean/CactusChainThreshold/Defs.lean) and [draft statements](lean/CactusChainThreshold/Main.lean)
- [Challenge](lean/palomar/CactusChainThreshold/Challenge.lean), [Solution](lean/palomar/CactusChainThreshold/Solution.lean), [Comparator](lean/palomar/CactusChainThreshold/comparator.json), and [Palomar metadata](lean/palomar/CactusChainThreshold/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Lean and Comparator compilation were deferred. Seven unfinished proof bodies cover the support invariant, realization of packings, exact scores, pair and triple reduction, simplex inequality, stub-inclusive case, and the family in which rebuilding combines short original chains. The full matching algorithm and runtime bound are described in the paper and implemented in Python. Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Benedict Paten, Mark Diekhans, Dent Earl, John St. John, Jian Ma, Bernard Suh, and David Haussler posed MSLC. Elliot Anshelevich and Adriana Karagiozova developed weighted Simplex Matching. The-Anh Vu-Le directed the contribution. OpenAI Codex assisted with the mathematics, software, and draft formalization.
