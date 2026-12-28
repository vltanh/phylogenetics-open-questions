# Farach 1995.1 — fixed-budget minimum-increment fitting

The pinned Lean build and local axiom audits passed for all six formal targets. This variant supplies the explicit witness and the satisfiability-to-feasibility equivalence in the rooted-overlap model for #500’s matrix and gap. [Earlier reduction](../farach1995.1-one-sided-hardness-pr-500/README.md).

Question: [farach1995.1](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Farach–Kannan–Warnow (1995), Section 10, asks whether exact L-infinity minimum-increment additive tree fitting is polynomial time.

The answer is no unless P=NP. Ma–Wang–Zhang (1999), Section 3, already reports NP-completeness (attributing it to Wu–Chao–Tang, COCOON 1998); we could not inspect the latter full text. Ma et al. also give an O(n²) factor-3 approximation. This package independently proves an explicit bounded-integer gap reduction, adapted from the geometry of Agarwala et al.'s two-sided fitting reduction; it does not claim priority for NP-completeness or for the approximation algorithm.

- [Draft paper](docs/paper.tex): explicit matrix, satisfiable star embedding, general rooted-overlap soundness, NP membership, positive-integer input variant.
- [Lean definitions](lean/IncrementGap/Defs.lean), [proof](lean/IncrementGap/Proof.lean), [witness and equivalence](lean/IncrementGap/Witness.lean).
- [Palomar challenge](lean/palomar/IncrementGap/Challenge.lean), [solution](lean/palomar/IncrementGap/Solution.lean), [comparator](lean/palomar/IncrementGap/comparator.json).
- [Independent finite witness check](checks/check_witness.py).

The reduction has yes optimum at most 4 and no optimum at least 33/8, for matrices with off-diagonal entries in {0,2,6,7,9,10,18,20}. Thus deciding budget 4 is NP-complete and every approximation ratio strictly below 33/32 is NP-hard. It is not a claim about inputs satisfying the triangle inequality.

Reproduce:
```sh
python3 checks/check_witness.py # 6,365,368 interval checks in an independent run
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```
Lean verifies the full star table, gap soundness and feasibility equivalence for the exact matrix at every budget 4+δ with 0≤δ<1/8. The manuscript supplies the tree-to-overlap interpretation, complexity argument and positive-integer variant. Comparator and NanoDa validation remain pending. [Verification boundary](checks/VERIFICATION.md).
