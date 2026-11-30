# Farach 1995.1 — fixed-budget minimum-increment fitting

**Claimed (mathematical result; known problem answer, independent explicit gap proof).** Lean source is a manually reviewed draft, not compiled, and the Palomar challenge/solution is staged for replay, not certified or submitted.

Question: [farach1995.1](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), Farach–Kannan–Warnow (1995), Section 10, asks whether exact L-infinity minimum-increment additive tree fitting is polynomial time.

The answer is no unless P=NP. Ma–Wang–Zhang (1999), Section 3, already reports NP-completeness (attributing it to Wu–Chao–Tang, COCOON 1998); we could not inspect the latter full text. Ma et al. also give an O(n²) factor-3 approximation. This package independently proves an explicit bounded-integer gap reduction, adapted from the geometry of Agarwala et al.'s two-sided fitting reduction; it does not claim priority for NP-completeness or for the approximation algorithm.

- [Draft paper](docs/paper.tex): explicit matrix, satisfiable star embedding, general rooted-overlap soundness, NP membership, positive-integer input variant.
- [Lean definitions](lean/IncrementGap/Defs.lean), [proof](lean/IncrementGap/Proof.lean), [witness interface](lean/IncrementGap/Witness.lean).
- [Palomar challenge](lean/palomar/IncrementGap/Challenge.lean), [solution](lean/palomar/IncrementGap/Solution.lean), [comparator](lean/palomar/IncrementGap/comparator.json).
- [Independent finite witness check](checks/check_witness.py).

The reduction has yes optimum at most 4 and no optimum at least 33/8, for matrices with off-diagonal entries in {0,2,6,7,9,10,18,20}. Thus deciding budget 4 is NP-complete and every approximation ratio strictly below 33/32 is NP-hard. It is not a claim about inputs satisfying the triangle inequality.

Reproduce:
```sh
python3 checks/check_witness.py
cd lean
lake update
lake build IncrementGap
lake env lean scripts/Audit.lean
```
Run Palomar Comparator with the supplied challenge and solution module names/config after building. Challenge placeholders are intentional. The full star table specialization, tree-to-overlap interpretation, and complexity theorem are manuscript arguments; the Lean core proves gap soundness, the general star-table implication, and scalar lemmas. The complete package is therefore not yet end-to-end mechanically verified. See [verification boundary](checks/VERIFICATION.md).
