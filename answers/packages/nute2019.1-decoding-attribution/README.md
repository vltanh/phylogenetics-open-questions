# Decoder-induced underalignment and the attribution of missed protein homologies

[Question](../../../questions/nute2019.1.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Data and prior work](docs/PRIOR_WORK.md)

Even with a correct finite posterior and reference, the weighted decoder can have arbitrarily low recall and high expansion. For a single family, point scores leave the attribution of misses unidentified. In the study project intersection, at least 17.3% of missed reference links among repeated pairs fall outside any common order-preserving evolutionary relation if the original labels and sequences identify the same molecules. These disagreements must reach at least 63 families. If one of reference error or structural disagreement accounts for misses in at most ten families, the other accounts for at least 8,341 missed occurrences elsewhere.

These bounds depend on shared molecule identity and order. The BAliBASE intersection differs in size from the published benchmark. Measuring the decoder's effect requires the effective draws. The causes of the biological and simulation contrast remain open.

## Verification

Lean proves path validity, scores and optimizer bounds for all window sizes, simultaneous extrema, the refinement and mixture results, signed identities, exchangeability and tail bounds, the conflict certificate and the family omission inequalities. The paper supplies the history models and the interpretation of the software and study. Python evaluates the archived summary tables.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/benchmark.py
python3 checks/conflicts.py
python3 checks/family.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [finite checker](checks/verify.py) enumerates compatible paths for the toy posterior, checks the window construction and compares conflict ranks to exhaustive chains on a small grid. To reproduce the empirical tables from the [study project](https://github.com/ehsansaleh/msaevaluation/tree/b90ebced78df90e6624402a4c304542b1196e755), run `python3 checks/benchmark.py --fetch` followed by `python3 checks/conflicts.py --fetch`. The project intersection is an independent sample definition.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/DecodingAttribution/comparator.json) · [Source archive](submission/palomar-source.zip)

Michael Nute, Ehsan Saleh and Tandy Warnow posed the question and ran the experiments. Benjamin Redelings, Marc Suchard and contributors developed BAli-Phy. The-Anh Vu-Le directed the research.
