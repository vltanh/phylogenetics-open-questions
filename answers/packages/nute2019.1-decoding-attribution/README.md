# Decoder-induced underalignment and the attribution of missed protein homologies

[Question](../../../questions/nute2019.1.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Data and prior work](docs/PRIOR_WORK.md)

The historical BAli-Phy weighted column decoder can have arbitrarily low recall and arbitrarily high expansion even when the finite posterior and reference are correct. A single family's point scores leave the attribution of missed pairs unidentified. Across repeated sequence pairs in the study project, at least 17.3% of reference-link occurrences missed by posterior decoding must fall outside any shared order-preserving evolutionary relation if matching original labels and sequences identify the same molecules.

The bound constrains the combined contribution of reference error and structural disagreement under the shared-molecule assumption. The BAliBASE sample in the project files differs in size from the published benchmark. Measuring the decoding effect needs the effective draws. The respective causes of the biological and simulation contrast remain open.

## Verification

Lean proves the finite decoder examples, the general singleton criterion, the frequency and severity bounds and their limits, the refinement criterion, mixture witnesses, signed identities, exchangeability and tail bounds, and the rank certificate. The paper supplies the history models, the general path construction, the application to the study and the interpretation of software and data. Python checks the empirical inputs and arithmetic.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/benchmark.py
python3 checks/conflicts.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The [finite checker](checks/verify.py) enumerates compatible paths for the toy posterior, checks the window construction and compares conflict ranks to exhaustive chains on a small grid. To reproduce the empirical tables from the [study project](https://github.com/ehsansaleh/msaevaluation/tree/b90ebced78df90e6624402a4c304542b1196e755), run `python3 checks/benchmark.py --fetch` followed by `python3 checks/conflicts.py --fetch`. The project intersection is an independent sample definition.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/DecodingAttribution/comparator.json) · [Source archive](submission/palomar-source.zip)

Michael Nute, Ehsan Saleh and Tandy Warnow posed the question and ran the experiments. Benjamin Redelings, Marc Suchard and contributors developed BAli-Phy. The-Anh Vu-Le directed the research.
