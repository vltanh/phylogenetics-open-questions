# Exact quota conditions and canonical repairs for network consensus

**Question:** `huber2023-computing.5`. **Status: Partial.**

The broad axiomatic question remains open. This draft completely characterizes the two-quota rule for arbitrary finite rationally weighted profiles:

`p >= 1/2`, `q >= 2/3`, and **`p <= q`** are necessary and sufficient.

The cross-quota condition is missing from the published general Lemma 20. Four **distinct** four-taxon inputs refute its independent-parameter statement at `p=3/4, q=2/3`. The published default `p=1/2, q=2/3` is valid.

For every pair of quotas above the separate lower bounds, a single addition pass gives the **unique least compatible extension**, and a single deletion pass gives the **unique greatest compatible subsystem**. This includes the reversed-quota region.

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Exact rational algorithm](algorithms/consensus.py) and [four-input example](algorithms/example.json).
- [Proof sources](lean/QuotaConsensus), [independent Challenge](lean/palomar/QuotaConsensus/Challenge.lean), and [Solution](lean/palomar/QuotaConsensus/Solution.lean).
- [Verification and theorem map](docs/verification.md), [research decisions](docs/research-log.md), and [Palomar handoff](PALOMAR.md).

## Verification status

The complete Lean proof drafts are source-reviewed and **uncompiled**. No kernel acceptance, executed axiom audit, Comparator or NanoDa result is claimed. Intentional holes occur only in the independent Challenge. Every numbered new theorem in the paper has the same statement and proof in the source draft; the published network/encoding equivalence is a cited prerequisite, not a newly formalized graph theorem.

Independent checks cover four literal graph encodings, 126 invalid-quota witnesses, 2,880 weighted profile/quota combinations and 125,041 enumerated repair comparisons. These checks include exact threshold ties and zero weights.

## Reproduce

```sh
python checks/verify.py
python algorithms/consensus.py algorithms/example.json
python checks/audit_package.py
python checks/build_submission.py
```

Build the manuscript with `pdflatex` in `docs/`. A later formal checking stage can run `lake build` in `lean/`; dependencies are pinned. This task deliberately did not run Lean compilation.

No external submission has been made. The work follows `fischer2025-perfect.3-fixing-taxon-extremum` and adds one question directory only.
