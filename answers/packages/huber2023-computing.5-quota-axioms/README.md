# Exact quota conditions and canonical repairs for network consensus

**Question:** `huber2023-computing.5`. **Status: Partial.**

The broad axiomatic question remains open. The result characterizes the two-quota rule for arbitrary finite rationally weighted profiles:

`p >= 1/2`, `q >= 2/3`, and **`p <= q`** are necessary and sufficient.

The cross-quota condition is missing from the published general Lemma 20. Four **distinct** four-taxon inputs refute its independent-parameter statement at `p=3/4, q=2/3`. The published default `p=1/2, q=2/3` is valid.

For every pair of quotas above the separate lower bounds, a single addition pass gives the **unique least compatible extension**, and a single deletion pass gives the **unique greatest compatible subsystem**. This includes the reversed-quota region.

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Exact rational algorithm](algorithms/consensus.py) and [four-input example](algorithms/example.json).
- [Proof sources](lean/QuotaConsensus), [independent Challenge](lean/palomar/QuotaConsensus/Challenge.lean), and [Solution](lean/palomar/QuotaConsensus/Solution.lean).
- [Verification and theorem map](docs/verification.md), [research decisions](docs/research-log.md), and [Palomar coordinates](PALOMAR.md).

## Verification

The [verification record](docs/verification.md) gives the scope of the pinned Lean build, standard-axiom audit, and independent kernel checking. The graph interpretation uses Huber, Moulton and Spillner's encoding theorem. Independent computational checks cover the literal graphs, rational quota boundaries, and extremal repairs.

## Reproduce

```sh
python checks/verify.py
python algorithms/consensus.py algorithms/example.json
python checks/audit_package.py
python checks/build_submission.py
```

The package audit uses PyYAML and jsonschema. Lean verification commands are in [PALOMAR.md](PALOMAR.md).

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex assisted with the manuscript, code, and independent review.
