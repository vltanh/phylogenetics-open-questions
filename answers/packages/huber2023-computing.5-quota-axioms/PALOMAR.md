# Palomar project

[Project coordinates](PALOMAR_SUBMISSION.json) · [Source archive](submission.zip) · [Checksum](submission.zip.sha256) · [Manifest](MANIFEST.sha256)

The Lean project is `answers/packages/huber2023-computing.5-quota-axioms/lean` in the catalogue and `lean` in the extracted archive. The [metadata](lean/palomar/QuotaConsensus/formalization.yaml) identifies the [paper](docs/paper.pdf) and scope. The [statement table](docs/theorem-map.tsv) lists declarations by paper result.

[Challenge](lean/palomar/QuotaConsensus/Challenge.lean) imports the shared definitions of the domain, voting rules, quotas and edit costs. [Solution](lean/palomar/QuotaConsensus/Solution.lean) uses the [proof library](lean/QuotaConsensus.lean). The [Comparator configuration](lean/palomar/QuotaConsensus/comparator.json) selects the theorems and permitted axioms. Use `python3 -B checks/comparator.py` after `lake build` in the Lean project, running the Python command from the package root.

See the [proof map](docs/FORMALIZATION.md), [source conventions](docs/REPORT.md) and [verification commands](docs/VERIFICATION.md).
