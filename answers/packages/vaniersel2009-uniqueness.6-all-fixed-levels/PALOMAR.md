# Palomar project

[Project coordinates](PALOMAR_SUBMISSION.json) · [Source archive](palomar-source.zip) · [Checksum](palomar-source.zip.sha256) · [Manifest](MANIFEST.sha256)

The Lean project is `answers/packages/vaniersel2009-uniqueness.6-all-fixed-levels/lean` in the catalogue and `lean` in the extracted archive. The [metadata](lean/palomar/AllLevelsAPX/formalization.yaml) identifies the [paper](docs/paper.pdf) and scope. The [statement table](docs/theorem-map.tsv) lists declarations by paper result.

[Challenge](lean/palomar/AllLevelsAPX/Challenge.lean) imports the shared definitions of the network, frames, order relation, triplet sets and cover instances. [Solution](lean/palomar/AllLevelsAPX/Solution.lean) uses the [proof library](lean/AllLevelsAPX.lean). The [Comparator configuration](lean/palomar/AllLevelsAPX/comparator.json) selects the theorems and permitted axioms. Score upper bounds and hardness transfers depend on the pruned-frame lemma `FrameRigidity k`. The optional partition estimate uses `CutEstimate`. Use `python3 -B checks/comparator.py` after `lake build` in the Lean project, running the Python command from the package root.

See the [proof map](docs/FORMALIZATION.md), [source conventions](docs/REPORT.md) and [verification commands](docs/VERIFICATION.md).
