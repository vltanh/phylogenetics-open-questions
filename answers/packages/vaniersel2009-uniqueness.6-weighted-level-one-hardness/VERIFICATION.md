# Verification

Use Python 3.10 or later with PyYAML and jsonschema. The Lean toolchain and the Lake dependency revisions are pinned. Run the archive check on the catalogue copy before rebuilding the PDF.

```sh
python3 -B checks/package.py --check
sha256sum -c submission.sha256
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/unweighted_dag_audit.py
python3 -B checks/dag_audit.py
python3 -B checks/recover.py
python3 -B checks/unweighted_reduction.py checks/example-unweighted-input.json --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The graph tests construct directed networks, enumerate switchings and read displayed triplets from lowest common ancestors. The recovery tests permute the taxon names and compare the reconstructed score with these independent displays. The audit checks the library and Solution against the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. Comparator checks fresh local exports with Lean, NanoDa and verified Con-Ron.
