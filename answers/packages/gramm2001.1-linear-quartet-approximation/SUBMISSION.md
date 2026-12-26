# Reproducing the package

Use Lean 4.36.0 and the pinned Mathlib revision in `lean/lake-manifest.json`. The original `comparator.json` checks all 17 original targets and requests both independent kernels, con-ron and NanoDa; Comparator also checks the Lean default kernel. Its binaries must be on PATH. External-kernel verification is a separate execution from the static source checks.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetApprox/comparator.json
python3 /path/to/formalize-math-paper/scripts/route_check.py check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv
cd ..
python3 -B checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
```

The static metadata audit needs PyYAML and jsonschema. `checks/formalization-v0.4.schema.json` is the official schema copied into the package. `checks/audit.py` checks the independent Challenge definitions, every original compared theorem header, the source manifest, absence of proof admissions and custom axioms, and metadata. It does not invoke Lean or an external kernel.

`lean/scripts/Audit.lean` imports every library module and the Solution with `import all`, including private and generated declarations. It rejects any dependency beyond `propext`, `Classical.choice` and `Quot.sound`, prints the five research-result dependencies and writes `.lake/route_deps.tsv`. Challenge alone contains the 17 intentional statement-template holes.

The delivered deterministic `submission.zip` contains source, exact pins, the manuscript PDF/LaTeX, reports, metadata/schema and verification receipts. It excludes caches and build outputs. `SHA256SUMS` hashes every payload file, and `submission.zip.sha256` hashes the archive. To rebuild after an intentional source change, run `python3 checks/build_submission.py` and then its `--check` form.
