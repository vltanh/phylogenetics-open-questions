# Standalone source archive

Extract `source.zip` and run the Python checks from the extracted package root.

```sh
python checks/verify.py
python checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The source pins the Lean toolchain and Mathlib revision. The statement and solution environments for Comparator are specified in [comparator.json](../lean/palomar/CollapsePrior/comparator.json). Proof placeholders appear in the Challenge file, and the Solution imports the proved library.

The accompanying manifest links the archive to its source revision and records the SHA-256 digest of each archived file. Run `python checks/package.py --check` from an intact repository package to check every archived byte and the manifest.
