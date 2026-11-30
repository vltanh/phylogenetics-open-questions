# Palomar submission handoff

**Research status: Partial. Verification status: source-reviewed, uncompiled Lean draft.**

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `moulton2017.3-relabelled-distance-moments/lean`
- Challenge: `palomar/NetworkMoments/Challenge.lean`
- Solution: `palomar/NetworkMoments/Solution.lean`
- Comparator: `palomar/NetworkMoments/comparator.json`
- Metadata: `palomar/NetworkMoments/formalization.yaml`
- Pinned Lean/Mathlib: `v4.37.0-rc1`, exact transitive revisions in `lake-manifest.json`.

Select the immutable reviewed commit of the PR when submitting. The archive is generated from the complete question directory and contains the manuscript, proof sources, independent Challenge/Solution, metadata, checker and Apache license. `SOURCE_MANIFEST.sha256` records all source bytes; `SHA256SUMS` records the submission archive hash.

```sh
python3 lean/scripts/sync_targets.py --check
python3 checks/verify.py
python3 checks/package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NetworkMoments/comparator.json
```

The first three commands are local source/computational checks. The Lean build, axiom inspection and Comparator commands are the remaining submission-verification gates and have not been executed in this work. Only the independent Challenge intentionally contains placeholders. Library/Solution proofs have none. No acceptance or external submission is claimed.
