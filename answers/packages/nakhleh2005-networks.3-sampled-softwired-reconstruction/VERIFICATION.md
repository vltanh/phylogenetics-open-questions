# Verification

Run these commands from the package root with Python 3 and assertions enabled. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

## Proofs and statement alignment

```sh
python3 -B checks/catalogue.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [catalogue check](checks/catalogue.py) verifies export names and dependency pins. It calls [the synchronization script](checks/sync_palomar.py) in check mode to compare the statement wrappers, Comparator configuration and audit against their sources. With PyYAML and jsonschema installed, `python3 -B checks/catalogue.py --schema` checks the [metadata](lean/palomar/SampledNetwork/formalization.yaml) against the [local schema](checks/palomar-v0.4.schema.json) and verifies the alignment entries.

[Challenge](lean/palomar/SampledNetwork/Challenge.lean) is a standalone specification with theorem placeholders. Those placeholders account for the Lake warnings. [Solution](lean/palomar/SampledNetwork/Solution.lean) imports the proofs. The [audit](lean/scripts/Audit.lean) uses `collectAxioms` on the library declarations, including private and auxiliary declarations and Solution targets. It permits only `propext`, `Classical.choice` and `Quot.sound`. It writes the dependencies between numbered statements to `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) compares these dependencies with the numbered references in each [TeX proof](docs/paper.tex) and checks the [proof map](docs/FORMALIZATION.md). To typeset the manuscript use `tectonic docs/paper.tex`.

Local Comparator accepted the solution with Lean, NanoDa and verified Con-Ron. [The replay script](checks/comparator.py) takes fresh exports and uses the primitives of the pinned toolchain. It expects `leanexport` and `lake comparator` in the Lake environment and the pinned kernel executables.

## Executable checks

```sh
python3 -B checks/verify.py
```

[The tests](checks/verify.py) enumerate switchings in examples with bridges, nested blobs and interacting reticulations. They check witness locality, restricted clusters, projection to triples, replacement thresholds and finite Bayes optima for the hidden bits. Full-tree attacks compare coupled neighbouring words and their common record samples. Exact rational sums test the sparse-column probability and nonidentical-row domination. [The reconstruction tests](checks/examples.py) generate labelled branching histories through five leaves. They compare the decoded diagram with actual paths through reticulations and compare reconstructed topologies by labelled arc signatures. They test alternative stack resolutions, the equal pooled cluster sets, dependent reports, varying row laws and probability bounds. The [decoders](checks/reconstruct.py) are executable illustrations of the mathematical algorithms. The Lean audit applies to the mathematical statements.

## Standalone archive

```sh
python3 -B checks/package.py
(cd submission && sha256sum -c palomar-source.sha256)
```

[The archive script](checks/package.py) checks the compressed bytes and checksum against the source tree. The `--write` option creates the archive and checksum from the manuscript, proofs, license, documentation, metadata and executable checks.
