# Verification

## Lean and manuscript

Run from the package root with the [pinned toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Run Python with assertions enabled.

```sh
python3 -B checks/catalogue.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true ../checks/Examples.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [export check](checks/catalogue.py) compares theorem names and dependency pins and invokes [synchronization](checks/sync_palomar.py) in check mode. With PyYAML and jsonschema installed, `python3 -B checks/catalogue.py --schema` validates the metadata and alignment with the local schema.

[Challenge](lean/palomar/SparseHomoplasy/Challenge.lean) is self-contained apart from the Mathlib import. Its statement placeholders account for the corresponding Lake warnings. [Solution](lean/palomar/SparseHomoplasy/Solution.lean) imports the proofs. The [audit](lean/scripts/Audit.lean) uses `collectAxioms` on each library declaration, including auxiliary and private declarations, and on Solution targets. It permits only `propext`, `Quot.sound` and `Classical.choice`. The [route comparison](checks/check_routes.py) checks the numbered TeX proof references against the direct dependency table generated in `lean/.lake/route_deps.tsv`. The [proof map](docs/FORMALIZATION.md) identifies the underlying modules.

Local Comparator accepted the solution with Lean, NanoDa and verified Con-Ron. The [replay script](checks/comparator.py) uses fresh exports and the primitives of the pinned toolchain. It expects `leanexport` and `lake comparator` in the Lake environment. Rebuild the [PDF](docs/paper.pdf) using `tectonic docs/paper.tex`.

## Executable tests

```sh
python3 -B checks/verify.py
```

The [Python checks](checks/verify.py) validate witness histories independently of [the decoder](checks/solve.py), match graph signatures by reachable sample names and compare the arcs and realized states. The examples include all parent assignments with smaller-indexed parents through seven vertices, the clean cyclic ambiguity, nested hybrids with hidden parents and grandparents, positive and zero-origin hybrids, and arbitrary corruption of a single observed column on a small graph. The tests include weak witnesses split across patterns, a frequent-pattern panel, exhaustive local path counts on bounded examples, threshold constructions and a JSON round trip.

[Lean examples](checks/Examples.lean) use kernel reduction to evaluate noisy partner tests, audited gain and loss arcs and endpoint counts for ambiguous states.

## Standalone archive

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

[The archive tool](checks/package_submission.py) compares the member names, source bytes and checksum. Running it without `--check` packages the manuscript, proofs, checks, documentation and license.
