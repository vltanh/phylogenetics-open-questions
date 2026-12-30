# Verification

The package is AI reviewed and Lean verified. The mathematical claim is the one stated in the [paper](docs/paper.pdf). The [formalization guide](docs/FORMALIZATION.md) describes the encoding and its scope. The checks do not establish independent human review or publication.

## Build and replay

Use the toolchain in [`lean/lean-toolchain`](lean/lean-toolchain) and the Mathlib revision pinned by [Lake](lean/lakefile.toml). The dependency revisions are in [the manifest](lean/lake-manifest.json). The Python checks use Python 3.10 or later with assertions enabled. The package metadata check requires PyYAML and jsonschema.

Run these commands at the package root or in the extracted archive.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
python3 -B checks/check_package.py
python3 -B checks/verify.py
```

[Challenge](lean/palomar/FoldingGap/Challenge.lean) imports definitions and has intentional `sorry` placeholders for the target statements. [Solution](lean/palomar/FoldingGap/Solution.lean) imports the library and supplies the proofs. [The export generator](checks/generate_palomar.py) derives matching declarations from the library signatures and [target annotations](checks/target-map.json). The package check compares these declarations, the [Comparator configuration](lean/palomar/FoldingGap/comparator.json), [formalization metadata](lean/palomar/FoldingGap/formalization.yaml), [theorem map](docs/theorem-map.tsv), audit coverage and dependency pins.

The [replay script](checks/comparator.py) first runs `lake env lean scripts/Audit.lean` in the Lean project. The [audit](lean/scripts/Audit.lean) collects axioms of library and solution declarations, including auxiliary declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. It checks the presence of each exported solution and writes the proof dependencies to `lean/.lake/route_deps.tsv`.

The script exports the built Challenge and Solution independently with `leanexport`. Comparator checks the target statements and replays the solution with the Lean kernel, verified Con-Ron and NanoDa. Temporary exports and the configuration with local kernel paths reside under `lean/.lake/compare`. The package uses the executables and primitive targets of the pinned Lean distribution.

## Paper and data

The [reference check](checks/check_routes.py) compares numbered proof references in [the TeX](docs/paper.tex) with [the paper dependency table](docs/paper_routes.tsv) and the audit output. It groups declarations by result, follows auxiliary proofs and stops at other mapped results. This tests the indicated dependencies. The mathematical interpretation is in the paper and formalization guide. To typeset a separate copy, use Tectonic with a fresh output directory.

```sh
mkdir ../paper-preview
tectonic --outdir ../paper-preview docs/paper.tex
```

The [finite checks](checks/verify.py) use explicit occurrence trees and adjacency lists. They construct the terminal-arc quotient with multiplicities and remove single-species regions, independently construct the site graph and compare them. They search child placements for the full reconciliation rule, enumerate switchings on the example and small inputs, check the subtree cluster criterion, and compute block costs by vertex deletion. They test the Figure 6 transcription, the exact example vectors, binary copies and combs across budgets. Universal bounds and minimality over unrestricted finite vertex sets use the Lean proofs.

## Archive integrity

At the package root the following commands check the distributed files.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [archive builder](checks/build_archive.py) uses sorted relative paths, fixed timestamps and no build caches. The archive contains the manuscript, the Lean project and the checks. It excludes the archive itself and the outer checksum manifests. Run the build and replay commands in a fresh extraction to check the distributed sources.
