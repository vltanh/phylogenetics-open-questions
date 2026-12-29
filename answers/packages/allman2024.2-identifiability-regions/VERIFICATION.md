# Verification

The package is AI reviewed and Lean verified for the local placement comparison in the [paper](docs/paper.pdf). The [formalization guide](docs/FORMALIZATION.md) describes the model assumptions and the scope of the proofs. The checks concern those claims. They do not establish human peer review or publication.

## Build and replay

Use the toolchain in [lean-toolchain](lean/lean-toolchain) and the Mathlib revision in the [Lake configuration](lean/lakefile.toml). The [manifest](lean/lake-manifest.json) pins the dependencies. Use Python 3.10 or later with assertions enabled. Run these commands from the package root or a fresh extraction of the archive.

```sh
python3 -m pip install -r checks/requirements.txt
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
python3 -B checks/check_package.py
python3 -B checks/verify.py
```

[Challenge](lean/palomar/TriangleRegions/Challenge.lean) imports definition modules and uses `sorry` to mark target statements. [Solution](lean/palomar/TriangleRegions/Solution.lean) imports the proof library. The [export generator](checks/generate_palomar.py) derives the declarations from library signatures and the [target map](checks/target-map.json). The [package check](checks/check_package.py) compares the exports, [Comparator configuration](lean/palomar/TriangleRegions/comparator.json), [metadata](lean/palomar/TriangleRegions/formalization.yaml), [theorem map](docs/theorem-map.tsv), dependency pins and audit coverage.

The [replay script](checks/comparator.py) runs `lake env lean scripts/Audit.lean` in the Lean project. The [audit](lean/scripts/Audit.lean) checks the axioms of the library and Solution declarations including auxiliaries, permitting only `propext`, `Classical.choice` and `Quot.sound`. It requires the exported solutions and writes proof dependencies to `lean/.lake/route_deps.tsv`.

Separate `leanexport` runs supply Challenge and Solution to Comparator. It compares the target statements and replays the solution with the Lean kernel, verified Con-Ron and NanoDa. The script reads the primitive targets and the kernel executables from the pinned Lean distribution. Its temporary files live under `lean/.lake/compare`.

## Manuscript and calculations

The [reference check](checks/check_routes.py) compares references in [the TeX proofs](docs/paper.tex) with the [paper dependency table](docs/paper_routes.tsv) and the audit output. It groups declarations by numbered result and follows auxiliary proofs up to the next mapped declaration. This compares dependencies. The [formalization guide](docs/FORMALIZATION.md) explains the mathematical correspondence.

To typeset an independent copy, use Tectonic with a fresh output directory.

```sh
mkdir ../paper-preview
tectonic --outdir ../paper-preview docs/paper.tex
```

The [regressions](checks/verify.py) check the relation of the bounded chart to the odds chart, exact inverse identities, isolated roots, the product limit, endpoint rays, polynomial barriers, singleton boundaries, tree contractions, local sections and the command line interface. They run the symbolic checks in [verify_triangle.py](checks/verify_triangle.py) and [single](checks/single) and compare the floating-point classifier with exact decisions on rational examples. The real sign criterion is a Lean theorem. Python root isolation and numerical experiments are separate implementations.

From the catalogue package directory, compare the placement answers against the [companion solver](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/allman2024.1-stochastic-triangle-coordinates) using [the cross-check](checks/crosscheck_allman2024_1.py).

```sh
python3 -B checks/crosscheck_allman2024_1.py ../allman2024.1-stochastic-triangle-coordinates/checks/recover.py 160 99
```

Optional floating-point experiments sample image and ratio boundaries and estimate frequencies under a specified parameter distribution. The sampler evaluates the candidate equations and their gradients at high precision to limit cancellation near product data. Its normalized residual is a local diagnostic. The outputs depend on numerical tolerance and sampling.

```sh
python3 -B checks/sample_boundary.py ratio 300 1
python3 -B checks/sample_boundary.py image 400 2
python3 -B checks/montecarlo.py 20000 11
```

## Archive

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [archive builder](checks/build_archive.py) uses sorted relative paths and fixed timestamps. The archive contains the paper, the Lean project and executable checks. It excludes build caches, the archive itself and the outer checksum manifests. Use the checksum commands at the package root, and run the proof checks in a fresh extraction.
