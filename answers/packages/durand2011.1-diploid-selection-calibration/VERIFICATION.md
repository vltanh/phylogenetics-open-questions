# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_finite_loci.py
python3 -B checks/verify_linked.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [diploid checks](checks/verify.py) enumerate genotypes, spectra, selection doses and informative outcome words. The [independent-site checks](checks/verify_finite_loci.py) compare the count recursions and bias formulas against exhaustive ternary words. The [linked checks](checks/verify_linked.py) sample a chromosome from each ordered diploid algebraically, compare conditional tails under coupled changes, realize endpoint laws and test the optimized history against exhaustive binary policies.

The [generator](checks/generate_palomar.py) checks the signatures in Challenge and Solution against the proof sources. The [audit](lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records proof dependencies for the [reference check](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders. The [Comparator driver](checks/comparator.py) exports declarations with `leanexport` and runs the Lean kernel, NanoDa and verified con-ron.

On the catalogue copy run `python3 -B checks/build_archive.py --check`, `sha256sum -c palomar-source.zip.sha256` and `sha256sum -c MANIFEST.sha256` before regenerating the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
