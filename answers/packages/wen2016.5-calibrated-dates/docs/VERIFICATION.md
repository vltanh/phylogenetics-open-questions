# Verification guide

Use Python 3.10 or later with assertions enabled. The [estimator](../checks/infer.py), [epoch calculation](../checks/whole.py) and [executable checks](../checks/verify.py) use the standard library. The [catalogue check](../checks/catalogue.py) needs PyYAML and jsonschema.

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
python3 -B checks/package.py
```

The exact checks sum the distribution over labelled binary topologies for repeated samples. They compare branch recursions to trio topology probabilities, verify a partition into bins including overflow, and evaluate parental, cross-species and twin cumulative probabilities analytically. A zero report has positive integrated probability even where zero shift is incompatible. Rational posterior calculations exercise the truncation bound and stationarity with asymmetric proposals.

The inversion tests integrate the reported moments by conditioning on the first loss that clips a compressed meeting age. The remaining tail is geometric. This yields raw and once-shifted scores independently of the inverse formulas. The tests use all hybrid labels and interior parameter values. A seeded simulation generates whole Kingman genealogies, routes surviving hybrid lineages independently, and reports each tree with a shared loss. It checks the radius, true candidate inclusion and exclusion of a specified wrong candidate. Simulation illustrates the bounds. It cannot verify probability inequalities universally.

The continuous-data scripts use floating point. Decisions at numerical boundaries and moments near singular parameter limits need additional precision. The grid-based whole-tree calculation uses fractions and integer powers of two.

## Lean and manuscript

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
cd ..
python3 -B checks/comparator.py
```

The [audit](../lean/scripts/Audit.lean) examines every declaration in the library and Solution, including private helpers. Only propositional extensionality, classical choice and quotient soundness are permitted. Deliberate proof holes in Challenge state the independent targets. The audit writes dependencies to `lean/.lake/route_deps.tsv`. [paper_routes.tsv](paper_routes.tsv) lists named statements cited in the proofs. The [declaration table](theorem-map.tsv) links them to the library.

[Comparator](../checks/comparator.py) exports Challenge and Solution separately with the pinned toolchain and requests the Lean kernel, NanoDa and verified Con-Ron. To typeset [paper.tex](paper.tex), use `tectonic docs/paper.tex` from the package root. [package.py](../checks/package.py) compares the source archive and its checksum with the packaged files.
