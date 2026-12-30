# Verification guide

Use Python 3.10 or later with assertions enabled. The [estimator](../checks/infer.py) and [executable checks](../checks/verify.py) use the standard library. The [catalogue checks](../checks/catalogue.py) require PyYAML and jsonschema.

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
python3 -B checks/package.py
```

Graph fixtures cover rooted binary trees and insertions of a single hybrid on four labelled taxa, including parallel arcs, and a graph with disjoint cycles. Each parent choice yields descendant clusters. The check compares the directly displayed splits with the rooted pair rule and independently computes the distance using averages over displayed resolutions.

Exact site distributions exercise a four-cycle with nonuniform latent masses and taxon-specific false positives and negatives. Pair-table examples include supported pairs with equal agreements but different cells and a complete matrix tie. Endpoint perturbations check the strict and weak comparisons. The input tests include block duplication, rational cutoff evaluation and invalid symbols and rates.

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
