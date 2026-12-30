# Verification guide

Use Python 3.10 or later with assertions enabled. The enumeration and numerical checks use the standard library. The catalogue check uses PyYAML and jsonschema.

```sh
python3 -B checks/verify.py
python3 -B checks/check_statements.py
python3 -B checks/catalogue.py
python3 -B checks/package.py
```

[verify.py](../checks/verify.py) compares interval optimization with exhaustive noncrossing supports and checks the crossing criterion, constrained membership and unresolved candidates. It enumerates finite noise vectors and ranks with ties, checks numerical mixture tails and critical values, and compares summaries with [results.json](../checks/results.json). Its site examples exercise every permuted circular cut column on small leaf sets, compatible supports, binary pattern mixtures and adaptive pair constraints. The script evaluates the Gaussian power bounds without allocating a large network.

The [site calculations](../checks/sites.py) use rational mismatch proportions and pair loads. The [score calculations](../checks/statistic.py) accept exact rational scores for enumeration. Transcendental functions, critical values and illustrative numerical bounds use floating-point arithmetic. These diagnostics do not bound roundoff near a decision threshold.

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
