# Verification guide

Use Python 3.10 or later with assertions enabled. The numerical, rational and enumeration checks use the standard library. The metadata checks use PyYAML and jsonschema.

```sh
python3 -B code/check.py
python3 -B checks/verify.py
python3 -B checks/catalogue.py
python3 -B checks/package.py
```

[check.py](../code/check.py) enumerates circular basis columns, weighted contrast identities, rank permutations and the rounding probabilities. It exercises the Gaussian distance input and empty clipping. [verify.py](../checks/verify.py) checks block boundaries and incomplete groups, direct recomputation of studentized scores, disjoint discrete product laws, power bounds, tie inversion, endpoint enclosures and the circular distance interfaces. The Gaussian examples include singular covariance, unequal variances, unequal precisions and zero true weights. Randomized illustrations use seeded streams and tolerances.

The site code compares the central window to rational ranks by integer powers. It reads additional random bits when a threshold remains unresolved. The mathematical law assumes independent fair bits. Termination holds almost surely at any fixed rational candidate. Seeded pseudorandom streams support reproducible examples. Gaussian calculations use floating-point arithmetic. No test of a finite stream or numerical tolerance certifies the probability law.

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

The [audit](../lean/scripts/Audit.lean) examines every declaration in the library and Solution, including private helpers. It permits only propositional extensionality, classical choice and quotient soundness. The deliberate holes in Challenge state the independent targets. The audit writes the direct dependencies in `lean/.lake/route_deps.tsv`. The extraction in [paper_routes.tsv](paper_routes.tsv) lists named statements cited in manuscript proofs. The [declaration table](theorem-map.tsv) links them to library names.

[Comparator](../checks/comparator.py) exports Challenge and Solution separately with the pinned toolchain and requests the Lean kernel, NanoDa and verified Con-Ron. Build the paper with a TeX engine supporting the packages in [paper.tex](paper.tex). The package checks expect the resulting PDF at `docs/paper.pdf`.
