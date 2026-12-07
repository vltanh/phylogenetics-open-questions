# Verification

The Python checker uses the metric cone over the four-leaf clade-compatibility link to evaluate directional derivatives, product-book loss, finite-time counterexample bounds and rate constants. Run it from the package root and compare the output with [results.json](checks/results.json).

```sh
python -B checks/verify.py
python -B checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The Lean model proves fold algebra, the consequences of the given normal derivative and convex ray bound, localization event comparisons, exponential-tail calculations and witness inequalities. The manuscript supplies the BHV geometry, first-moment convergence, concentration and statistical transfer. See the [statement alignment](lean/palomar/BHVLastPassage/formalization.yaml).

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BHVLastPassage/comparator.json
```
