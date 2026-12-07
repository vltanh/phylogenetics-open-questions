# Exact finite-sample likelihood tests for Yang’s clock triple

The tests use the full branch-length-profiled binary clock likelihood
for a fixed labeled triple and independent identically distributed
sites. A named cherry includes its unresolved boundary. Conditional on
the number of nonconstant sites, the star has uniform cherry labels
and is least favorable for the named-cherry likelihood-ratio tail.
The resulting confidence set controls false resolution and is
consistent at every identifiable resolved grouped law.
[Yang, §2 and §4](https://doi.org/10.1098/rspb.2000.0974)

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Exact test and scan](checks/exact_topology.py), [independent checks](checks/verify.py) and [replay](checks/results.json).
- [Lean chart and calibration](lean/YangExactTriples/Main.lean) and
  [finite word coupling](lean/YangExactTriples/Coupling.lean).
- [Standalone source](palomar-source.zip) and [checksum](palomar-source.zip.sha256).

Run the following from this package directory.

```sh
python3 checks/exact_topology.py 762 54 41 38
python3 -B checks/verify.py
sha256sum -c palomar-source.zip.sha256
```

For the counts in Yang’s Table 1, the p-values are about (0.14230) for
the star, (1) for cherry 12, and (0.09055) for cherries 23 and 31. The
confidence set at the 5% level retains all labels.

Lean verifies the probability chart, factorization of the conditional
multinomial law, finite star calibration, and stochastic tail ordering
and named-cherry level given monotone profile values. Lean derives that
monotonicity from the likelihood-maximization characterization. The
closed profile formulas, faster row count, and limiting consistency
argument are manuscript results.
