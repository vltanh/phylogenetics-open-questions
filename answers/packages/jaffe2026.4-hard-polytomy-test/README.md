# A test for a hard trifurcation in BHV treespace

In Jaffe's finite-first-moment model, binary Fréchet-mean laws are arbitrarily close in total variation to any specified hard-trifurcation law. Uniformly level-controlled tests therefore have power at most their size on that model. A known common radius bound allows an anytime test with data-dependent face selection and stopping. Strictly negative folded drifts give quantitative power.

[Manuscript](docs/paper.pdf) · [Review and Lean coverage](docs/REPORT.md)

The Python prototype takes clade-length maps and an externally certified empirical BHV mean with a distance error bound. It computes exact cumulative fold scores and evaluates the significance formula using floating point. Use `evaluate_log` to retain very small significance values in log space.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Comparator configuration](lean/palomar/HardPolytomy/comparator.json) · [Palomar metadata](lean/palomar/HardPolytomy/formalization.yaml) · [Standalone source archive](palomar-source.zip) · [SHA-256](palomar-source.sha256)
