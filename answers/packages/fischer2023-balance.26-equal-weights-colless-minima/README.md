# Equal-weights Colless minima

The package answers fischer2023-balance.26. A rational-exact quadratic algorithm computes each minimum and multiplicity. Its permitted root splits characterize all minimizers and generate the corresponding unordered shapes. Sharp lower bounds identify unique minimizers and closed values in two infinite nonpower families.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Checks and attribution](docs/REPORT.md)
- [Algorithm and generator](checks/minima.py) and [verification](checks/verify.py)
- [Lean draft](lean/I2Min/Main.lean) and [Palomar metadata](lean/palomar/I2Min/formalization.yaml)

Run `python3 checks/verify.py`. The ten implementation proof holes are explicit and Lean compilation was deferred.
