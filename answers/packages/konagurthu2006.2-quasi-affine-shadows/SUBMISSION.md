# Standalone Palomar source

The [source archive](submission/konagurthu2006.2-quasi-affine-shadows-palomar.zip)
contains the manuscript, exact synthetic checks and Lean project.
The project locks Lean and Mathlib in `lean/`. The statement
interfaces, solution, Comparator and registry metadata are under
`lean/palomar/QuasiShadows/`.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
python -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The archive has a sibling `SHA256SUMS` file.
