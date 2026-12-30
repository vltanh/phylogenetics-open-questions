# Verification

Run the following in the package directory. The [Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json) and [Julia environment](checks/julia/Manifest.toml) specify the dependencies. The metadata check uses PyYAML and jsonschema. The graph checks use the Python standard library.

```sh
python -B checks/build_archive.py --check
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=checks/julia checks/pinned_snaq.jl --timing
```

The [audit](lean/scripts/Audit.lean) imports the proof bodies and calls `collectAxioms` across the library and Solution. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Only the benchmark Challenge contains proof holes. The [route checker](checks/check_routes.py) compares the direct references in each numbered proof with the declarations used in Lean. The [Comparator driver](checks/comparator.py) exports Challenge and Solution separately and runs the Lean kernel, NanoDa and verified Con-Ron. It requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned Lean environment. The [metadata check](checks/catalogue.py) includes `sync_palomar.py --check`.

The [graph oracle](checks/verify.py) independently roots each candidate by orienting the forest of unmarked edges and checking the temporal quotient. Its test cases include triangles, adjacent cycles, random cacti and malformed networks. The [Julia checks](checks/pinned_snaq.jl) compare expected quartet rows with explicit route enumeration, including nested hybridizations, small cycles and boundary probabilities. They exercise SNaQ proposal generation, branch optimization, exhaustive grids, outgroup constraints and serialization. The stock optimizer starts at zero on the synthetic five-cycle and can return positive incoming lengths. The constrained callback inspects the installed branch values during each fit.

Use Julia 1.11.7 for the pinned stochastic move sequence. The optional `--timing` flag compares warm fixed-topology fits using the same optimizer settings on the restricted and free models. It excludes compilation and proposal generation. The timing is hardware-dependent and has no pass threshold. The [paper](docs/paper.pdf) explains the score and its domain. Rebuild it with `tectonic docs/paper.tex`.
