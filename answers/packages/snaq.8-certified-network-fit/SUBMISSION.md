# Reproducing the verification

Run in the package root with Python 3.10 or later, PyYAML, jsonschema and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
python3 -B checks/audit_source.py
python3 -B checks/verify.py
python3 -B checks/verify_cycles.py
python3 -B checks/verify_grid.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
```

The [source check](checks/audit_source.py) regenerates the expected interfaces in memory. The [audit](lean/scripts/Audit.lean) checks declarations from the proof libraries and Solution, allows only the standard axioms and exports the dependencies between numbered results. The [Comparator driver](checks/comparator.py) uses local exports for Lean, NanoDa and verified con-ron. It requires the matching Lean export and Comparator executables.

The [Challenge](lean/palomar/NetworkFit/Challenge.lean) imports the shared definitions. Its target placeholders are confined to the statement interface. The [Solution](lean/palomar/NetworkFit/Solution.lean) applies library theorems under the [Comparator configuration](lean/palomar/NetworkFit/comparator.json). The [formalization record](lean/palomar/NetworkFit/formalization.yaml) maps those statements to the paper.

The [source archive](palomar-source.zip) contains the standalone project, local likelihood modules, manuscript, examples and checks. Run `python3 -B checks/build_archive.py` to regenerate it. The manuscript builds with `tectonic docs/paper.tex`.
