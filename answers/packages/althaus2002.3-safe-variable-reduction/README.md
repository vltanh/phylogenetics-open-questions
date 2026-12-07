# Safe variable reduction for gapped-trace alignment

The manuscript addresses `althaus2002.3` with exact forced-variable pair bounds, a shared-cut bound for arbitrary gap costs, and an LP certificate that accounts for omitted variables and constraints. A retained feasible incumbent and a valid conditional upper bound allow permanent fixing without losing a strict improvement. Runtime on the larger BAliBASE reference sets remains unmeasured.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean correspondence and credits](docs/CREDITS.md)
- [Lean library](lean/SafeTrace/Main.lean) and [Comparator configuration](lean/palomar/SafeTrace/comparator.json)
- [Standalone Palomar source archive](submission/althaus2002.3-palomar.zip) and [checksum](submission/archive.sha256)

Run the exact checks and rebuild the Lean project from its own directory.

```sh
python checks/verify.py
python checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
