# Reticulation costs for required and forbidden LCA comparisons

The [paper](docs/paper.pdf) addresses the structural question of Patricia A. Ebert and Marc Hellmuth. The [proof map](docs/FORMALIZATION.md) specifies the statements checked in Lean and the deductions in the manuscript.

The standalone archive contains the manuscript in `OrdinalLCA/docs` and the Lake project in `OrdinalLCA/lean`. The Comparator configuration is `lean/palomar/OrdinalLCA/comparator.json` relative to the package root. The full archive includes the [examples](README.md) and independent Python checks.

```sh
sha256sum -c submission.zip.sha256
python3 -B checks/sync_palomar.py --check
python3 -B checks/verify.py
python3 -B checks/general.py
(cd lean && lake build)
python3 -B checks/comparator.py lean
```
