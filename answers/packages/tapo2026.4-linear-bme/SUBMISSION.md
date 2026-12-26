# Standalone source

[submission.zip](submission.zip) contains the manuscript, Python implementation and checks, and the pinned Lean project. The paired statements, Comparator configuration and v0.4 metadata are in [lean/palomar/LinearBME](lean/palomar/LinearBME/).

```sh
python -B checks/verify.py
python -B checks/build_submission.py
sha256sum -c submission.zip.sha256
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/LinearBME/comparator.json
```
