# Standalone source

[submission.zip](submission.zip) contains the Lean project, manuscript, Python sampler, and checks. The package pins Lean and Mathlib in `lean/lean-toolchain` and `lean/lake-manifest.json`. The paired declarations and metadata are in [lean/palomar/ComponentSampling](lean/palomar/ComponentSampling/).

```sh
python -B checks/verify.py
python -B checks/build_submission.py
sha256sum -c submission.zip.sha256
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ComponentSampling/comparator.json
```
