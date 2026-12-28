# Verification

Run the checks from this directory with Python, PyYAML, jsonschema and the pinned Lean toolchain. The [manifest](lean/lake-manifest.json) specifies the dependency revisions.

```sh
python3 checks/verify_package.py
python3 checks/verify.py
python3 checks/birth_death.py
python3 checks/counterexample.py
python3 checks/coverage.py
(cd lean && lake build)
python3 checks/comparator.py
```

[Static checks](checks/audit.py) compare theorem signatures and declaration names across the library, wrappers, metadata and paper map. Only the Challenge has proof placeholders. The [Lean audit](lean/scripts/Audit.lean) inspects public, private and generated declarations including Solution and allows `propext`, `Classical.choice` and `Quot.sound`. Comparator runs the Lean kernel, NanoDa and verified con-ron on local exports.

The finite checks use direct profile comparisons, pruning and exact probabilities. The [coverage checker](checks/coverage.py) computes marked clade probabilities through a backward pair-merger recursion and checks the defect, visibility and score bounds at explicit parameter values. The [rate checker](checks/birth_death.py) uses floating point for the numerical examples. The strict rate condition in the [paper](docs/paper.pdf) uses real arithmetic.

See the [proof map](docs/AUDIT.md) for the stochastic assumptions. Dated review records, source comparisons and integration logs in `checks/` describe the revisions identified there.
