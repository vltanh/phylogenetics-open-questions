# Reproduction

Use Python with PyYAML and jsonschema for the metadata checks. Run from the package directory.

```sh
python3 checks/verify.py
python3 checks/prior_verify.py
python3 checks/independent_review.py --compact
python3 checks/verify_package.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CompleteHistory/comparator.json
```

The [numerical results](../checks/verification-results.json) include decimal diagnostics and exact checks. See the [formal coverage](../COVERAGE.md) for the proved inequalities.
