# Sparse WITCH-NG consensus with exact dense traceback ties

[Question](../../../questions/witch-ng.1.json) · [Paper](docs/paper.pdf) · [Proof map](THEOREM_MAP.md) · [Integration](implementation/INTEGRATION.md)

A sparse matcher preserves the WITCH-NG traceback, including ties. With linear input enumeration it takes $O(r\log(r+1)+r\log(b+1)+n)$ operations and $O(r+b+n)$ space for $r$ supplied cells, $b$ active columns and query length $n$. On generated fragments of backbone width 960, the median paired speedup was 64.01 times for matching and 1.114 times for the full add command. All recorded alignments match the upstream control byte for byte.

Liu and Warnow ask for a faster consensus dynamic program. The integrated Rust matcher replaces the dense grid with sparse chaining and reproduces the complete assignment under identical aggregated weights and rounding. The end-to-end benchmark includes model training and search. With many profiles the overall speedup can be negligible. Performance depends on support density, hardware and workload.

## Proofs and checks

Lean verifies exact rational scores and traceback, the support bound under per-alignment cardinality limits, and equivalence to the numeric dense walk for arbitrary deterministic rational extensions with a zero stop. Monotone extensions give a greatest folded score. A uniform error at evaluated cells bounds the loss against exact weights. The binary64 interpretation, array operations, complexity and pipeline measurements are outside Lean.

Run the following from the package root with Python 3.11 or later, PyYAML and the pinned Lean toolchain. Supply the v0.4 schema path as an optional argument to `audit_package.py` for validation via jsonschema.

```sh
python3 checks/verify.py
python3 checks/independent_selector_check.py
python3 implementation/sparse_consensus.py implementation/example.json
python3 implementation/report.py
python3 checks/audit_package.py
python3 checks/build_package.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

[Review](REVIEW.md) · [Source comparison](SOURCE_AUDIT.md) · [Local verification](SUBMISSION.md) · [Source archive](palomar-submission.zip) · [Manifest](MANIFEST.sha256)
