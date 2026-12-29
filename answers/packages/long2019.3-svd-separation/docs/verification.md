# Verification record

**Verified source snapshot:** `1f3d2b03a49f146fd84b3de9ff14939748ce4377`.

[GitHub Actions run 46271851153, job 141374298273](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271851153/job/141374298273)
completed successfully on 2026-11-29 with Lean and Mathlib pinned to `v4.37.0-rc1`.

| Check | Result |
| --- | --- |
| `lake build` | Passed; all implementation, Challenge, and Solution modules built |
| `lake env lean scripts/Audit.lean` | All 17 submission declarations use only `propext`, `Classical.choice`, and `Quot.sound` |
| `python3 scripts/sync_challenge.py --check` | Challenge definitions and theorem headers exactly match the implementation |
| `python3 checks/verify.py` from the question root | Exact rational normalization, support, marginals, ranks, distances, JC witness, and empirical recoding checks passed |
| Palomar Comparator | All 17 obligations matched the independently loaded Challenge |
| NanoDa | Accepted the exported solution |
| Lean default kernel | Accepted the exported solution |

The Comparator concluded: “Your solution is okay!” Its configuration permits only
the three standard axioms listed above. Intentional `sorry` placeholders occur in
the statement-only Challenge; the implementation and Solution contain none.

The checked code and build configuration are identified byte for byte in
[`checks/verified-sources.sha256`](../checks/verified-sources.sha256). From the
question directory, verify those hashes with:

```sh
sha256sum -c checks/verified-sources.sha256
```

The proof sources were unchanged after that successful run. Subsequent changes
update verification metadata and documentation, rebuild the PDF, and assemble the
standalone submission archive. The archive's `SHA256SUMS` covers every included file.

## Scope

The verified theorems concern finite tensors, actual matrix rank, complete
rank-constrained Frobenius-distance sets, empirical counts, finite Gram
factorizations, and the explicit JC clock-star witness. The manuscript marks
continuous-time coalescent model translations and the Eckart–Young theorem as
external background. It does not claim a quantitative wrong-split separation
theorem for the multispecies coalescent. Research status remains **Partial**.
