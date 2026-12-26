# Palomar submission package

**Partial result.** The exact continuous four-cycle profile assumes a prescribed cyclic order.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `answers/packages/snaq.8-certified-network-fit/lean`
- Challenge: `palomar/NetworkFit/Challenge.lean`
- Solution: `palomar/NetworkFit/Solution.lean`
- Comparator configuration: `palomar/NetworkFit/comparator.json`
- Registry metadata: `palomar/NetworkFit/formalization.yaml`
- Target namespace: `NetworkFitChallenge`.

The Challenge imports only Mathlib and copies the definitions. The Solution imports the proof
library and repeats every target header literally. The root namespace contains the same definitions
in both isolated builds. Deliberate placeholders occur only in the Challenge's target statements.

## Completed checks

```sh
python checks/verify.py
python checks/verify_cycles.py
python checks/audit_source.py
python lean/scripts/sync_palomar.py --check
```

These are rational execution and source/statement checks. The metadata conforms to the official
`formalization.yaml` v0.4 schema.

## Local verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_palomar.py --check
lake comparator --config=palomar/NetworkFit/comparator.json
```

The project uses `leanprover/lean4:v4.37.0-rc1` and pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Claim boundaries for submission

The mathematics is finite probability and positive CF-table likelihoods. It includes the iid
whole-locus projection, normalized three-category predictive mass, exact scalar tree-ray profile,
full specified-order four-cycle image/fibre and continuous likelihood supremum, global infimum
certificate, and nested model-size error bound. General coalescent graph construction, coupled
multi-quartet network optimization, gene-tree estimation error, and a historical reticulation-count
identifiability result are outside scope.

Cai–Ané's published solution to the original 2016 request and established universal/composite
inference are credited, as are Baños's four-cycle image and classical order-restricted multinomial
likelihood methods. The explicit network-CF application gives exact local profiles under the stated model assumptions.
