# Palomar submission package

**Status: Partial; complete proof source draft, not compiled.** No external submission has occurred.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Branch: `research/snaq8-certified-network-fit-20261129`
- Revision: use the exact final commit of this PR (`git rev-parse HEAD` after checkout).
- Project path: `snaq.8-certified-network-fit/lean`
- Challenge: `palomar/NetworkFit/Challenge.lean`
- Solution: `palomar/NetworkFit/Solution.lean`
- Comparator configuration: `palomar/NetworkFit/comparator.json`
- Registry metadata: `palomar/NetworkFit/formalization.yaml`
- Target namespace: `NetworkFitChallenge`; **36 target declarations**.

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
`formalization.yaml` v0.4 schema. Successful elaboration and axiom closure are not inferred from them.

## Verification commands prepared for replay

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_palomar.py --check
lake env lake comparator --config=palomar/NetworkFit/comparator.json
```

These Lean/Comparator/NanoDa commands **have not been executed**. The pinned toolchain is
`leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned by the manifest to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator requires its usual runtime support.
The allowed axioms are the standard `propext`, `Quot.sound`, and `Classical.choice`; the prepared
runtime audit must confirm the actual dependencies before a machine-verification claim.

## Claim boundaries for submission

The mathematics is finite probability and positive CF-table likelihoods. It includes the iid
whole-locus projection, normalized three-category predictive mass, exact scalar tree-ray profile,
full specified-order four-cycle image/fibre and continuous likelihood supremum, global infimum
certificate, and nested model-size error bound. General coalescent graph construction, coupled
multi-quartet network optimization, gene-tree estimation error, and a historical reticulation-count
identifiability result are outside scope.

Cai–Ané's published solution to the original 2016 request and established universal/composite
inference are credited, as are Baños's four-cycle image and classical order-restricted multinomial
likelihood methods. Submission should describe a concrete application and formal proof draft with
complete local four-cycle profiling and a partial global computational scope, not a first solution
of network goodness of fit or a new general statistical principle.
