# Palomar submission package

**Partial result.** The paper gives a lower bound and a test for attainment. For rejected pairs, finding a shortest path remains open.

## Lean project

```text
gavryushkin2016.4-apartment-geodesics/lean
```

`palomar/ApartmentGeodesics/Challenge.lean` and `Solution.lean` each import only Mathlib. The Solution replays the proofs independently of the library.

`formalization.yaml` records the result in the v0.4 schema. `targets.json` lists the synchronized statements. [PROOF_MAP.md](PROOF_MAP.md) identifies the geometric hypotheses supplied by the manuscript.

## Local verification

```sh
python3 lean/scripts/sync_formal.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ApartmentGeodesics/comparator.json
```

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
