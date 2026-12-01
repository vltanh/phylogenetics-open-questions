# Palomar submission package

**Research status: Claimed.** Negative answer to the five-taxon rank characterization under the MSC, stationary JC69 and freely varying positive population-specific rates, including internal populations. See [STATUS.md](STATUS.md).

The package follows the reference `fischer2025-perfect.3-fixing-taxon-extremum` layout. The pinned library and independent Solution build locally. External Palomar submission is pending.

| Entry | Value |
| --- | --- |
| Catalogue question | `svdquintets.1` |
| Repository project path | `drafts/svdquintets.1-ancestral-rate-obstruction/lean` |
| Challenge module | `QuintetRank.Challenge` |
| Solution module | `QuintetRank.Solution` |
| Namespace | `QuintetRankChallenge` |
| Comparator configuration, relative to project | `palomar/QuintetRank/comparator.json` |
| Registry metadata, relative to project | `palomar/QuintetRank/formalization.yaml` |
| Lean version | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| License | Apache-2.0 |

The generated [`targets.json`](lean/scripts/targets.json) is the authoritative target list. [`PROOF_MAP.md`](docs/PROOF_MAP.md) records statement alignment and the explicit boundary between the finite formal calculation and external model, graph and analytic background.

## Completed checks

```sh
python3 checks/verify.py
python3 checks/independent_labelled_coalescent.py
python3 lean/scripts/sync.py --check
```

The exact check uses only the Python standard library. The independent full labeled-coalescent audit additionally uses NumPy and SciPy. Official v0.4 metadata schema validation and rendered PDF inspection accompany the package.

## Regenerating the sources

```sh
python3 lean/scripts/sync.py
```

Both independent submission modules import only Mathlib. Solution imports neither Challenge nor the proof library. Their definitions and theorem headers are identical, with all namespace and section context preserved. Challenge's proof holes are intentional; Solution and the library have none.

## Lean verification

Run the pinned build and library axiom inventory from the package directory.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

All 32 targets passed local Comparator replay with the Lean kernel and NanoDa disabled. The finite model-to-minor proof uses ordinary kernel reduction of exact rational arithmetic. The Comparator permits `propext`, `Quot.sound` and `Classical.choice`. Its shipped configuration requests NanoDa.

```sh
lake comparator --config=palomar/QuintetRank/comparator.json
```

## Archive

These commands regenerate and verify the deterministic `submission.zip` and hash manifests.

```sh
python3 checks/package_submission.py
python3 checks/package_submission.py --check
```

Any subsequent source change requires rebuilding the archive.

## Scope

The exact counterexample changes one internal population rate under stationary JC69 and the MSC. It proves rank 16 for a genuine quintet split and supports the generic rooted-cherry classification through marginalization. It does not prove a false split has a lower population SVD score or establish algorithmic inconsistency. The full SVDquintets preprint was unavailable during the fresh source audit; its public abstract, catalogue question and the author's directly inspected earlier relaxed-clock model are identified explicitly.
