# Palomar submission package

**Research status: Claimed.** Negative answer to the five-taxon rank characterization under the MSC, stationary JC69 and freely varying positive population-specific rates, including internal populations. The claim status is separate from the uncompiled formal-verification status. See [STATUS.md](STATUS.md).

The package follows the reference `fischer2025-perfect.3-fixing-taxon-extremum` layout and is prepared as an uncompiled proof draft. It has not been externally submitted.

| Entry | Value |
| --- | --- |
| Catalogue question | `svdquintets.1` |
| Repository project path | `svdquintets.1-ancestral-rate-obstruction/lean` |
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

The exact check uses only the Python standard library. The independent full labeled-coalescent audit additionally uses NumPy and SciPy. Official v0.4 metadata schema validation and rendered PDF inspection accompany the package. None of these checks is described as Lean kernel verification.

## Regenerating the sources

```sh
python3 lean/scripts/sync.py
```

Both independent submission modules import only Mathlib. Solution imports neither Challenge nor the proof library. Their definitions and theorem headers are identical, with all namespace and section context preserved. Challenge's proof holes are intentional; Solution and the library have none.

## Deferred formal checks

These commands are for the recipient. They have not been run in this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuintetRank/comparator.json
```

The Comparator requests NanoDa and permits only `propext`, `Quot.sound` and `Classical.choice`. It requires its usual runtime environment, including `bubblewrap` where applicable. The finite model-to-minor proof uses ordinary kernel-reducible rational arithmetic, without `native_decide`; its computational cost has not been measured by compilation.

## Archive

The final deterministic `submission.zip` and hash manifests are built after coordinating review. The archive builder can be rerun with:

```sh
python3 checks/package_submission.py
python3 checks/package_submission.py --check
```

Any subsequent source change requires rebuilding the archive.

## Scope

The exact counterexample changes one internal population rate under stationary JC69 and the MSC. It proves rank 16 for a genuine quintet split and supports the generic rooted-cherry classification through marginalization. It does not prove a false split has a lower population SVD score or establish algorithmic inconsistency. The full SVDquintets preprint was unavailable during the fresh source audit; its public abstract, catalogue question and the author's directly inspected earlier relaxed-clock model are identified explicitly.
