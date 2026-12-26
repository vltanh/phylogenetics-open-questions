# Palomar preparation

The project root is `garba2021.6-projected-means/lean`.

| Item | Path relative to project root |
|---|---|
| Challenge | `palomar/ProjectedMeans/Challenge.lean` |
| Solution | `palomar/ProjectedMeans/Solution.lean` |
| Comparator configuration | `palomar/ProjectedMeans/comparator.json` |
| Registry metadata | `palomar/ProjectedMeans/formalization.yaml` |
| Standard library entry | `ProjectedMeans/Main.lean` |
| Prepared axiom audit | `scripts/Audit.lean` |

The Challenge deliberately contains 32 theorem placeholders, with independent definitions copied from `ProjectedMeans/Defs.lean`. The Solution imports the ordinary proof library, never the Challenge. The package follows the requested Fischer reference layout and is prepared for submission; no upload or acceptance is claimed.

## Verification already performed

From the question directory:

```sh
python3 checks/source_audit.py
python3 checks/verify.py
```

The metadata was validated against the official `v0.4.schema.json` from `mathlib-initiative/formalization.yaml`.

## Remaining machine checks

The user requested an uncompiled draft. These commands are supplied for a future verification run, and **were not executed** during this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ProjectedMeans/comparator.json
```

The Comparator configuration permits only `propext`, `Quot.sound`, and `Classical.choice`, and requests NanoDa. This is a configuration, not a statement about an executed axiom extraction. Any elaboration issue must be repaired before claiming kernel verification or submitting as a machine-verified proof.

## Formal scope to preserve in a submission

The main targets prove the paper's invariant-spectral theorem with `CompatibleScore` explicit. The concrete AIRM meaning uses standard geometric facts explained and proved at paper level in Section 4. Projection existence and the all-taxon application likewise use clearly identified geometric inputs. Do not describe this package as a full formalization of the SPD manifold or erase these interfaces from the submitted scope.

The directory is **Partial** for the broad original question. Its concrete mathematical result is a family of nonunique projected means; no intrinsic geodesic nonuniqueness is claimed.

## Archive

After the final paper PDF is available, run `python3 checks/make_submission.py`. It creates `submission.zip` deterministically from the paper, Lean source, metadata, checks and review notes, and writes `submission.sha256`. The archive excludes itself, its hash file, caches and temporary LaTeX files. Rebuilding it after any source edit is required.
