# GTRQuarnets

The project pins Lean and Mathlib in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). The library entry point is [GTRQuarnets.lean](GTRQuarnets.lean).

`GTRQuarnets.gtr_identification` compares two skeletons that generate the same finite population under their own common-generator GTR laws. The conclusion is an isomorphism of labeled leaf, bridge and cycle incidences. The predicate `View.directed` marks the hybrid sector only on cycles long enough to orient from four distinct sectors.

`GTRQuarnets.commuting_identification` works with edge-specific commuting channels. Each network has its own basis. `GTRQuarnets.rotation_tests` identifies the same observable tests in different joint pair eigenbases.

`GTRQuarnets.f81_collision` equates the theta and triangle conditional likelihoods for arbitrary functions at their ports. `GTRQuarnets.gtr_overlap` supplies a common generator and positive lengths.

The [model definitions](GTRQuarnets/Model.lean), [spectral definitions](GTRQuarnets/Profiles.lean) and [basic definitions](GTRQuarnets/Defs.lean) contain the statement vocabulary. [Challenge](palomar/GTRQuarnets/Challenge.lean) imports the definitions. [Solution](palomar/GTRQuarnets/Solution.lean) imports the library. The declarations to compare are listed in [comparator.json](palomar/GTRQuarnets/comparator.json).

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
python3 -B scripts/sync_targets.py --check
```

The [proof map](../docs/FORMALIZATION.md) specifies the assumptions on restrictions, stationary eigenbases and topology. See the [verification guide](../docs/VERIFICATION.md) for replay instructions.
