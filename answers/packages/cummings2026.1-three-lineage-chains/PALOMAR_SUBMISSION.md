# Formalization coordinates

The [catalogue repository](https://github.com/vltanh/phylogenetics-open-questions) contains the project at `answers/packages/cummings2026.1-three-lineage-chains/lean`. In this package the project root is [lean/](lean/).

| Item | Path relative to the project root |
| --- | --- |
| Challenge | [palomar/TwoCycleChains/Challenge.lean](lean/palomar/TwoCycleChains/Challenge.lean) |
| Solution | [palomar/TwoCycleChains/Solution.lean](lean/palomar/TwoCycleChains/Solution.lean) |
| Comparator | [palomar/TwoCycleChains/comparator.json](lean/palomar/TwoCycleChains/comparator.json) |
| Metadata | [formalization.yaml](lean/formalization.yaml) |
| Toolchain and dependencies | [lean-toolchain](lean/lean-toolchain), [lakefile.toml](lean/lakefile.toml), [lake-manifest.json](lean/lake-manifest.json) |

`TwoCycleChains.Challenge` imports the definition modules `MimicDefs` and `ContextDefs`, including their shared dependencies. It contains the intentionally admitted theorem statements. `TwoCycleChains.Solution` imports the proof library. Its targets use the same names and signatures in `TwoCycleChainsChallenge`. The [proof map](docs/FORMALIZATION.md) links each statement to its implementation. See the [verification record](VERIFICATION.md) for local checks.
