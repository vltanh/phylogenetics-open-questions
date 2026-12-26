# Proof interfaces and distribution

The Lean project is in [lean](lean/). The [Challenge](lean/palomar/GuideDegradation/Challenge.lean) imports shared definitions and states the comparison targets with proof placeholders. The [Solution](lean/palomar/GuideDegradation/Solution.lean) imports the proof library independently. The [configuration](lean/palomar/GuideDegradation/comparator.json), [statement map](lean/palomar/GuideDegradation/statement-map.json) and [metadata](lean/palomar/GuideDegradation/formalization.yaml) identify the target declarations.

The [archive](submission.zip) contains the manuscript, graph checker, pinned project and source manifest under `smirnov2020.2-guide-degradation/`. Lake obtains dependencies from the revisions recorded in the manifest in `lean/`. See the [verification commands](VERIFICATION.md) for the archive and kernel checks.
