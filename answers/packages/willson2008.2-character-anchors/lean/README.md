# CharacterAnchors

See the [paper](../docs/paper.pdf) for the recognition criteria and [proof map](../docs/FORMALIZATION.md) for their mathematical scope. The [toolchain](lean-toolchain) and [Mathlib dependency](lakefile.toml) are pinned.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

[Challenge](palomar/CharacterAnchors/Challenge.lean) imports shared definitions through [SearchDefs](CharacterAnchors/SearchDefs.lean) and states the comparison targets using `sorry`. [Solution](palomar/CharacterAnchors/Solution.lean) imports the proof library and supplies proofs under the same fully qualified names. The interfaces compile separately. Run `lake build CharacterAnchors CharacterAnchors.Solution` for the proof side alone.

[Audit.lean](scripts/Audit.lean) imports the entire library and Solution, including private declarations. It runs `collectAxioms` on each declaration and permits only `propext`, `Quot.sound` and `Classical.choice`. It checks the required modules and declarations and writes extracted proof dependencies to `.lake/route_deps.tsv`.

The [signature checker](scripts/sync_targets.py) verifies the [target list](scripts/targets.json), library theorem names and types, interface text, [Comparator configuration](palomar/CharacterAnchors/comparator.json) and audit coverage. The [metadata checker](scripts/update_metadata.py) needs PyYAML. The [verification guide](../VERIFICATION.md) describes the manuscript checks and Comparator replay.
