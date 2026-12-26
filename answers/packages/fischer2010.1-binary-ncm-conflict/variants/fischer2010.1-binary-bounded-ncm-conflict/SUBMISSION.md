# Palomar submission bundle

- Question: `fischer2010.1`.
- Project path: `fischer2010.1-binary-bounded-ncm-conflict/lean`.
- Challenge module: `BinaryNCM.Challenge`.
- Solution module: `BinaryNCM.Solution`.
- Configuration: `palomar/BinaryNCM/comparator.json`.
- Metadata: `palomar/BinaryNCM/formalization.yaml`.
- Target list: `palomar/BinaryNCM/targets.json` (16 statements).
- Paper: `../docs/paper.pdf`, source `../docs/paper.tex`.
- License: Apache-2.0, inherited from the repository.

The pinned Lean build, declaration axiom audit, independent exact checks, and Comparator replay of all 16 targets in Lean and Nanoda passed.

The three permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`. The independent Challenge has 16 intentional proof placeholders.

No Palomar registration or external submission has been made.
