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

The source package is complete for submission preparation. It is a **source-reviewed, uncompiled draft**, as requested. Independent rational checks and textual definition/statement correspondence checks passed. Lean compilation, strict axiom-dependency auditing, and Palomar's independent Comparator/NanoDa replay remain outstanding. Those gates must not be represented as passed.

Run the checks listed in the README in a supported environment before representing the package as kernel-verified. Keep the comparator's permitted-axiom list and NanoDa setting unchanged. The deliberate `sorry` statements occur only in the independent Challenge; they are not solutions.

No Palomar registration or external submission has been made.
