# Palomar review package

Result status: **Partial** for the original question; claimed complete-profile kernel theorem. Formal source status: **source-reviewed and uncompiled**.

- Lean project: `lean/`.
- Challenge: `lean/palomar/MdcKernel/Challenge.lean`.
- Solution: `lean/palomar/MdcKernel/Solution.lean`.
- Comparator: `lean/palomar/MdcKernel/comparator.json`.
- Metadata: `lean/palomar/MdcKernel/formalization.yaml`.
- Paper: `docs/paper.pdf`, with TeX source.
- Exact paper/source scope: `docs/COVERAGE.md`.

The source archive contains the complete standalone project and manuscript, pinned dependencies, literal checker, provenance and license. It is prepared for submission validation and human review. Nothing has been submitted to Palomar.

A recipient wishing to perform machine validation should first install the pinned Lean toolchain, fetch the exact manifest dependencies, run `lake build`, inspect the source and compiled axiom inventory, and then run the supplied strict Comparator/NanoDa configuration. None of those Lean validation steps has been executed for this draft. Do not change permitted axioms or weaken definition comparisons to obtain acceptance.

The only allowed background axioms in the intended run are `propext`, `Classical.choice`, and `Quot.sound`. Challenge holes are intentional specification obligations; they are absent from the implementation and Solution. The published Pareto theorem and consensus graph/assembly background are mathematical interpretation boundaries, not hidden assumed declarations.
