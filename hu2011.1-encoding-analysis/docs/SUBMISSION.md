# Palomar submission notes

- Project directory: `hu2011.1-encoding-analysis/lean`.
- Lean and Mathlib: `v4.37.0-rc1`, with the committed lockfile.
- Challenge: `palomar/AdjacencyRigidity/Challenge.lean`.
- Solution: `palomar/AdjacencyRigidity/Solution.lean`.
- Comparator: `palomar/AdjacencyRigidity/comparator.json` (13 targets).
- Metadata: `palomar/AdjacencyRigidity/formalization.yaml` (schema v0.4).
- Paper: `../docs/paper.pdf`, with its LaTeX source beside it.

The Challenge imports only Mathlib. Its complete definitions are copied from
`AdjacencyRigidity/Defs.lean`. The Solution imports the proof library and does
not import the Challenge. The synchronization script checks definitions and
statement signatures against their generated forms.

The package is prepared for submission as a reviewed proof draft. Before
representing it as mechanically verified, run the build, axiom audit, and
Comparator commands in the README and resolve any elaboration issues. No
submission or external acceptance has been performed.
