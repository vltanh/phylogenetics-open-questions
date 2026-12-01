# Palomar submission notes

- Repository project directory: `drafts/hu2011.1-encoding-analysis/lean`.
- Lean and Mathlib: `v4.37.0-rc1`, with the committed lockfile.
- Challenge: `palomar/AdjacencyRigidity/Challenge.lean`.
- Solution: `palomar/AdjacencyRigidity/Solution.lean`.
- Comparator: `palomar/AdjacencyRigidity/comparator.json` (14 targets).
- Metadata: `palomar/AdjacencyRigidity/formalization.yaml` (schema v0.4).
- Paper: `../docs/paper.pdf`, with its LaTeX source beside it.

The Challenge imports only Mathlib. Its complete definitions are copied from
`AdjacencyRigidity/Defs.lean`. The Solution imports the proof library and does
not import the Challenge. The synchronization script checks definitions and
statement signatures against their generated forms.

All 14 targets passed the pinned build, axiom audits, and independent Comparator
with Lean’s default kernel. The shipped configuration also enables NanoDa.
The reproduction commands are in the package README.
