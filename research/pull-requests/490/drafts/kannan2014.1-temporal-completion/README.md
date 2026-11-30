# Temporal tree-child network completion

**Status: Claimed (mathematical proof; literature-derived; Lean draft not compiled).** Primary catalogue question: kannan2014.1, 2014. The companion kannan2014.2 is an immediate corollary (not a second research package). This PR does not claim novelty for the established event framework.

For any binary temporal tree-child network with n labelled leaves and r reticulations, exactly k more reticulations can be added iff 0 ≤ k ≤ n−2−r. Thus the maximum is n−2−r, and an addition-maximal network has n−2 reticulations. Each step preserves the original network after deleting the new arc and suppressing its two subdivision vertices. A compact completion is linear time.

## Contents
- docs/paper.tex — full proof, source definition and literature, graph/event translation, algorithm.
- lean/TemporalCompletion/Defs.lean and Main.lean — core event-coordinate definitions and proof draft.
- lean/palomar/TemporalCompletion/Challenge.lean, Solution.lean, comparator.json, formalization.yaml — Palomar-style submission.
- checks/verify.py — independent finite graph and local suppression checks.
- LITERATURE.md — repository and literature audit.

## Proof alignment
The event-balance, legal-move, chain-count, exact iff, global bound and existence of saturation theorems in Main.lean use precisely the induction in the manuscript. The graph/event correspondence, local graph isomorphism, arbitrary specified subset strengthening and complexity analysis are proved in the manuscript only. Lean is source-reviewed but not compiled, per request; no kernel verification or Palomar acceptance is claimed. Challenge placeholders are intentional; neither Defs nor Main nor Solution has sorry. The paper is supplied as LaTeX source, not a compiled PDF.

## Reproduction
From this directory: python3 checks/verify.py.
From lean/: lake update; lake build. The toolchain matches the Fischer–Pott reference layout.
Run the comparator according to the local Palomar installation using lean/palomar/TemporalCompletion/comparator.json. The package is a submission draft pending actual build/comparator validation.
