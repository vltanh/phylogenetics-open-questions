# Verification record

## Performed

- The research agent checked the tree-capacity proof, its indexing and the complete
  paper–Lean statement map. A separate root agent reviewed `Main.lean`, `Gap.lean`
  and `Sharp.lean`: the prefix injection, second-cherry obstruction, excluded-family
  injection and balanced-core deletion inverse were found mathematically aligned.
- Independent exact Python enumeration passed: 850 tree shapes with 1–12 taxa;
  341,446 directly enumerated integer labelings through nine taxa; 838 explicit
  missing-vector certificates; 1,094 tested insertion images; 35 sizes of the
  balanced-core sharp construction. Results are in `checks/results.json`.
- Static synchronization checks compare the independent Challenge definitions with
  `Defs.lean` byte-for-byte, compare all six Challenge/Solution theorem signatures,
  and reject proof admissions in the library and Solution.
- The paper PDF was built twice and rendered for visual review. No overfull box
  was reported by LaTeX; a bibliography line has an ordinary underfull line.
- Metadata is checked against the official v0.4 schema. Archive bytes and packaged
  source hashes are checked by `checks/package.py`.

## Not performed

Lean compilation, type elaboration, kernel checking, printed-axiom auditing,
Comparator, NanoDa, human specialist review and Palomar submission were not run.
Consequently, source proofs are **audited uncompiled drafts**, not machine-verified
proofs. The script `lean/scripts/Audit.lean` is supplied for later execution.

The published compact-history/capacity bijection and classical Catalan closed
form are explicitly identified background. No assumed theorem, axiom or hypothesis
encodes the new maximum or sharp gap.
