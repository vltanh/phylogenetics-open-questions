# Verification record

## Performed

- Read the original Francis--Moulton accepted manuscript and distinguished its embedded X-trees (degree-two vertices retained) from suppressed displayed topologies.
- Checked the relationship to the established full-rank, distinct-emission HMM identification theorem of Alexandrovich, Holzmann and Leister (2016).
- Independently reviewed the finite-dimensional spanning argument, reversible-word identities, transfer of coordinate indicators, hidden-state count recovery and transition-pairing step.
- Inspected relevant linear-algebra, finite-sum and Kronecker API declarations in Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Ran `checks/verify.py`: independent exact rational examples; direct hidden-path versus forward probabilities; observable bilinear identities; independent-switch inverse and singularity cases; full word-vector ranks even with linearly dependent emissions; fresh-coordinate averaging; binary fibre examples; no-hole and shared-definition checks.
- Compared each exported Challenge statement with its Solution counterpart and manuscript mapping.
- Ran the pinned Lean build and audited 218 project declarations. The proof
  dependencies were limited to `propext`, `Quot.sound`, and `Classical.choice`.
- Replayed all 12 Palomar Comparator targets from the Challenge and Solution
  exports. The Lean and NanoDa kernels both accepted the Solution.

## Scope boundaries

The formalized theorem concerns actual finite HMM word probabilities. The phylogenetic consequence invokes separately published tree-emission and graph reconstruction facts, with a fixed known mutation parameter and the source's embedded-tree convention. These are explicitly external to Lean. Individual rate assignment to named reticulations, the full phylogenetic half-rate locus, sampling guarantees and an explicit finite-block bound are left open.

## Integration review

The coordinating agent checked the mathematical scope and source correspondence,
validated metadata against the official v0.4 schema, and checked written
Challenge/Solution signature identity and definition independence. The manuscript
PDF was rendered and visually reviewed. The archive is generated with a static
source report and per-file SHA-256 manifest. Archive byte identity is checked.
