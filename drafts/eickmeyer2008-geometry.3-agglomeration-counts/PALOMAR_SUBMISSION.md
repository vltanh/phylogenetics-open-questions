# Palomar submission package

**Mathematical status:** Partial catalogue resolution; claimed NJ application of published counting results. **Formal status:** source-reviewed Lean draft, uncompiled. No external submission has been made.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`:

| Item | Location |
|---|---|
| Manuscript | `docs/paper.pdf`, `docs/paper.tex` |
| Lean project | `lean/` |
| Independent challenge | `lean/palomar/NJConeCounts/Challenge.lean` |
| Matching solution | `lean/palomar/NJConeCounts/Solution.lean` |
| Comparator configuration | `lean/palomar/NJConeCounts/comparator.json` |
| Metadata v0.4 | `lean/palomar/NJConeCounts/formalization.yaml` |
| Axiom audit | `lean/scripts/Audit.lean` |
| Source and scope audit | `checks/source_audit.py`, `docs/VERIFICATION.md` |
| Reproducible bundle | `palomar-submission.zip` |

The Challenge imports only Mathlib and copies the paper's definitions under their original namespace. It contains 27 deliberate theorem placeholders. The Solution does not import the Challenge; it imports `NJConeCounts.Main` and restates exactly the same target signatures with proofs. There are no unresolved proof holes or custom axioms in the library or Solution. This source-level statement is not a kernel-verification result.

The project pins Lean and Mathlib `v4.37.0-rc1`, with the reference layout's locked Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The configured permitted axioms are only `propext`, `Classical.choice`, and `Quot.sound`. NanoDa is enabled in Comparator configuration. Neither Comparator nor NanoDa has been run.

## Prepared verification commands

The following commands are for a future environment with the pinned Lean dependencies available. They have **not** been run here:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Run a compatible Lean Comparator using `palomar/NJConeCounts/comparator.json`; the tool's invocation depends on the installed Comparator version. Do not mark Comparator or NanoDa as passed until their actual reports are available. The independent Challenge is intended for separate loading, not simultaneous importing with its definitions in the Solution.

Source and finite checks, which were run, are reproduced from the package root:

```bash
python checks/verify.py
python checks/nj_witness_independent.py
python checks/source_audit.py
```

The static audit requires the Python packages in `checks/requirements.txt`. The algorithm and finite mathematical checks use only the standard library.

The static audit checks metadata against the bundled official v0.4 schema, independent definitions, exact target signatures, configured target coverage, proof-hole exclusion, and portable paths. It does not elaborate Lean terms. The composed count theorem's explicit root-decomposition equivalence is part of the submitted statement and must remain present.

Rebuild the deterministic submission archive after any edit:

```bash
python checks/package.py
```

This writes `SHA256SUMS` for all included input files and verifies the archive contents and hashes. It excludes itself as an archive entry, generated caches, LaTeX intermediates, rendered page images, and any local Lake build products. An external submission should include the whole archive, so readers receive the paper, sources, independent challenge, metadata, checks, literature audit, and stated limits together.
