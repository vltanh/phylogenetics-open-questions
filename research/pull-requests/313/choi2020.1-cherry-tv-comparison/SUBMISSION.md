# Palomar submission handoff

**Prepared for submission; not submitted.** Source-reviewed, uncompiled draft.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Branch: `research/random-choi2020-1-tv-20261129`
- Project path: `choi2020.1-cherry-tv-comparison/lean`
- Comparator: `palomar/CherryTV/comparator.json`
- Metadata: `palomar/CherryTV/formalization.yaml`
- Standalone archive: `submission.zip`, with `submission.sha256` and
  `checks/MANIFEST.sha256`.

The archive includes the paper PDF/source, license, all Lean sources, exact
dependency pins, standalone Challenge/Solution, audit scripts, checks, receipts,
and the official v0.4 metadata schema. The Challenge imports only Mathlib.
Its 18 theorem placeholders are intentional; Solution and library have none.

## Checks already performed

```sh
python checks/verify.py
python checks/audit.py
python checks/package.py --check
```

## Required before a kernel-verified submission

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Use the supplied manifest and exact pinned Lean and Mathlib version. Run the
receiving Palomar service's Comparator entry point with the included
`palomar/CherryTV/comparator.json`; the package does not bundle an unpinned
external Comparator executable. The configuration enables NanoDa and allows only the standard axioms
`propext`, `Quot.sound`, `Classical.choice`.

Compilation, runtime axiom inspection, Comparator, and NanoDa have not been
executed. Any elaboration fixes should be propagated with
`python scripts/sync_palomar.py`, followed by the static audit and archive rebuild.
Record the final immutable Git commit when actually submitting. No claim is
made about Palomar availability, acceptance, or external review.
