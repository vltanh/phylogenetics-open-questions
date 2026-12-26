# Palomar submission package

The archive is prepared for submission review. It has not been submitted. Lean and
Mathlib are pinned to `v4.37.0-rc1`; the full dependency manifest is included.

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Question | `allman2013.5` |
| Project path in repository | `drafts/allman2013.5-exact-star-numbering/lean` |
| Project path in extracted archive | `lean` |
| Challenge | `ExactStar.Challenge` |
| Solution | `ExactStar.Solution` |
| Target namespace | `ExactStarChallenge` |
| Comparator config | `palomar/ExactStar/comparator.json` |
| Registry metadata | `palomar/ExactStar/formalization.yaml` |
| Target count | 20 |
| Current status | Pinned build, axiom audits, NanoDa and Lean passed |

The Challenge imports only Mathlib. Its canonical definitions match the proof library
byte for byte; all 20 statements match the library and Solution statements. Deliberate
Challenge placeholders are excluded from the reported zero admitted Solution proofs.
The Comparator configuration permits only `propext`, `Classical.choice`, and `Quot.sound`.
The target audits and enforcing whole-library audit have been executed; exact source hashes are in checks/kernel-verification.json.

## Reproduce completed checks

From the extracted package root:

```sh
python3 checks/verify.py
python3 checks/static_check.py
python3 lean/scripts/sync_challenge_defs.py --check
```

To validate registry metadata against the official v0.4 schema, install PyYAML and
jsonschema, obtain the schema from the official formalization.yaml registry, and run:

```sh
python3 checks/static_check.py --schema /path/to/v0.4.schema.json
```

`docs/VERIFICATION.md` records what was actually run. `checks/verification.json` and
`checks/static-verification.json` are the corresponding receipts. No continuous-time
probability-space formalization or extraction proof for the Python program is asserted.

## Replay the executed formal verification

These commands have passed:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ExactStar/comparator.json
```

Comparator requires its supported sandbox environment (including bubblewrap). NanoDa
is enabled in the supplied config. Both kernels accepted the unchanged original target statements. No external submission or registry acceptance is claimed.

## Paper and archive

The draft paper is `docs/paper.pdf`; its source is `docs/paper.tex`. In a normal TeX
installation with Latin Modern, run `pdflatex paper.tex` twice from `docs/`.

`python3 checks/package.py` rebuilds the deterministic `submission.zip` and its SHA-256
receipt. The archive contains the manuscript, project, checks, source and selection
audits, and `MANIFEST.sha256`. TeX intermediates, Python caches, downloaded dependencies,
and the archive itself are excluded. `sha256sum -c MANIFEST.sha256` verifies the extracted
content. The archive has no external runtime dependency beyond the pinned Lean project
and ordinary Python/TeX tools described here.
