# Prepared Palomar submission

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

| Item | Repository-relative path |
| --- | --- |
| Project | `drafts/nanuq.3-dependent-quartet-evidence/lean` |
| Paper | `drafts/nanuq.3-dependent-quartet-evidence/docs/paper.pdf` |
| Challenge | `drafts/nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/Challenge.lean` |
| Solution | `drafts/nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/Solution.lean` |
| Comparator | `drafts/nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/comparator.json` |
| Metadata | `drafts/nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/formalization.yaml` |

Use the commit containing the verified canonical package for external submission. There are 22
independent targets. Shared definitions and all theorem headers are checked by
`checks/audit_source.py`; `lean/scripts/sync_challenge.py` regenerates the copied definitions
and wrappers from the reviewed library.

## Pinned verification

Lean and Mathlib are pinned at `v4.37.0-rc1`. The lockfile is included. With the dependencies
available, reproduce the local build and target-axiom audit with these commands.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The sandboxed Comparator accepted 22 targets using the shipped configuration
and separate Challenge and Solution exports. It passed both the default Lean
kernel and NanoDa with the pinned toolchain’s `bin` directory first on `PATH`.
The permitted dependency set is `propext`, `Quot.sound`, and `Classical.choice`.
The full local audit enforced it across 151 declarations.

## Executed checks

```sh
python3 checks/verify.py
python3 checks/audit_source.py
python3 checks/evidence.py examples/counts_trace.json --alpha 1/20 --fwer 1/20
```

The metadata validates against the official v0.4 schema. The updated manuscript
was built with Tectonic and visually checked.
