# Prepared Palomar submission

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

| Item | Repository-relative path |
| --- | --- |
| Project | `nanuq.3-dependent-quartet-evidence/lean` |
| Paper | `nanuq.3-dependent-quartet-evidence/docs/paper.pdf` |
| Challenge | `nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/Challenge.lean` |
| Solution | `nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/Solution.lean` |
| Comparator | `nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/comparator.json` |
| Metadata | `nanuq.3-dependent-quartet-evidence/lean/palomar/QuartetEvidence/formalization.yaml` |

Use the immutable source commit reported in the PR for external submission. There are 22
independent targets. Shared definitions and all theorem headers are checked by
`checks/audit_source.py`; `lean/scripts/sync_challenge.py` regenerates the copied definitions
and wrappers from the reviewed library.

## Pending formal execution

Lean and Mathlib are pinned at `v4.37.0-rc1`. The lockfile is included. With the dependencies
available, the intended next commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetEvidence/comparator.json
```

The Comparator configuration enables NanoDa and permits only the standard axioms `propext`,
`Quot.sound`, and `Classical.choice`. These commands were **not run**. Kernel checking,
elaboration, actual dependency-axiom inspection, Comparator and NanoDa acceptance are pending.
The Challenge deliberately contains 22 `sorry` placeholders; proof modules and Solution contain
none. No hidden custom axiom replaces any process, graph, or statistical conclusion.

## Executed checks

```sh
python3 checks/verify.py
python3 checks/audit_source.py
python3 checks/evidence.py examples/counts_trace.json --alpha 1/20 --fwer 1/20
```

The metadata validates against the official v0.4 schema. The PDF is prepared from its LaTeX
source and visually reviewed. In a normal TeX installation, `latexmk -pdf paper.tex` in `docs/`
rebuilds it. External Palomar registration, submission, author endorsement and acceptance have
not occurred.
