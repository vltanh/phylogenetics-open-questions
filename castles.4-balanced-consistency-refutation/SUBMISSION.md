# Palomar submission package

**Question:** `castles.4`.  
**Result status: Claimed (solved).** Original CASTLES is statistically inconsistent;
the draft strengthens prior approximation-bias observations with a complete
positive balanced raw-vector result and exact internal-bias thresholds.

The archive follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum`
layout. It is prepared for review and submission; it has **not** been submitted.

## Contents

- `docs/paper.tex` and `docs/paper.pdf`: complete manuscript.
- `lean/CastlesBias/`: canonical model, algebra, sampling and inconsistency proofs.
- `lean/palomar/CastlesBias/Challenge.lean`: independent statement file with 30 intentional placeholders.
- `lean/palomar/CastlesBias/Solution.lean`: independent complete proof draft, importing only Mathlib.
- `formalization.yaml`, official v0.4 schema, and `comparator.json` in that same folder.
- `lean/scripts/Audit.lean`: standard-axiom audit prepared for a later compiled run.
- `checks/`: source audit, exact checks, licensed upstream code, diagnostic, and archive audit.
- `MANIFEST.sha256`: every source file's digest; `submission.zip`: deterministic archive.

## Pinned environment

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Complete transitive pins: `lean/lake-manifest.json`.
- Python 3.11+; NumPy, SymPy, mpmath, PyYAML and jsonschema versions in `checks/requirements.txt`.
- Rendering: LaTeX with standard packages and Poppler.

## Source verification without compilation

```sh
python -m pip install -r checks/requirements.txt
python -B checks/verify.py
python -B lean/scripts/sync_submission.py
python -B checks/source_audit.py
python -B checks/archive_audit.py
```

After intentionally changing canonical Lean files, regenerate snapshots with
`python -B lean/scripts/sync_submission.py --write`, then repeat the source audit.
Rebuild the archive with `python -B checks/package.py` after changing any file.

These checks verify literal target correspondence, snapshot equality, absence
of source admissions in Solution, metadata structure, pins, and archive bytes.
They do **not** verify Lean elaboration or kernel acceptance.

## Later formal checking

The task requested an uncompiled proof draft. No Lean compiler, Lake build,
Comparator, NanoDa or runtime axiom audit has been invoked. When compiled
verification is separately performed, build the independent modules with the
pinned dependencies, run the supplied audit against Solution only, and run the
configured Comparator. Challenge must never be imported into Solution or Audit.

Permitted logical axioms in the configuration are the standard Lean/Mathlib
ones: `propext`, `Quot.sound`, and `Classical.choice`. There are no new axioms
or proof admissions in the canonical proofs or Solution.

## Fidelity and licensing

The published balanced MSC means and finite first moments are the explicit
stochastic-model interface. The new sampling theorem proves convergence of
the indicator-weighted empirical sums and the literal code rule; it does not
assume a sample limit. Full vector inconsistency in probability is proved.

The universal theorem concerns raw quartet output. The clipped theorem has
an explicit strict floor hypothesis; the concrete internal counterexamples
also survive the original paper's terminal-only replacement policy. No
CASTLES-Pro consistency claim is made.

Original research and code: Apache-2.0. The byte-identical upstream CASTLES
snapshot is MIT-licensed and carries its own copyright and license. Author:
The-Anh Vu-Le. AI contribution: ChatGPT using OpenAI Codex, with agent review;
no independent human review or original-author endorsement claimed.
