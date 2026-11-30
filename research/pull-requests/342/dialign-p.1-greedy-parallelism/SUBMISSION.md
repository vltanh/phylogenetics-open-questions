# Palomar submission preparation

**Prepared source package; not submitted.** Status is **Partial**, with
source-reviewed uncompiled Lean proofs. No acceptance by Lean, Comparator,
NanoDa, or Palomar has been established.

## Coordinates

- Repository: `vltanh/phylogenetics-open-questions`
- Branch: `research/dialign-p-1-greedy-parallelism-20261129`
- Project directory: `dialign-p.1-greedy-parallelism/lean`
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Challenge: `GreedyAnchors.Challenge`
- Solution: `GreedyAnchors.Solution`
- Comparator: `palomar/GreedyAnchors/comparator.json`
- Metadata: `palomar/GreedyAnchors/formalization.yaml`
- Targets: **14**, including the complete finite reduction and all numbered
  manuscript statements.

Use the immutable head commit of this branch for submission. The main formal
target is `GreedyAnchorsChallenge.canonical_target_equivalence`. Challenge is
independent, importing only Mathlib and verbatim copied definitions. Solution
imports the proof library; it never imports the intentional Challenge holes.

## Checks performed without Lean compilation

From the question directory:

```sh
python checks/verify.py --output checks/results.json
python lean/scripts/sync_interfaces.py --check
python checks/static_audit.py
```

`checks/results.json` records exact finite-test totals. The static audit checks
independent interface synchronization, exact declaration-header matches, absence
of admissions/custom axioms in proof files, and dependency pins. Metadata is
validated against the v0.4 schema when its path is supplied. None of these is
a Lean elaboration or kernel check.

## Future verification

The following commands are supplied for the eventual verifier and were **not
executed** during preparation:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run the installed Palomar comparator against
`palomar/GreedyAnchors/comparator.json` using that installation's documented CLI.
The configuration enables NanoDa and permits only `propext`, `Quot.sound`, and
`Classical.choice`. Actual theorem-axiom dependencies await kernel auditing.
No comparator command name is guessed here.

## Rebuild the manuscript

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

After rebuilding, render the PDF and review it visually. The mathematical
proof and the Lean target map are in `docs/paper.tex` and `THEOREM_MAP.md`.

## Scope for the submission record

Submit the concrete combinatorial targets as uncompiled proof drafts. The
P-completeness classification in the paper also uses published source hardness
and conventional complexity-class/encoding arguments, which are explicitly
outside this Lean development. Do not describe that external infrastructure as
formally verified, and do not mark the original practical parallel-speedup
question solved.

## Packaged deliverable

`palomar-submission.zip` contains the entire question directory, including the
paper, proof sources, independent interfaces, pinned dependencies, reproducible
checks, source audit, and license. It excludes build caches and temporary files.
`MANIFEST.sha256` records every payload file; `PALOMAR.sha256` records the archive.
The archive is prepared for submission and has not been uploaded to Palomar.

```sh
python checks/build_package.py
python checks/build_package.py --check
```

The builder uses a fixed archive timestamp and file order. Regenerate the
archive and hashes after changing any payload file.
