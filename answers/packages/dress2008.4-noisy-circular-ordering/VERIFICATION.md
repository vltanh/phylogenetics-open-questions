# Verification record

## Mathematical and source review

The research agent derived the result from the literal source statistic. The coordinating agent independently read the source, checked the strict-upper-tail and cutoff conventions, inspected the finite graph-to-alignment argument, and reviewed the used Mathlib APIs against the pinned source checkout. The primary Garey–Johnson–Tarjan statement was verified independently.

The proof's critical bridges are explicit: Boolean column changes equal edge cuts; two marked vertices give two or four changes; uniform shuffling ranges over all two-element supports; and the retained-column set equals the intersection with the circle's edges. No desired reduction identity is assumed in `Defs.lean`.

## Executed exact checks

| Check | Coverage |
|---|---:|
| Literal shuffle histograms, taxa 4 through 20 | 1,326 column cases |
| Every graph and anchored circle, taxa 4 and 5 | 24,960 graph-circle instances |
| Weighted rational subset DP versus independent permutation search | 40 instances, taxa 4 through 8 |
| `4/5` strict boundary above 11 taxa | 189 orders, taxa 12 through 200 |
| Separate literal full-permutation audit by coordinating agent | 5,910 shuffled circles, taxa 4 through 8 |
| Separate graph-to-tour audit by coordinating agent | 24,576 graph-circle instances |
| Cubic 12-taxon prism example | 18 columns, 3 As per row, 12 retained at `9/11` |

The weighted tests include repeated columns and rational weights. They test the degenerate cutoffs, equality at the positive-score cutoff, and cutoffs above it. The independent script counts changes in actual cyclic symbol strings rather than defining them by graph membership.

## Static and packaging checks

- Twenty Challenge/Solution target headers match the proof-library statements exactly; shared definitions are copied byte for byte.
- Challenge imports only Mathlib. Solution imports the proved library and states the same targets.
- Every Lean file starts with `module`. Challenge is below 1,000 lines and 100 KiB. Only its deliberate target holes use `sorry`.
- Proof modules and Solution have no admissions, custom axioms or unsafe declarations.
- Lean `v4.37.0-rc1` and the Mathlib dependency manifest are pinned to the reference layout. The Mathlib source commit is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Metadata validates against the official `formalization.yaml` v0.4 schema.
- The five-page paper is rendered and visually inspected after reference resolution.
- `checks/package.py` creates a deterministic archive, records member hashes and verifies its bytes against the local deliverables.

## Lean verification

The pinned build and sandboxed Comparator with Lean's default kernel accepted
all 20 targets. The enforcing audit covered 98 library and Solution
declarations. Only `propext`, `Quot.sound` and `Classical.choice` occur as
axioms. NanoDa was disabled in the local Comparator run.

The source question asks to optimize an order for general alignments and
to infer a tree from the filtered alignment. The verified result treats
exact population shuffle scores for binary doubleton columns and leaves
the overall two-stage question open.

The cited source complexity theorem, general complexity-class formalism, equivalence of classical circle representations, Held–Karp recurrence/runtime and Python-to-Lean refinement are identified mathematical/algorithmic background. Every numbered finite statement in the manuscript has matching Lean targets. No external Palomar submission, acceptance, human review or exhaustive novelty result is claimed.
