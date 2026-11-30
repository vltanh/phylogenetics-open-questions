# Two-sample spectral recovery of ancestral phylogenetic networks

**Question:** `rhodes2025.9`, from Section 7.3 of Rhodes, Baños, Xu and Ané,
[Identifying circular orders for blobs in phylogenetic networks](https://doi.org/10.1016/j.aam.2024.102804).

Two gene copies from a hybrid taxon identify its entire finite ancestral
population DAG from the **exact distribution of their coalescence time**, within
the following class: positive edge durations, distinct internal event ages,
positive constant coalescent rates that are different on every edge, and
nondegenerate inheritance probabilities. The result allows arbitrary network
level and size. It recovers event ages, edge rates, inheritance probabilities,
and the local correlation of the two inheritance choices.

The key observation is that every active ancestral edge contributes a positive
exponential component to the pair-time density. Its distinct rate labels that
edge across epochs. Recovering the component's lifetime gives both endpoints;
distinct event ages then recover the incidence relation. Exact local transition
ratios recover both inheritance parameters. Within-taxon pair laws for every
leaf consequently assemble into the full leaf-labelled network.

This is a partial resolution of the catalogue question. It does not cover equal
or time-varying population rates, simultaneous vertices, zero-length edges, or
finite sequence data with unknown mutation variation. A single taxon's law does
not label unsampled exterior branches. The comparison class is essential:
IICR equivalence permits a time-varying panmictic population to mimic a
structured pair-time law. The paper credits this obstruction and earlier
multiple-sampling examples.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, including all assumptions,
  the model-to-spectrum argument, reconstruction theorem, all-leaf assembly,
  and event detection using the first three one-sided density derivatives.
- `lean/SpectralRecovery/`: complete Lean source proof drafts.
- `lean/palomar/SpectralRecovery/`: independent Challenge definitions,
  matching Solution, Comparator configuration and v0.4 metadata.
- `COVERAGE.md`: exact mapping from paper statements to proof declarations and
  explicit formalization boundaries.
- `checks/spectral_decoder.py`: exact algebraic Prony stage for a known epoch.
- `checks/verify.py`: independent rational pair-state enumeration and
  reconstruction checks.
- `checks/audit_sources.py`: source-interface, dependency and metadata audit.
- `RESEARCH_RECORD.md`, `SELECTION.md`, `VERIFICATION.md`: novelty review,
  selection rationale and verification status.

## Reproduce the completed checks

From this directory, with the packages in `checks/requirements.txt` installed:

```bash
python checks/verify.py
python checks/audit_sources.py
python checks/spectral_decoder.py
```

The reconstruction checks use 12 finite event networks, 72 epochs, 370 pair
transitions, 30 hybrid inversions and 102 recovered edge intervals. Another
180 rational cases check the parameter inverse, including independent and
common inheritance. These finite checks are independent evidence, not a proof
of the arbitrary-size theorem.

The decoder receives exact algebraic samples on a **known event-free interval**
and a component bound. It is not a finite-data estimator, event-location solver,
or exact implementation for arbitrary real-valued observations. The theoretical
procedure has exact population-law access and makes no uniform sample claim.

## Lean and Palomar status

**Source-reviewed, not compiled.** No Lean compilation, kernel replay,
executable axiom audit, Comparator/NanoDa acceptance, external submission or
human peer review is claimed. There are no admissions or custom axioms in the
implementation or Solution. The independent Challenge deliberately contains
one target hole for each of its 19 statements.

The toolchain is Lean `v4.37.0-rc1`; the lockfile pins Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and pins its transitive dependencies.
The v0.4 metadata records the draft status and permitted standard axioms.

After a reviewer chooses to compile, the intended commands from `lean/` are:

```bash
lake build SpectralRecovery Palomar
lake env lean scripts/Audit.lean
```

The submission entry points are `SpectralRecovery.Challenge` and
`SpectralRecovery.Solution`; their exact target list is in `comparator.json`.
Run `python lean/scripts/sync_palomar.py --check` after source changes to verify
that the independent model and all interfaces remain synchronized.

The model-to-spectrum bridge is proved for literal chronological edge
histories. A separate continuous probability-space implementation and a parser
from an external graph format are outside the package; see `COVERAGE.md`.

## Attribution

Research directed by The-Anh Vu-Le and developed with OpenAI ChatGPT agents.
The draft's novelty assessment is provisional pending expert review. Layout
follows `fischer2025-perfect.3-fixing-taxon-extremum`. License: Apache-2.0.
