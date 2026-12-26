# Palomar submission preparation

This is a **source-reviewed, uncompiled draft submission package** following the
layout of `fischer2025-perfect.3-fixing-taxon-extremum`. It has not been submitted,
accepted or kernel-verified.

## Submission paths

| Item | Path relative to this directory |
| --- | --- |
| Project path | `lean` |
| Challenge | `lean/palomar/EpisodeMaps/Challenge.lean` |
| Solution | `lean/palomar/EpisodeMaps/Solution.lean` |
| Comparator configuration | `lean/palomar/EpisodeMaps/comparator.json` |
| Formalization metadata | `lean/palomar/EpisodeMaps/formalization.yaml` |
| Manuscript | `docs/paper.pdf` |
| Full source archive | `palomar-submission.zip` |
| Source integrity | `manifest.sha256` |
| Archive integrity | `submission.sha256` |

The Challenge imports only Mathlib. Its definitions are copied verbatim from
`lean/EpisodeMaps/Defs.lean`, except for the namespace `EpisodeMapsChallenge`.
Its eighteen theorem signatures are copied from the proof library. The Solution
uses those same signatures and imports the proof library; it does not import the
Challenge. The local synchronization script checks all generated files exactly.

The comparator lists all eighteen targets and permits only `propext`, `Quot.sound`
and `Classical.choice`; NanoDa is enabled in the configuration. This configuration
states the intended acceptance criteria, not the result of running those tools.
Only the Challenge contains intentional `sorry` placeholders.

## Checks already performed

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
python3 lean/scripts/check_package.py
python3 checks/package.py
sha256sum -c manifest.sha256
sha256sum -c submission.sha256
```

The first command is independent finite algorithm checking. The next two perform
static source and package checks. None compiles Lean or establishes its axiom
closure. The recorded receipts distinguish these checks explicitly.

## Optional future Lean acceptance workflow

The user requested draft proof verification without requiring compilation. A future
maintainer may run the following in a suitable Lean environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EpisodeMaps/comparator.json
```

Lean and Mathlib use `v4.37.0-rc1`, with the dependency manifest copied from the
reference package. Comparator may require bubblewrap. No result from these
commands is claimed here; any elaboration or dependency-API issues must be resolved
before describing the submission as kernel-verified.

## Exact mathematical boundary

The eighteen targets cover the paper's ten numbered results:

1. Lower/upper order envelopes and their universal properties.
2. Exact feasible-map normalization.
3. Pair-obstruction and normalized-bound feasibility characterizations.
4. Exact fixed-coordinate restrictions.
5. Preservation of every natural-valued map score and budget.
6. Enumeration semantics relative to an explicitly exact oracle.
7. Exact enumeration of complete words at the root.
8. Disjoint next-location branches.
9. Surjectivity, exact count and occupied-site count with anchors.
10. A three-site example with a gap in optimal support.

The manuscript separately explains the species-tree bottom completion, application
of the published discrete ME optimizer, the Python implementation and the delay
bound. Those application components are not silently assumed or certified by the
Lean library. In particular, `OracleCorrect` appears as a theorem hypothesis; it
is neither an axiom nor a claimed proof of the optimizer.

The submission makes partial progress on `doyon2008.4` and does not mark the broad
original problem solved. No separate PR is requested for the duplicate 2009 row.
