# Palomar submission preparation

The pinned Lean build, axiom audit, and sandboxed Comparator with NanoDa
passed locally for all eighteen targets. The package follows the layout of
`fischer2025-perfect.3-fixing-taxon-extremum`.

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

The Challenge imports the definition-only module `EpisodeMaps.Defs`. Challenge
and Solution use those same definitions and the original eighteen theorem signatures.
The local synchronization script checks all generated files exactly.

Comparator checked all eighteen targets with NanoDa and Lean’s default kernel.
The axiom audit found only `propext`, `Quot.sound`, and `Classical.choice`.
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

## Reproduce the Lean verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EpisodeMaps/comparator.json
```

Lean and Mathlib use `v4.37.0-rc1`, with the dependency manifest copied from the
reference package. The local Comparator uses bubblewrap.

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
