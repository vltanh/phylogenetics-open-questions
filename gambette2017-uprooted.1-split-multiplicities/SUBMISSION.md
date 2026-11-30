# Palomar submission package

Question: `gambette2017-uprooted.1`.

This directory follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout. The package is prepared for review;
it has not been submitted to Palomar. The Lean source has been reviewed and synchronized,
but has not been compiled or kernel checked.

## Entry points

| Item | Repository checkout | Unpacked archive |
|---|---|---|
| Project path | `gambette2017-uprooted.1-split-multiplicities/lean` | `lean` |
| Challenge module | `SplitMultiplicity.Challenge` | same |
| Solution module | `SplitMultiplicity.Solution` | same |
| Comparator configuration | `lean/palomar/SplitMultiplicity/comparator.json` | same |
| Metadata | `lean/palomar/SplitMultiplicity/formalization.yaml` | same |
| Paper | `docs/paper.pdf` | same |

The Comparator configuration lists 17 targets. Challenge and Solution use the same
namespace, `SplitMultiplicityChallenge`, in separate modules; the Solution does not
import the Challenge. Only the Challenge contains intentional proof placeholders.
The only permitted axioms are Lean's standard `propext`, `Quot.sound` and
`Classical.choice`. The runtime audit remains to be run; the permitted list is not a
claim that a kernel audit has already succeeded.

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the dependency revisions recorded in
`lean/lake-manifest.json`.

## Local preflight already performed

```sh
python checks/verify.py
python lean/scripts/prepare.py --check
python checks/package.py
```

The [verification record](docs/VERIFICATION.md) reports the observed outputs.
`submission.zip` is a self-contained source/PDF package and `MANIFEST.sha256` lists
the payload hashes. Dependencies are represented by their pinned manifest rather than
vendored binaries.

## Deferred formal checks

In an environment with the pinned Lean version and dependencies available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SplitMultiplicity/comparator.json
```

The final command needs Comparator's sandbox prerequisites, including bubblewrap.
Compilation was omitted at the user's request. Any elaboration errors must be resolved
before treating this draft as kernel verified or reporting a successful Comparator run.

## Exact scope

The formal draft proves the paper's numbered quotient-graph, actual minimal-cut count,
finite inverse and distance statements. It also connects actual graph counts to the
decoder and recovers the contracted edge tokens. The published support reconstruction,
structural cactus normalization and graph isomorphism interpretation remain cited or
hand-proved inputs, not formal theorems. See [SCOPE.md](docs/SCOPE.md) before reviewing
the stronger mathematical cactus reconstruction claim.

The proposed novelty is the multiset characterization and its consequences. Specialist
review is still needed, particularly because the source authors announced a later
treatment that the present search did not locate.
