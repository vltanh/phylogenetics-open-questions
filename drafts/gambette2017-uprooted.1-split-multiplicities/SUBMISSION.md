# Palomar submission package

Question: `gambette2017-uprooted.1`. **Result status: Claimed.**

This directory follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout. The package is prepared for review;
it has not been submitted to Palomar. The Lean source has been reviewed and synchronized,
but has not been compiled or kernel checked.

## Entry points

| Item | Repository checkout | Unpacked archive |
|---|---|---|
| Project path | `drafts/gambette2017-uprooted.1-split-multiplicities/lean` in the repository; `lean` in the flat archive | `lean` |
| Challenge module | `SplitMultiplicity.Challenge` | same |
| Solution module | `SplitMultiplicity.Solution` | same |
| Comparator configuration | `lean/palomar/SplitMultiplicity/comparator.json` | same |
| Repository project path | `drafts/gambette2017-uprooted.1-split-multiplicities/lean` (archive: `lean`) |
| Metadata | `lean/palomar/SplitMultiplicity/formalization.yaml` | same |
| Paper | `docs/paper.pdf` | same |

The Comparator configuration lists 29 targets. Challenge and Solution use the same
namespace, `SplitMultiplicityChallenge`, in separate modules; the Solution does not
import the Challenge. Only the Challenge contains intentional proof placeholders.
The only permitted axioms are Lean's standard `propext`, `Quot.sound` and
`Classical.choice`. The whole-library/Solution audit passes for 361 declarations. All 29 original targets pass the independent Challenge Comparator with both Lean and NanoDa kernels.

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the dependency revisions recorded in
`lean/lake-manifest.json`.

## Local preflight already performed

```sh
python checks/verify.py
python checks/structural.py
python lean/scripts/prepare.py --check
python checks/package.py
```

The [verification record](docs/VERIFICATION.md) reports the observed outputs.
`submission.zip` is a self-contained source/PDF package and `MANIFEST.sha256` lists
the payload hashes. Dependencies are represented by their pinned manifest rather than
vendored binaries.

## Executed formal checks

The pinned project builds; reproduce its completed checks with:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SplitMultiplicity/comparator.json
```

The final command needs Comparator's sandbox prerequisites, including bubblewrap.
The source, definitions and all 74 original theorem statements are preserved. The integration repair and verification record appears in [VERIFICATION.md](docs/VERIFICATION.md).

## Exact scope

The formal library proves the paper's six numbered quotient-graph, actual minimal-cut
count, inverse, distance and structural statements. It derives bridge-shore injectivity
from concrete degree and edge-count conditions, redundancy from literal cycle-port data,
and actual support preservation and contraction recovery from those graph hypotheses.
The published support reconstruction, extraction of sparsity/port data from canonical
cacti, cactus normalization/class closure and graph isomorphism interpretation remain
cited or hand-proved inputs. See [SCOPE.md](docs/SCOPE.md).

The proposed novelty is the multiset characterization and its consequences. Specialist
review is still needed, particularly because the source authors announced a later
treatment that the present search did not locate.
