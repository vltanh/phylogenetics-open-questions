# Draft formalization inventory

| Declaration | Manuscript correspondence |
| --- | --- |
| `retainAll` | Proposition 1. In a rooted ingroup after anchoring on a common taxon, one completion retains all allowed reference splits. |
| `normalizedOptimal` | Theorem 2. For a fixed finite completion support, equal redistribution attains the exact squared and absolute score minima. |
| `closestFace` | Theorem 3. The split-coordinate lower bound and reference-orthant segment imply the unique closest point in the closed family. The draft states both geometric facts as hypotheses. |
| `lineageLower` | Theorem 4. Every rooted completion respects each reference-branch lower bound. |
| `lineageAttains` | Theorem 4. One rooted binary completion attains all these lower bounds simultaneously. |
| `mdcOptimal` | Theorem 4. The formula and optimum for every nonnegative reference-branch weighting. |

The draft uses labelled rooted binary trees and clades. Unrooted split retention uses a common anchor and the rooted ingroup. The manuscript covers the graft construction, runtime, actual BHV geometry, the positive-length and root-enumeration consequences, and the source comparison. Six library proofs use `sorry`. Lean elaboration and Comparator compilation were deferred.
