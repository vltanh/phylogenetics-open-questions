# Verification record

The arbitrary-degree network package passed every verification gate on **29 November 2026**. Palomar's independent comparator accepted all five theorem statements and their proofs after rebuilding from a fresh project copy with its normal bubblewrap sandbox enabled.

- **Verified source:** [0ab87c4033f4aa7d477e52c4dced5317f3f02c90](https://github.com/vltanh/phylogenetics-open-questions/commit/0ab87c4033f4aa7d477e52c4dced5317f3f02c90).
- **Successful job:** [141379468177](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273509108/job/141379468177).
- **Workflow run:** [46273509108](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273509108).
- **Toolchain:** Lean `v4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
- **Mathlib:** commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Accepted gates

| Gate | Recorded result |
| --- | --- |
| Lean compilation | `lake build` succeeded for the complete library, independent Solution, and standalone Challenge. |
| Shared definitions | The Challenge's shared definition block exactly matches `HybridIndegree/Defs.lean`. |
| Library axiom audit | Lean action's `axiom-audit` checked 233 declarations under `HybridIndegree`; all dependencies are permitted standard axioms. |
| Library and target axiom audit | `scripts/Audit.lean` checked 238 declarations: the 233 library declarations plus five Palomar targets. Only `propext`, `Classical.choice`, and `Quot.sound` occur; see [lean-axioms.txt](lean-axioms.txt). |
| Independent exact checks | Passed for 29 hybrid indegrees (2 through 30), an interacting network with hybrid outdegree two, and an unknown-inheritance fiber. The checks compare the recursive kernel with direct parent-choice enumeration and verify exact recovery. |
| Clean comparator build | The CI step started without a `.lake` directory. The comparator rebuilt the Challenge (1,826 jobs) and Solution (2,095 jobs) under its normal sandbox. |
| Statement and permitted-axiom comparison | All five targets in `palomar/HybridIndegree/comparator.json` were accepted. |
| Independent Nanoda kernel | Accepted the Solution at **14:47:46 UTC**. |
| Lean default kernel | Accepted the Solution at **14:47:50 UTC**. |

The comparator's final output was:

```text
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

The comparator, rather than the optional Nanoda substep of `lean-action`, performed the independent kernel check recorded here. The five accepted target names, under `HybridIndegreeChallenge`, are:

1. `normal_network_tree_average_identifiable`
2. `star_observations_iff`
3. `star_fiber_reweight`
4. `star_reweight_observations`
5. `star_positive_reweight_iff`

The Challenge imports only Mathlib and contains five deliberate theorem placeholders. The Solution does not import the Challenge. The proof library and Solution have no proof placeholders, and none of the accepted proof dependencies include `sorryAx`. Subsequent verification-documentation edits do not change the accepted Lean sources, theorem statements, or comparator configuration.

## Reproduction

From the question directory:

```sh
python checks/verify.py
cd lean
lake exe cache get
lake build
python scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
bash scripts/compare_clean.sh
```

The clean comparator requires Linux, bubblewrap, and the pinned Lean toolchain with `nanoda_bin` available. It uses an ordinary user and retains the normal sandbox. The successful GitHub Actions job provides this environment.

## Verified scope

The main theorem recovers arc lengths on a supplied finite rooted normal DAG with the root observed, specified positive independent parent-choice probabilities, and zero incoming hybrid lengths. The Lean proof includes graph-derived witness existence and the equality between the recursive kernel and explicit displayed-tree expectation. Hybrid indegrees, outdegrees, and interactions are unrestricted under the stated graph hypotheses.

The supplementary fiber theorem concerns the explicit algebraic star-distance observation map. A separate construction embedding that scaffold into the general `Network` type is not formalized. General recovery with unknown inheritance, an unobserved root, an unknown graph, or unrestricted incoming hybrid lengths is not claimed. Kernel acceptance does not establish publication priority or replace independent scientific review. No Palomar submission has been made.
