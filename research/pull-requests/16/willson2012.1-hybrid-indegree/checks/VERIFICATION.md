# Verification record

The complete arbitrary-degree network package, including the unknown-inheritance continuation, passed every verification gate on **29 November 2026**. Palomar's independent comparator accepted all **eight theorem statements and proofs** after rebuilding from a fresh project copy with its normal bubblewrap sandbox enabled.

- **Verified proof source:** [935c6533f6fa29772f88b2e86e536949c2cde0db](https://github.com/vltanh/phylogenetics-open-questions/commit/935c6533f6fa29772f88b2e86e536949c2cde0db).
- **Successful job:** [141398249448](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017/job/141398249448).
- **Workflow run:** [46279509017](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017).
- **Toolchain:** Lean `v4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
- **Mathlib:** commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Accepted gates

| Gate | Recorded result |
| --- | --- |
| Lean compilation | `lake build` succeeded for the complete library, both independent Solutions, and both standalone Challenges (4,363 jobs). |
| Shared definitions | Both Challenge definition blocks exactly match their respective library sources, `HybridIndegree/Defs.lean` and `HybridIndegree/UnknownDefs.lean`. |
| Library axiom audit | Lean action's `axiom-audit` checked **335 declarations** under `HybridIndegree`; all dependencies are permitted standard axioms. |
| Library and target axiom audit | `scripts/Audit.lean` checked **343 declarations**: the 335 library declarations plus eight Palomar targets. Only `propext`, `Classical.choice`, and `Quot.sound` occur; see [lean-axioms.txt](lean-axioms.txt). |
| Independent exact checks | Both baseline and continuation checks passed. These cover indegrees 2 through 30, an interacting network with hybrid outdegree two, unknown-inheritance fibers, recovery with all private forks and with one omitted fork in a root-branch scaffold, and three interacting hybrids. Direct parent-choice enumeration agrees with the recursive kernel. The star example is correctly reported as lacking the observed-rank certificate. |
| Clean comparator build | The CI step started without a `.lake` directory. The comparator rebuilt the independent Challenge (3,650 jobs) and Solution (4,357 jobs) under its normal sandbox. |
| Statement and permitted-axiom comparison | All eight targets in `palomar/HybridIndegree/comparator.json` were accepted. |
| Independent Nanoda kernel | Accepted the Solution at **16:12:14 UTC**. |
| Lean default kernel | Accepted the Solution at **16:12:19 UTC**. |

The comparator's final output was:

```text
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

The comparator, rather than the optional Nanoda substep of `lean-action`, performed the independent kernel check recorded here. The eight accepted target names, under `HybridIndegreeChallenge`, are:

1. `normal_network_tree_average_identifiable`
2. `star_observations_iff`
3. `star_fiber_reweight`
4. `star_reweight_observations`
5. `star_positive_reweight_iff`
6. `external_rows_recover_inheritance`
7. `unknown_inheritance_from_observed_rank`
8. `unknown_inheritance_from_private_forks`

The baseline Challenge imports only Mathlib. UnknownChallenge imports that independent Challenge and Mathlib, and copies the new shared definitions. Their eight deliberate theorem placeholders are the independent statements. Neither Solution imports a Challenge. The proof library and Solutions have no proof placeholders, and none of the accepted proof dependencies include `sorryAx`.

## Paper rendering

The final nine-page PDF was rendered from paper-source commit [386a9edfe26fa7ade8925c919f4365a3493fca4b](https://github.com/vltanh/phylogenetics-open-questions/commit/386a9edfe26fa7ade8925c919f4365a3493fca4b), in successful manuscript job [141405383819](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281781755/job/141405383819). It has no reported TeX warnings, and an independent agent visually inspected all nine pages. The 318,619-byte PDF has Git blob ID `10496eaaa965432d67972fd905c5dacc8daa2574`.

The paper-source changes after the verified proof snapshot affect verification-protocol wording and line wrapping only. They do not change mathematical statements, proofs, or the accepted Lean sources and comparator configuration. Subsequent verification-documentation and PDF updates likewise preserve those accepted sources.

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

The clean comparator requires Linux, bubblewrap, and the pinned Lean toolchain with `nanoda_bin` available. It uses an ordinary user and retains the normal sandbox. The successful GitHub Actions job provides this environment. The Python checks independently exercise the implementations; they are not formal extraction or a replacement for the Lean proofs.

## Verified scope

The specified-inheritance theorem recovers every arc length on a supplied finite rooted normal DAG with the root observed, positive independent parent-choice probabilities, and zero incoming hybrid lengths. The Lean proof includes graph-derived witness existence and the equality between the recursive kernel and explicit displayed-tree expectation. Hybrid indegrees, outdegrees, and interactions are unrestricted under the stated graph hypotheses.

The continuation proves the explicit inheritance inverse from an observable nonsingular matrix and joint identifiability of inheritance and lengths when this certificate exists at each hybrid. It also proves that exclusive private forks on every parent branch, with positive incoming fork lengths, guarantee the certificate through positive definiteness. The structural theorem assumes no rank condition. Competing parameters need not separately satisfy the rank or private-fork positivity conditions. Both theorems use the actual displayed-tree model on the supplied graph. Failure of the rank certificate is not a general nonidentifiability verdict.

The supplementary fiber theorem concerns the explicit algebraic star-distance observation map. A separate construction embedding that scaffold into the general `Network` type is not formalized. Joint recovery outside the stated sufficient conditions, an unobserved root, an unknown graph, or unrestricted incoming hybrid lengths is not claimed. Kernel acceptance does not establish publication priority or replace independent scientific review. No Palomar submission has been made.

## Earlier accepted baseline

The original five-target package was independently accepted at [0ab87c4033f4aa7d477e52c4dced5317f3f02c90](https://github.com/vltanh/phylogenetics-open-questions/commit/0ab87c4033f4aa7d477e52c4dced5317f3f02c90), in job [141379468177](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273509108/job/141379468177). Its library audit counted 233 declarations and its combined audit counted 238. Nanoda accepted at 14:47:46 UTC and Lean at 14:47:50 UTC. The current [lean-axioms.txt](lean-axioms.txt) records the extended 343-declaration audit, not that historical count. The baseline proof modules Defs, Basic, Recovery, Model, Displayed, and Star were preserved in the continuation.
