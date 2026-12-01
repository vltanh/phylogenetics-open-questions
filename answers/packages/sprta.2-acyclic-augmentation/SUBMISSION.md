# Palomar submission package — Partial

**Question:** `sprta.2` — SPRTA-based network representation of phylogenetic
uncertainty.

**Project title:** Fixed and free attachment points for SPRTA network summaries.

**Package status:** source-reviewed Lean draft, uncompiled. The four numbered
graph statements in the manuscript have matching Challenge and Solution
statements. No implementation theorem contains a proof placeholder or extra
axiom declaration. This is not a claim of successful Lean elaboration, kernel
verification, axiom auditing, or Comparator execution.

## Submission paths

In the repository, set the Lean project path to
`sprta.2-acyclic-augmentation/lean`. The archive contains this question directory's
contents without an extra top-level directory, so after extraction the project
path is `lean`.

| Item | Path relative to the Lean project |
| --- | --- |
| Metadata | `palomar/SprtaAugmentation/formalization.yaml` |
| Challenge | `palomar/SprtaAugmentation/Challenge.lean` |
| Solution | `palomar/SprtaAugmentation/Solution.lean` |
| Comparator configuration | `palomar/SprtaAugmentation/comparator.json` |
| Definitions | `SprtaAugmentation/Defs.lean` |
| Proof implementation | `SprtaAugmentation/Main.lean` |
| Axiom-audit entry point | `scripts/Audit.lean` |

The four intentional `sorry` goals occur only in the Challenge. The Solution
imports the implementation, never the Challenge. Definitions are copied
byte-for-byte into the self-contained Challenge, and the theorem headers of the
Challenge and Solution match exactly. Both modules are independent Lake roots.

## Mathematical scope

The Lean draft covers the interaction criterion using actual nonempty closed
walks, the bounded port-chain reduction, the weight-preserving threshold
equivalence, and the free-order pendant acyclicity theorem. It also contains a
no-return phase lemma supporting the extension from disjoint port chains to an
attached backbone.

The binary phylogenetic scaffold realization and suppression, displayed-tree
interpretation, classical NP-hardness premise, and algorithm runtime argument
are explicit manuscript arguments. They are not separately formalized as Lean
tree or computational-complexity libraries. Thus the exact formalized statements
are graph statements; the package does not claim a kernel-equivalent full
binary-network complexity theorem.

The question status is **Partial**. Supplied weights need not arise from one
alignment's SPRTA likelihoods, and retained scores are not asserted to be joint
posterior probabilities. Fixed attachment-point order is essential to the
hardness result; the manuscript gives a positive construction when pendant
attachment order is free.

## Reproduction

From the extracted package root:

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 algorithm/retain.py algorithm/example.json
```

These checks were run. The independent checker passed 4,164 binary-port
subsets, 7,904 generic-backbone subsets, and 75 weighted instances checked against
exhaustive search. It also checks the free-order construction and binary vertex
degrees. Static source checks confirm identical definitions and four matching
Challenge/Solution headers, without compiling Lean.

The following commands are supplied for the remaining Lean validation; they
have **not** been run in this task:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SprtaAugmentation/comparator.json
```

The toolchain is Lean `v4.37.0-rc1`. The included `lake-manifest.json` pins Mathlib
and its transitive dependencies; its Mathlib revision is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator additionally requires its
own installed executable and sandbox dependencies as in the reference layout.
No successful Comparator run or submission to Palomar is claimed.

## Archive integrity

`MANIFEST.json` records every payload path, byte count, and SHA-256 digest.
`SHA256SUMS` records the digest of `submission.zip`. The archive builder verifies
all recorded payload hashes against the resulting ZIP and uses deterministic
entry timestamps.

```sh
python3 checks/build_submission.py
sha256sum --check SHA256SUMS
```

`lean/LICENSE` supplies the repository's Apache-2.0 license within the standalone
Lean project. Metadata identifies the AI contribution and independent agent
review. No human review or original-author endorsement is implied.
