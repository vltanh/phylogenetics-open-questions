# Verification record

The six-taxon package passed every verification gate on **29 November 2026**.
The Palomar comparator accepted all eleven submitted theorem statements and
their proofs after rebuilding from a fresh project copy with its normal
bubblewrap sandbox enabled.

- **Verified source:** [935c6533f6fa29772f88b2e86e536949c2cde0db](https://github.com/vltanh/phylogenetics-open-questions/commit/935c6533f6fa29772f88b2e86e536949c2cde0db).
- **Successful job:** [141398249491](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017/job/141398249491).
- **Workflow run:** [46279509017](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017).
- **Toolchain:** Lean `v4.37.0-rc1`; Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The workflow run also contains the network and filtered-model projects.
Their job outcomes are separate: the linked six-taxon job completed successfully.

## Accepted gates

| Gate | Recorded result |
| --- | --- |
| Lean library and both Palomar modules | `lake build` succeeded, including all six project modules. |
| Axiom audit | The Lean action's audit checked 15 declarations under `SixTaxonRoot.Main`. All 31 declarations listed by `scripts/Audit.lean` use only `propext`, `Quot.sound`, and `Classical.choice`; see [lean-axioms.txt](lean-axioms.txt). |
| Independent Challenge synchronization | Copied definitions, all eleven theorem types, and Solution aliases match the library. |
| Independent symbolic calculation | The backward-Kolmogorov calculation matches all 25 split polynomials and both score factorizations. |
| Classifier checks | Exact checks pass for all three root placements, the central tie, and deterministic error certificates. |
| Clean comparator build | The CI step started with no `.lake` directory and rebuilt the Challenge and Solution under the comparator's sandbox. The Solution build completed 2,057 jobs. The current `scripts/compare_clean.sh` reproduces this clean-copy procedure. |
| Statement and permitted-axiom comparison | All eleven entries in `palomar/SixTaxonRoot/comparator.json` were accepted. |
| Independent `nanoda` kernel | Accepted at **15:53:08 UTC**. |
| Lean default kernel | Accepted at **15:53:15 UTC**. |

The comparator's final output was:

```text
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

The six Lean source modules, comparator configuration, toolchain, Lake
configuration, and dependency manifest were checked against the verified
commit and were unchanged when this record was written. The later verification
documentation does not alter the accepted statements or proofs.

## Reproduction

From the question directory:

```sh
cd lean
lake exe cache get
lake build
python scripts/sync_challenge_defs.py --check
python scripts/check_axioms.py
bash scripts/compare_clean.sh
```

The clean comparator requires Linux, bubblewrap, and the pinned Lean toolchain
with `nanoda_bin` available. It runs as an ordinary user and retains the normal
sandbox. The local managed executor blocked bubblewrap network-namespace
creation; the successful GitHub Actions job supplied the required environment.

The accepted mathematical statements concern the finite Kingman experiment
defined in `SixTaxonRoot/Defs.lean`. The continuous-time interpretation and
the published reduction for arbitrary taxon counts are background explained
in the paper. Kernel acceptance does not establish publication priority or
replace an independent review of the model's biological scope. The package
has not been submitted to Palomar.

## Earlier accepted snapshot

The same mathematical sources and theorem statements were first accepted at
[d9c3157195d64fba8aaaf9b5c9a931b2a72d9a6b](https://github.com/vltanh/phylogenetics-open-questions/commit/d9c3157195d64fba8aaaf9b5c9a931b2a72d9a6b),
in [job 141370186299](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270526954/job/141370186299).
Nanoda accepted at 14:17:27 UTC and Lean at 14:17:34 UTC. The current record
uses the later successful clean run, which also includes the reproduction helper.
