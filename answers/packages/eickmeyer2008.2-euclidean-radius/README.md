# Exact Euclidean safety radii of neighbor joining

Question **`eickmeyer2008.2`** asks for the Euclidean safety radius of NJ beyond five taxa. This package proves an exact six-taxon result and corrects the five-taxon normalization in the source.

With one coordinate per unordered pair and shortest true internal edge normalized to one:

| Reference tree | Squared radius | Radius |
|---|---:|---:|
| Five taxa | 4/3 | 2/√3 |
| Six-taxon caterpillar | 16/11 | 4/√11 |
| Six-taxon three-cherry tree | 16/9 | 4/3 |

Every NJ run returns the true topology strictly inside the corresponding ball. Explicit rational errors on its boundary admit wrong complete NJ runs, so the constants are sharp. Pendant lengths are arbitrary positive numbers; the input can be any nonnegative dissimilarity, with no triangle-inequality requirement.

Eickmeyer et al. (2008), Equation (4) and Theorem 4.2, print a five-taxon radius of 1/√3. Under their stated unordered-pair convention, the final quartet gap is **2β**, with squared normal norm 3, yielding **2/√3**. The result and boundary witness here are independent of that printed calculation.

## Scope and status

The pinned Lean build and standard-axiom audit passed for 597 declarations, including all 14 Solution targets. Lean, NanoDa and verified con-ron accepted all 14 targets through Comparator. The radius for seven or more taxa remains open.

The formal model uses the literal NJ Q-criterion, standard reduction, every pair-choice trace, and bit-mask output splits. It quantifies over all real edge and error coordinates in the canonical split models. Binary tree shape classification and relabelling identify those canonical forms with every five-/six-taxon binary tree, as explained in the paper; no general graph datatype is imported. Lean checks the rational certificates on their relevant trace prefixes and proves that each witness extends to its full trace. The real separation proof is an explicit sum-of-squares calculation.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: self-contained draft, explicit boundary vectors, and source comparison.
- `lean/NJRadius/Defs.lean`: canonical metrics, actual NJ transitions/traces, safety and rational-certificate predicates.
- `lean/NJRadius/Linear.lean`: the real sum-of-squares separation argument.
- `lean/NJRadius/Certificates.lean`: generated sparse rational certificates.
- `lean/NJRadius/Coverage.lean` and `lean/NJRadius/Coverage/`: checked prefix extension and finite certificate coverage.
- `lean/NJRadius/Main.lean`: complete finite coverage, first-selection bounds, literal counterexamples, and greatest safe squared-radius statements.
- `lean/palomar/NJRadius/`: independent Challenge, Solution, comparator configuration and v0.4 metadata.
- `checks/`: deterministic certificate generation and an independent literal NJ replay.
- `RESEARCH.md`: selection, exclusions, sources, parked routes and remaining question.

## Paper–Lean correspondence

| Paper result | Lean declaration |
|---|---|
| Theorem 1, five taxa | `NJRadius.five_radius` |
| Theorem 1, six-taxon caterpillar | `NJRadius.caterpillar_radius` |
| Theorem 1, balanced six-taxon tree | `NJRadius.balanced_radius` |
| Lemma 2, five-taxon first selection | `NJRadius.first_five_lower` |
| Lemma 2, caterpillar first selection | `NJRadius.first_caterpillar_lower` |
| Lemma 2, balanced first selection | `NJRadius.first_balanced_lower` |
| Separation inequality | `NJRadius.separation`, `NJRadius.certificate_lower_bound` |
| Complete finite coverage used by Theorem 1 | `five_coverage`, `caterpillar_coverage`, `balanced_coverage` |
| Explicit boundary vectors and complete wrong traces | `five_witness`, `caterpillar_witness`, `balanced_witness` |

Every listed target appears independently in Challenge and Solution with exactly the same type. The Challenge imports Mathlib only; its canonical definitions and rational data are copied literally from the implementation. Only Challenge contains intentional proof holes.

## Verification performed

The exact checker passed **1,900 trace cases**, including **1,869 incorrect traces**, and compared **57,310 selection rows** with an independent direct implementation of NJ. It verified nine literal-graph boundary/near-boundary runs and enumerated all 15 five-taxon and 105 six-taxon labelled binary trees to check the shape classification. No floating-point solver is used by the committed checks.

```sh
python3 checks/generate.py
python3 checks/generate_coverage.py --check
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
```

Run the pinned build and axiom audit from the Lean project.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib are pinned at `v4.37.0-rc1`; the reference layout's dependency manifest is included. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Palomar coordinates

Repository: `vltanh/phylogenetics-open-questions`.

Branch: `research/distance-eickmeyer2008-radius-20261129`.

Archive project: `eickmeyer2008.2-euclidean-radius/lean`. Catalogue project: `answers/packages/eickmeyer2008.2-euclidean-radius/lean`.

Comparator: `palomar/NJRadius/comparator.json`.

Metadata: `palomar/NJRadius/formalization.yaml`.

Use the immutable reviewed commit recorded in the PR for submission. There are **14 exported targets**. The package is prepared for review and validation; no submission has been made.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents derived the results, wrote the draft and Lean sources, constructed exact checks, and performed source review. No person has checked the proof line by line. Prior NJ algorithms, cone methods and robustness results are credited in the paper. Novelty remains provisional pending specialist review.

Apache-2.0; see `LICENSE`.

## Downloadable submission bundle

[`submission.zip`](submission.zip) contains this complete question directory, including the paper,
proof draft, independent Challenge/Solution, metadata and reproducibility checks. The archive's
project path is `eickmeyer2008.2-euclidean-radius/lean`.
[`submission-manifest.json`](submission-manifest.json) records every source-file SHA-256, and
[`submission.sha256`](submission.sha256) records the archive checksum. Rebuild and verify every
archived byte with `python checks/package_submission.py`.

[`REVIEW.md`](REVIEW.md) records the independent review and validation limits. The bundle is
prepared for submission; it has not been submitted to Palomar or externally reviewed.
