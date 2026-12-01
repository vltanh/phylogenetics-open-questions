# Complete taxon coverage and unrestricted clade support

**Question:** `burleigh2006.3` — missing-data-aware supertree bootstrapping (Burleigh, Driskell and Sanderson, 2006).

**Result:** For any prescribed rooted clade `C` with `2 ≤ |C| < n`, its full-gene-tree probability under an arbitrary tree-mixture law is universally identifiable from known, independent taxon concealment **if and only if complete loci have positive sampling probability**. An explicit pair of valid binary-tree laws agrees on the entire restricted-tree distribution on every proper subset and differs in this clade probability by `2^(1-n)`. A common-mixture construction moves the pair to `1/2 ± 2^(-n-1)`, yielding nearly opposite support for the specified completion-then-majority bootstrap as the resample size grows.

This is a structural partial answer to the original bootstrap programme. It does not identify an MSC species branch, calibrate an arbitrary bootstrap statistic, or claim the largest possible ambiguity. Prior parity constructions are credited; the proposed contribution is the prescribed-clade two-comb construction and the exact complete-coverage boundary. The literature review found no exact prior result, but does not certify priority.

## Deliverables

| Location | Contents |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Research draft and proofs |
| `lean/CompleteCoverage/` | Literal tree model, restriction proof, parity laws, universal criterion, centered witness, finite bootstrap bounds |
| `lean/palomar/CompleteCoverage/` | Independent Challenge/Solution, comparator config, v0.4 metadata and schema |
| `checks/verify.py`, `checks/results.json` | Independent exact rational enumeration of actual unordered trees and bootstrap checks |
| `checks/source-audit.json` | Snapshot/import/signature/placeholder audit |
| `docs/SELECTION_AND_REMAINING.md` | Prior-work screening, stopped route and next research tasks |
| `docs/FORMAL_REVIEW.md` | Statement correspondence and source review |
| `SUBMISSION.md` | Package entry points and remaining checking steps |
| `palomar-submission.zip`, `SHA256SUMS` | Deterministic review/submission bundle and file hashes |

## Verification status

- Exact Python checks passed **103 tree families**, covering all nontrivial clades for `n = 3, 4, 5, 6`, three clade sizes each for `n = 7, 8, 9`, and **7,153 complete restricted-distribution comparisons**. **160** exact binomial parameter cases also passed.
- The modular solution and independent Solution contain **zero proof holes and no added axioms**. The Challenge has nine intentional theorem placeholders.
- The independent files import only `Mathlib`; the snapshot script checks their definitions and theorem signatures against the source development.
- **Lean was not compiled or elaborated**, as requested. No kernel, axiom-dependency, Nanoda or Comparator execution is claimed. Source review and exact finite checks do not establish successful compilation.
- The supplied metadata follows the official `formalization.yaml` v0.4 schema. The package has not been submitted to or accepted by Palomar.

The toolchain is pinned to Lean `v4.37.0-rc1`; `lake-manifest.json` pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The root repository Apache-2.0 license is included.

## Reproduce without compiling Lean

From this directory:

```sh
python checks/verify.py --extended --output checks/results.json
python lean/scripts/package.py --check
```

After intentional source edits, regenerate the independent snapshots and final bundle:

```sh
python lean/scripts/package.py --zip
```

The paper uses ordinary LaTeX. Run `pdflatex` twice, directing temporary outputs outside the source tree. The original PDF was rendered and visually inspected page by page.

## Model and proof outline

Let `c` list the target clade and `d` its nonempty complement. A Boolean taxon assignment selects the first of two combs. The first comb orders `c` before `d`; the second orders `d` before `c`. They are joined at a binary root, suppressing empty children. Flipping a missing taxon's assignment leaves the restricted tree unchanged. The clade event is exactly an isolated assignment plus a subcube. Alternating parity weights cancel on every proper observation, but the isolated assignment leaves a nonzero clade contrast.

The formal `Law` has arbitrary real weights on a finite list of valid full trees. Its normalization and validity fields define an ordinary probability law; none assume observational equivalence or the conclusion. The unrestricted identification theorem constructs the two laws from the actual trees. Sufficiency selects full-mask records. The majority bounds derive both binomial moments by induction and then use a pointwise squared-error inequality.
