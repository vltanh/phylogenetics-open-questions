# A sparse hybrid of clade frequencies and clade invariants

**Partial — all 33 original targets compiled and accepted by Lean and NanoDa.**

Question [`allman2011-clades.5`](docs/source-question.json) asks for species-tree
inference that combines frequent clades with clade invariants. This package
implements that hybrid without enumerating subsets: group the observed clades
by their intersection with a candidate's complement and compare coordinate
ranges. It works at arbitrary finite taxon counts and always produces a
compatible rooted hierarchy.

## Results

- Exact equivalence between every original subset-sum invariant and the sparse
  bucket calculation; at most `K² n` coordinate additions for `K` observed
  clades on `n` taxa.
- A conservative conflict rule preserves compatible high-frequency anchors.
- Exact recovery when true clades are observed, false clades have sufficient
  invariant separation, and frequency/invariant errors are controlled.
- Sharp unit ℓ1 perturbation bound; literal per-tree score averaging; finite
  weighted moment calibration and independent-locus interpretation.
- An exact positive-branch MSC quartet where greedy returns `ab, cd`, while
  the hybrid returns the true `ab, abc` at tolerance `1/100`.

Original STAR already provides statistically consistent clade-frequency
inference ([Allman–Degnan–Rhodes 2013](https://doi.org/10.1089/cmb.2012.0101)).
This is not a first-existence claim. The sparse implementation of the authors'
proposed hybrid and its finite-error contract are the contribution pursued here.
A general finite-sample accuracy comparison with greedy consensus remains open. This is the source’s explicit finite-data objective; a single favorable example and generic consistency do not prove it. No new empirical benchmark is imposed. Noisy gene trees and correlated loci are further extensions. See [STATUS.md](STATUS.md) and [the audit](docs/RESEARCH.md).

## Run

```sh
python3 checks/infer.py checks/example.json --tolerance 1/100
python3 checks/verify.py
python3 lean/scripts/sync_package.py --check
python3 checks/audit_sources.py
```

The CLI accepts a JSON list of rooted binary gene trees (nested pairs of leaf
names), or a sparse table of rational clade frequencies. All gene trees must
contain the same taxon set. Frequencies are parsed as exact fractions. A
nonnegative tolerance is explicit: it controls both the `1/3 + tolerance`
anchor cutoff and the invariant acceptance cutoff. The output includes the
possibly unresolved Newick tree, admitted clades, diagnostic scores and
conflict removals. The tolerance is not an automatically calibrated confidence
level; the paper describes the model assumptions needed for calibration.

Example input format:

```json
{"taxa": ["a", "b", "c"], "trees": [[["a", "b"], "c"], [["a", "c"], "b"]]}
```

## Paper and formal scope

The manuscript is [docs/paper.tex](docs/paper.tex), with its rendered PDF in
`docs/paper.pdf`. [COVERAGE.md](COVERAGE.md) maps its six numbered results to
33 independent Challenge/Solution targets. The main theorem uses population
invariants on the **full** clade universe; a separate theorem proves that
empirical evaluation on observed support is identical. Population frequencies
are never silently truncated.

The source explicitly models finite clade sets, laminar tree hierarchies,
weighted tree indicators and the actual estimator. The MSC clade identities,
generic converse and high-frequency theorem are credited background inputs.
The continuous-time MSC construction, standard Hoeffding/Borel–Cantelli
application, Python refinement and full machine-cost model are not mechanized.

**The pinned build, target axiom audits and both Comparator kernels pass.** The enforcing whole-library audit checks 208 declarations with only standard axioms. All original theorem signatures, shared definitions and the Challenge are preserved. Proof and Comparator-interface repairs are recorded in [the verification report](docs/VERIFICATION.md). The implementation and Solution have no admitted
proofs or custom axioms; the Challenge contains the intended 33 holes.
Finite exact checks do not imply Lean elaboration or publication novelty.

## Palomar handoff

- Project: `allman2011-clades.5-sparse-hybrid/lean`
- Challenge/Solution: `palomar/SparseClades/`
- Comparator: `palomar/SparseClades/comparator.json`
- Metadata: `palomar/SparseClades/formalization.yaml`
- Pinned toolchain: Lean/Mathlib `v4.37.0-rc1`

To replay verification, run `lake env lean scripts/Audit.lean` and the configured
Comparator. See [SUBMISSION.md](SUBMISSION.md). This package is prepared for
validation/submission review; no external submission or acceptance is claimed.

## Submission archive and selection record

- [Submission archive](submission.zip), [payload manifest](submission-manifest.json), and [archive checksum](submission.zip.sha256).
- [Selection and priority](docs/SELECTION.md), including repository exclusions and literature answers.
- [Handoff instructions](SUBMISSION.md). Rebuild or verify the archive with `python checks/package_submission.py` or `python checks/package_submission.py --check`.
