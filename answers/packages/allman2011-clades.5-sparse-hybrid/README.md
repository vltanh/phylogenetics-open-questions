# A sparse hybrid of clade frequencies and clade invariants

**Partial.** Lean, NanoDa and verified Con-Ron accepted all 33 original targets.

Question `allman2011-clades.5` asks for species-tree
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
A general finite-sample accuracy comparison with greedy consensus remains open. This is the source’s explicit finite-data objective; a single favorable example and generic consistency do not prove it. No new empirical benchmark is imposed. Noisy gene trees and correlated loci are further extensions.

## Run

```sh
python3 checks/infer.py checks/example.json --tolerance 1/100
python3 checks/verify.py
python3 lean/scripts/sync_package.py --check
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

## Standalone package

Build the pinned project with `lake build` from `lean/`. The [standalone archive](submission.zip) contains the manuscript, estimator, exact checks and proof project. Run `python3 checks/package_submission.py --check` to verify the archive and its hash.
