# Palomar handoff

**Status: Partial; source-reviewed, uncompiled research draft.** No upload or external submission has been performed. Maintainer review should confirm authorship and submission metadata before publication.

The archive `submission/palomar-submission.tar.gz` contains the paper, proof project, exact-arithmetic executable, literature and repository audit, official metadata schema, and a per-file SHA-256 manifest. It is rooted at `nipperess2013.4-unconditional-rarefaction/`; the Lean project is its `lean/` directory. Challenge, Solution, Comparator configuration, and metadata are under `lean/palomar/UnconditionalPD/`.

The independent Challenge imports only Mathlib and has 17 deliberate proof placeholders. Solution imports the project library and supplies all 17 matched statements. Comparator also explicitly compares all 19 shared definitions, copied under their original namespace. The project library and Solution contain no intentional admissions or custom axioms. These statements have been manually source-reviewed, not elaborated or kernel-checked.

## Integrity and executable reproduction

From the question directory:

```sh
(cd submission && sha256sum -c ARCHIVE.sha256)
sha256sum -c submission/SHA256SUMS
python3 checks/verify.py
python3 checks/source_check.py
python3 checks/package.py
```

## Formal validation before acceptance

Use the pinned toolchain and dependency manifest, then run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UnconditionalPD/comparator.json
```

The enforcing audit checks the declared theorem inventory and standard-axiom whitelist. Comparator uses the independent Challenge to check the submitted statements. Both checks remain unexecuted in this draft. Any elaboration repair should be reflected in the paper and mirrored via `python3 lean/scripts/sync_challenge.py --write`, followed by the source check and archive rebuild.

The result is restricted to a fixed known tree and iid original observations. Chao et al. (2015) already provide bootstrap unconditional variance; the generic disjoint-sample estimator is classical U-statistic theory. The specific claims for review are the branch-count formula, its correspondence to the unconditional mean-curve covariance target, and the sharp positive-tree estimability threshold.
