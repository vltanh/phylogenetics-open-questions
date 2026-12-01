# Palomar submission package

Use an isolated source snapshot. The research directory records its immutable submission coordinates in `SUBMISSION.json`; from an isolated Git checkout, `git rev-parse HEAD` gives the same full revision. The full monorepo contains unrelated older Lean files; its whole-repository source scan is not the intended submission.

## Submission fields

- Repository: `vltanh/phylogenetics-open-questions`
- Revision: the full 40-character snapshot commit SHA (`git rev-parse HEAD` in the isolated checkout)
- Selected project: `lean`
- Comparator configuration: `lean/palomar/MetricProjection/comparator.json`
- Metadata: `lean/palomar/MetricProjection/formalization.yaml`
- Licence: Apache-2.0, in the snapshot's root `LICENSE`

The snapshot retains the `docs/`, `checks/`, and `lean/` reference layout. The exact statements, assumptions, provenance, paper-to-Lean mapping, and remaining open cases are in the paper, README, Challenge, and metadata.

## Reproduce the checks

From the isolated snapshot root:

```sh
python .github/scripts/check_alignment_package.py .
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
bash ../.github/scripts/verify_alignment_comparator.sh
```

The Comparator helper preserves the submitted configuration and supplies a temporary configuration selecting the toolchain's NanoDa and con-ron checkers in addition to Lean's kernel. It requires Linux and bubblewrap. CI preserves the axiom audit and Comparator report as downloadable artifacts.

## Prepare another source snapshot

From the research monorepo root:

```sh
python .github/scripts/export_alignment_package.py kobayashi1998.2-metric-projection-bounds /tmp/kobayashi1998.2-metric-projection-bounds-submission
```

The destination must not already exist. This command copies source and paper files, adds the root licence and verification workflow, and excludes build caches. It does not modify Git refs or contact the registry.

The submission entry point is [submit.palomar-registry.org](https://submit.palomar-registry.org/). No registration has been made as part of this package preparation. Verification and preparation do not establish novelty or constitute human peer review.
