# Catalogue v2 migration

The migration uses the independent records and assessment model from [PR #584](https://github.com/vltanh/phylogenetics-open-questions/pull/584) and the import from [PR #585](https://github.com/vltanh/phylogenetics-open-questions/pull/585). It carries over the attribution, citation, source preservation and generated index requirements from [PR #575](https://github.com/vltanh/phylogenetics-open-questions/pull/575). The published source snapshot is [f1b72f26a](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719).

| Records | Count |
| --- | ---: |
| Questions | 6,598 |
| Answers | 1,771 |
| Question–answer relationships | 1,895 |
| Lean projects | 834 |
| Answer records linked to a preserved package | 830 |
| Top-level package trees preserved | 770 |
| GitHub PRs in the label snapshot | 670 |

The [package map](package-map.tsv) locates each archived package and mapped variant at its v2 path. Three exploratory checkpoints are listed with their original scope and no answer ID. The `answers/packages/` tree matches the pinned `drafts/` Git tree exactly. Historical proof receipts, author bylines, automation disclosures and Palomar records remain available with their original revisions.

## Labels and scope

The [PR audit](pr-label-audit.tsv) records one row per GitHub PR visible at the December 1, 2026 snapshot. Each row gives the live labels, archived and live heads, mapped question scope, and the result of the metadata comparison. For 654 indexed PRs this comparison uses the package and question tables. Six live heads differ from the indexed revision. The audit includes live metadata for sixteen later PRs whose packages fall outside the pinned source. Read [individual scope decisions](../tools/catalogue/classification/decisions.json) for exceptions and their evidence. An imported scope or a recorded label is provisional where the audit calls for review. A proposed GitHub label correction has its own reason in the audit.

- PR #581 retains the complete unpublished all-rate Yule monotonicity claim. Li's cited subcritical theorem covers a smaller range.
- PR #134 has a verified partial FastMulRFS package. Its absolute-threshold counterexample leaves signal-relative thresholds and globally homogeneous rates open.
- PRs #576, #577, #580 and #592 each have a published resolution and a separate unpublished extension.
- PR #605 contains a literature result for arbitrary degrees and a claimed closed count for binary trees.
- PRs #601 and #645 point to precise published resolutions. The answers and evidence are recorded as candidates for catalogue acceptance pending fidelity review.

Legacy question statuses, including earlier literature acceptances, are carried forward as dated historical records. The initial migration created zero new mathematical reviews, fidelity assessments or kernel verifications. Historical build and axiom-audit results stay linked to their original sources. GitHub PR labels were read to make this audit.

## Compatibility and verification

Root `drafts/`, `research/`, existing question pages, TSVs and workflow paths remain available during the transition described in #585. They support open PRs and consumers that still use the older paths. Use the JSON collections for new catalogue records and the package map for preserved artifacts. A prior Palomar registration still points to its registered commit and directory. Some package reproduction commands refer to the legacy layout. Use the pinned source when reproducing those commands.

Run the following from the repository root. The snapshot check uses the pinned Git objects above and the [archived #585 tree](https://github.com/vltanh/phylogenetics-open-questions/tree/c0d48863456414f03ae3e837c29391ecea887e50).

```sh
python -m pip install -r tools/catalogue/requirements.txt
python tools/catalogue/validate.py
python tools/catalogue/test_model.py
python tools/catalogue/audit_migration.py
```

The [machine-readable report](../tools/catalogue/migration-report.json) gives the exact counts. Snapshot replay checks record IDs and literal TSV fields, the package tree audit checks Git objects and working files, and the schema validator checks current references and assessment metadata.

Three representative packages built from their new paths under Lean 4.37.0-rc1. Their existing library and Solution audits passed for 888 DCM2 bounded-degree parsimony declarations, 289 Rogers and symmetry spectrum declarations, and 191 directed Fitch completion declarations. These runs check migration compatibility. The assessment collections remain empty.
