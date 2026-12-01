# Registry migration and historical records

The canonical registry is per-question JSON with nested answer records. The migration source is [commit 91309e9b35fd394be8c7cc32707f13e91699ea13](https://github.com/vltanh/phylogenetics-open-questions/tree/91309e9b35fd394be8c7cc32707f13e91699ea13).

## Completed migration

- Imported 6,598 question records and 756 answer records. Retained catalogue IDs, statements, source references, existing statuses, related-work text, PR associations and all indexed Lean build inventory rows.
- Moved all 693 root research-package trees into `questions/<question-id>/answers/<answer-id>/payload/`. Every relocated Git tree hash matched its original tree exactly. Nested variants remain in their preserved parent payload, with their own answer metadata and a repository-relative location.
- Generated question pages and historical answer wrappers. Removed the redundant root `drafts/`, `research/`, TSV catalogue indexes and batch-specific CI/tools from the current checkout. The source commit preserves all old paths, original files, scripts, PR snapshots, research notes and other records.
- Retained Apache-2.0 and all original notices in relocated packages. No external work was relicensed.

The [import](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46667986422) and [relocation](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46669274925) workflows succeeded. The [history record](history.json) maps every original root package to its new path.

## Reproducibility and limits

Historical packages were moved **without rewriting their content**. Their internal root-relative links, CI commands or build configuration may still expect the original layout. For exact historical reproduction, check out the immutable source commit or the original recorded PR/Palomar revision. This migration did not rebuild hundreds of Lean projects or audit each manuscript's byline and source fidelity. Historical labels and build inventory are retained in answer metadata, not reclassified as freshly verified. Published works listed as related literature were not automatically promoted into complete answers.

Existing Palomar registrations refer to their original immutable commits and paths; the relocation does not change those registrations or claim new registration. New packages follow the current canonical layout in CONTRIBUTING.md.

Existing open research PRs and external consumers of the removed TSVs or old paths need to adopt the new structure. Reconcile changes against the question and answer records, retaining the original PR/commit provenance and checking all affected links and builds. The separate Formal Phylogenetics catalogue website and external automation were not modified by this migration.

## Tooling

`tools/registry.py validate` checks schema, contributor references, coverage, locations and evidence structure. `tools/registry.py index --output /tmp/phylogenetics-index.json` generates the complete JSON index on demand. `tools/registry.py render` generates or refreshes question pages without overwriting hand-authored pages. The one-time import and relocation code remains available for reproducibility; execute it only on an appropriate historical migration checkout, not on the completed registry. All legacy snapshots remain accessible through Git history.

Apache-2.0 remains the repository license; external answers retain their own terms.
