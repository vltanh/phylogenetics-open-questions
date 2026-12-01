# Repository layout migration

**Status: planned; no package move or deletion is performed in this PR.**

The aim is a small root with contributor-attributed research claims, not a batch research archive. Preserve mathematical content, authorship, verification evidence, old citation links and immutable external submissions. The current baseline before the citation/contribution PR is [6d2387c174460d5343834394eb4a27be19db177e](https://github.com/vltanh/phylogenetics-open-questions/tree/6d2387c174460d5343834394eb4a27be19db177e); use the actual latest main commit when executing the migration.

## Target structure

The normative per-package tree is in [CONTRIBUTING.md](CONTRIBUTING.md). At the root the long-term structure is:

```text
questions.tsv
questions/<question-id>/README.md
contributors.tsv
answers.tsv
answers/<question-id>/<claim-id>/
tools/{scripts,templates,checks}/
.github/
README.md, CITATION.cff, CONTRIBUTING.md, CONTRIBUTORS.md, AGENTS.md
LICENSE, LICENSING.md
```

There will be no root `research/` or `drafts/`, no duplicate PR snapshot trees, no separate batch research status notes outside individual claims, and no generic Draft/Verified review state. Root `tools/` contains reusable tooling only; problem-specific computations, logs and notes belong to the claims they support.

## Map current paths and evidence

| Current location | Destination or retention strategy |
| --- | --- |
| drafts/<question>-<topic>/ | answers/<question-id>/<claim-id>/; preserve all unique proofs, source, data and artifacts. |
| Nested variants | Distinct claims for independent mathematical approaches or claimants; preserve revisions of the same claim and their immutable source history. |
| drafts.tsv | answers.tsv, generated from claim.json plus contributor register; retain old scope and verification information in claim records. |
| questions.tsv, questions/directories.tsv | Keep catalogue IDs and question statuses; replace path-valued legacy answer references with stable claim IDs. Generate deterministic question pages and links from the catalogue plus claim index; directory index becomes redundant. |
| research/pull-requests/question-paths.tsv | Import actual PR/commit and old path into each relevant claim's provenance; keep a temporary relocation map during validation. |
| research/pull-requests/lean-build-audit.tsv | Import the actual dated/check-revision evidence into each relevant claim's VERIFICATION.md; preserve failed, unrun, superseded and successful checks distinctly. |
| research/pull-requests/pull-requests.tsv and numbered snapshots | Preserve PR URLs, merge bases, heads and useful provenance in claim records. Replace redundant in-tree copies with immutable Git/PR links only after confirming source reachability and retaining unique material. |
| research/notes/ | Integrate substantive mathematical notes, verification output and unique submission records into their corresponding claims. Cross-claim tooling belongs in tools/; obsolete round summaries remain accessible through the frozen pre-migration commit. |
| tools/checks/, tools/scripts/ | Retain reusable validators and checkers; relocate one-off research code and certificates to claim-local checks/. Update all path references. |
| docs/LICENSE | Use the identical root LICENSE; remove the redundant old path only when all links and relevant tooling are updated. |
| Existing docs/paper.tex, paper.pdf and supporting files | paper/paper.tex, paper/paper.pdf, paper/references.bib and local inputs; preserve nonpaper audit notes in VERIFICATION.md or claim-local checks/. Do not rewrite proof content merely to change directories. |

## Execute as a dedicated migration PR

1. Freeze a full latest-main commit and inventory packages, variants, tables, PR heads/merge bases, dependency paths, build/axiom audit data and Palomar registrations. Ensure each source revision is accessible. No history rewriting. Coordinate with open PR authors/maintainers to avoid losing unmerged work.
2. Produce an explicit mapping of old path to new stable claim ID and path. Use the legacy primary question ID and the current contributor register; recover multiple distinct claims from variants or unique archived PR content. Mark unresolved attribution or mapping conflicts for manual review; never silently assign novelty or verification. Existing claims initially name the responsible claimant The-Anh Vu-Le; retain the actual author/AI roles supported by each package.
3. Move packages and add claim.json, README/verification records. For legacy coverage use exact original source and index evidence; a scoped partial result stays partial even if its formal theorem is checked. A statement-only contribution is not an answer. Translate old review labels into evidence fields only when supported by actual records; otherwise mark evidence unknown. Preserve published-solution citations separately.
4. Run `python3 tools/scripts/index_claims.py` to build answers.tsv from the new manifests and `python3 tools/scripts/index_claims.py --check` to detect stale indexes; update questions.tsv crosslinks and generator, regenerate question pages, and update all workflows, scripts, package configuration, README links, external catalogue consumers and relative imports. Search tracked text for stale paths; historical pinned URLs are intentionally retained and documented. Update package paper paths and citation records.
5. Check every old package, variant, and indexed PR against the mapping. Compare payload file hashes where bytes are intended to stay unchanged; identify all deliberate text edits. Verify that each old question association and stronger prior status remains represented, and that no unique proof, computation, reviewer or source is lost. Record exact coverage and exceptions.
6. Rebuild representative projects and any whose build-relative paths changed; run the catalogue/manifest checks, relevant CI, paper renders and link validation. Preserve previous verification outcomes at their original commit, and record new results separately. A successful run on one package is not evidence for the others.
7. Only then remove root research/, drafts/, obsolete generated tables and redundant copies. Keep immutable links to the frozen old commit in the migration PR. Rebase or redirect outstanding research PRs to new claim homes without losing their original history.

## External registrations and citations

Palomar registers a repository, full commit SHA, project directory and Comparator configuration path. Its [versioning policy](https://palomar-registry.org/about) requires later ordinary versions of the same registration to retain the same repository, project directory and Comparator path. Moving the current package therefore does not move a prior registry entry. Keep old Palomar IDs, version URLs, SHA and path in each claim record. Consult the registry before trying to update an existing entry at a new path; use an authorized compatible export/new entry only if appropriate. Do not mark a relocated package as newly registered or verified solely because its historical version was.

Before any new registry submission, check the current whole-repository size and Lean-source constraints, single root license and matching formalization metadata; a large monorepo can fail preflight independently of its selected Lean project.

## Acceptance criteria

- Every retained research contribution has a unique stable claim ID and named responsible claimant.
- No loss of source proofs, variants, credits, PR provenance, check results or submission records.
- No root research/ or drafts/ after migration; no new generic Draft status.
- The generated index and question links are consistent; package and workflow path checks pass.
- Published and registered versions remain accessible at immutable historical references.
- The project-wide licensing decision is handled separately, with rights and registry compatibility checked.

Do not merge a mechanical path-only rename before these conditions are met. This design PR adds the contributor register, package specification, templates and validation tooling, while keeping the existing physical repository intact.
