# Theoretical open questions in phylogenetics

**Catalogue v2 infrastructure:** [specification](docs/CATALOGUE.md) · [contributing](CONTRIBUTING.md) · [citation](CITATION.cff). [Migration report](docs/MIGRATION.md) · [Questions JSON](questions/) · [Answers JSON and packages](answers/) · [Formalizations JSON](formalizations/) · [Relationships JSON](relationships/). The new JSON records preserve the legacy catalogue as of the pinned snapshot. Legacy statistics below are historical.

Ongoing research on theoretical questions from the [Formal Phylogenetics catalogue](https://formal-phylogenetics.vltanh.me/#questions) for which this project claims an answer. Draft packages collect manuscripts, Lean formalizations and independent checks. [Question catalogue](questions.tsv) · [Drafts](drafts.tsv) · [Open claimed PRs](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr+is%3Aopen+label%3AClaimed)

## Repository statistics

The catalogue and build figures use the repository tables on `main`. GitHub PR states and labels were checked on December 01, 2026 at 7:30 a.m. Central.

### Our claimed theoretical questions on `main`

Each question below is marked `theoretical` in the catalogue and appears in the `Settles` column of at least one repository draft. The table counts each question once, using its current catalogue status.

| Catalogue status | Questions | With references in `works` |
| --- | ---: | ---: |
| Solved | 35 | 31 |
| Claimed | 265 | 30 |
| Partial | 0 | 0 |
| Open | 0 | 0 |
| **Total** | **300** | **61** |

These claims cover 229 open problems and 71 further-work questions posed across 217 source papers. Of the 300 questions, 38 are linked to indexed PRs carrying both `Claimed` and `Literature`. 24 of those questions meet the catalogue’s `Solved` criterion. The `works` column includes published work and preprints. [Question catalogue](questions.tsv) · [Draft list](drafts.tsv) · [PR-to-question map](research/pull-requests/question-paths.tsv)

Across our drafts on `main`, **199 distinct theoretical questions are marked `Partial`** in the catalogue. Of these, 199 appear in a draft’s `Advances` column and 0 appear in `Settles`, as shown above.

A complete theorem can advance a compound question without answering every component. For example, the [balanced-history growth result](drafts/disanto2019-enumeration.1-balanced-history-asymptotics/docs/AUDIT.md) remains Claimed and Verified, while its catalogue entry remains Partial for the separate generating-method request.

### Draft packages and Lean on `main`

| Draft review | Packages |
| --- | ---: |
| Verified | 293 |
| Partial | 10 |
| Source-reviewed (uncompiled) | 2 |
| Draft (uncompiled) | 2 |
| Draft | 1 |
| **Total** | **308** |

| Latest recorded Lean check | Lake projects |
| --- | ---: |
| Passed build and target axiom audit | 274 |
| Passed build | 38 |
| Compilation failed | 0 |
| Timed out | 0 |
| **Total** | **312** |

The draft table counts packages that list at least one theoretical question in `Settles`. The Lean table counts projects belonging to those packages. One question may have several packages. [Draft list](drafts.tsv) · [Lean build inventory](research/pull-requests/lean-build-audit.tsv)

### Our claimed theoretical PRs on GitHub

The table counts PRs opened by the repository owner that address theoretical questions and carry the `Claimed` label. The additional labels can overlap.

| Label | Open | Merged | Closed without merge | Total on GitHub | Current revision indexed on `main` |
| --- | ---: | ---: | ---: | ---: | ---: |
| **All `Claimed` PRs** | **3** | **200** | **7** | **210** | **210** |
| Also `Literature` | 1 | 43 | 3 | 47 | 47 |
| Also `Partial` | 1 | 0 | 0 | 1 | 1 |
| Also `Duplicated` | 0 | 4 | 7 | 11 | 11 |

All 3 open claimed PRs have their current revisions indexed on `main`. A PR can address more than one question. [Claimed PRs](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr+label%3AClaimed) · [PR index on `main`](research/pull-requests/pull-requests.tsv)

PR #31 is a mixed package: its verified historical Waterman answer is `Literature`, its own extensions are `Claimed`, and its remaining partial questions keep the PR open.

Across our theoretical PRs, **357 carry the `Partial` label**. Of those, 355 are open, 2 are merged, and all 357 have their current revisions indexed on `main`. [Partial PRs](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr+label%3APartial)

## The questions

Filter the [question catalogue](questions.tsv) to `kind = theoretical` and match the question `id` to `Settles` in the [draft list](drafts.tsv) to find claims on `main`. An ID follows the paper's catalogue ID and the question's position in that paper. For example, `fischer2025-perfect.3` is the third question of Fischer et al. (2025). The catalogue records the source, the question as posed, its status and any supporting work. `Solved` means we verified that a published result answers the original question in full. `Claimed` records a proposed complete answer, including complete answers verified in our unpublished drafts. `Partial` records a case, bound or weaker form of the result.

The [question directory index](questions/directories.tsv) gives the repository
path for each open or partially answered question. A question with a dedicated
research package uses its directory under [drafts/](drafts/). Other questions
have a catalogue page under [questions/](questions/) with the question, its source
and any related drafts.
Refresh these pages and the index after editing the lists.

```sh
python3 tools/scripts/sync_question_directories.py
```

## The drafts

Draft packages are under [drafts/](drafts/), with one directory for each question that has research in the repository. Alternative approaches and revisions live under that question. The [pull request map](research/pull-requests/question-paths.tsv) links the original PR paths to their current package paths. Repository-wide research notes are under [research/notes](research/notes/) and shared reproduction tools are under [tools/](tools/). A package keeps the notes and scripts used to reproduce its results.

Each directory is named after the question it was written for, then its topic. [fischer2025-perfect.3-fixing-taxon-extremum](drafts/fischer2025-perfect.3-fixing-taxon-extremum/) proves the conjecture that question records. A draft that answers a question another draft leaves open is an extension of that draft and lives in its directory: [steel1995.1-fitch-minimum-support](drafts/steel1995.1-fitch-minimum-support/) holds the worst topologies and the dyadic constants that its paper leaves open.

Each draft's README links its manuscript, Lean sources and reproduction commands. The paper identifies the parts of the result proved in Lean, the arguments supplied in the text and any independent computational evidence. Where the literature answered a question before the draft, the paper credits the published answer and describes the extension examined here.

The [draft list](drafts.tsv) gives each draft's directory and title, the question it was written for, the questions it settles and those it advances, and its review. A draft is Verified when it answers its question in the scope recorded in the last column, and Partial when a case, range, bound or model is established and part of the question remains open. The list also names the Lean modules and representative declarations of each draft.

## License

[Apache License 2.0](docs/LICENSE).
