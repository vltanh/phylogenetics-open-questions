# Open questions in phylogenetics

Research drafts on the questions that the papers of the [Formal Phylogenetics catalogue](https://formal-phylogenetics.vltanh.me/#questions) pose. Drafts document the scope of their manuscripts, Lean formalizations and independent checks. [Questions](questions.tsv) · [Drafts](drafts.tsv)

## Repository statistics

The catalogue and build figures come from `main` at `c586c309`. GitHub PR states and labels were checked on November 30, 2026 at 8:45 p.m. Central.

### Questions on `main`

| Catalogue status | Questions | With references in `works` |
| --- | ---: | ---: |
| Open | 5,337 | 0 |
| Partial | 715 | 560 |
| Claimed | 230 | 58 |
| Solved | 316 | 278 |
| **Total** | **6,598** | **896** |

The catalogue covers **1,691 source papers** in 9 subject hubs and 53 topic families. It records 2,197 open problems and 4,401 further-work proposals. Across both groups, 4,527 questions are theoretical and 2,071 are experimental. All 6,052 open or partial questions have a directory. Of those, 462 use a dedicated research directory and 5,590 have a catalogue page. The `works` column includes publications and preprints for both full and partial results. [Question list](questions.tsv) · [Question directory index](questions/directories.tsv)

### Draft packages and Lean on `main`

| Draft review | Packages |
| --- | ---: |
| Verified | 264 |
| Partial | 163 |
| Build pending | 308 |
| Source-reviewed (uncompiled) | 4 |
| Draft (uncompiled) | 3 |
| Draft | 2 |
| **Total** | **744** |

| Latest recorded Lean check | Lake projects |
| --- | ---: |
| Passed build and target axiom audit | 373 |
| Passed build | 63 |
| Compilation failed | 262 |
| Timed out | 18 |
| Not yet run | 37 |
| **Total** | **753** |

The question catalogue links to drafts for 767 questions, and a question can have multiple packages. The build inventory records **436 passing projects** based on the latest recorded check. [Draft list](drafts.tsv) · [Lean build inventory](research/pull-requests/lean-build-audit.tsv)

### GitHub pull requests

| GitHub label | Open | Merged | Closed without merge | Total on GitHub | Current revision indexed on `main` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Claimed` | 62 | 145 | 7 | 214 | 211 |
| `Partial` | 356 | 2 | 0 | 358 | 358 |
| `Literature` | 18 | 29 | 3 | 50 | 48 |
| `Duplicated` | 0 | 4 | 7 | 11 | 11 |
| No label | 0 | 2 | 0 | 2 | 2 |
| **All distinct PRs** | **418** | **149** | **7** | **574** | **570** |

A PR can have several labels. The `Literature` label on the 48 indexed PRs maps to 40 distinct catalogue questions. Of the 418 open PRs, 353 are marked as drafts on GitHub. The PR index on `main` records the current revision of 414 open PRs, all 149 merged PRs, and all 7 PRs closed without merge. Four open PRs were pending intake at the time of this snapshot. The numbered source archive holds 20,192 files. [GitHub pull requests](https://github.com/vltanh/phylogenetics-open-questions/pulls) · [PR index on `main`](research/pull-requests/pull-requests.tsv) · [PR-to-question map](research/pull-requests/question-paths.tsv)

## The questions

The [question list](questions.tsv) gives every question the catalogue's papers pose, as their authors state them: the open problems a paper leaves and the further work it proposes, each read from the paper. A question is named by its paper's catalogue id and its place among that paper's questions, so `fischer2025-perfect.3` is the third question of Fischer et al. (2025). Each row gives the paper (hub, family, title, authors, year and link), whether the question is an open problem or further work, whether it is theoretical or experimental, the question and where the paper poses it, and what has become of it. `Solved` indicates that the catalogue accepts a complete answer from the literature or a verified draft. `Claimed` records a proposed complete answer. `Partial` records a case, bound or weaker form of the result. The row records what is known and links to supporting work when available.

The [question directory index](questions/directories.tsv) gives the repository
path for each open or partially answered question. A question with a dedicated
research package uses its directory under [drafts/](drafts/). Other questions
have a catalogue page under [questions/](questions/) with the question, its source
and any related drafts. See [paralign.1](questions/paralign.1/) for an example.
Refresh these pages and the index after editing the lists.

```sh
python3 tools/scripts/sync_question_directories.py
```

## The drafts

Draft packages are under [drafts/](drafts/), with one directory for each question that has research in the repository. Alternative approaches and revisions live under that question. The [pull request map](research/pull-requests/question-paths.tsv) links the original PR paths to their current package paths. Repository-wide research notes are under [research/notes](research/notes/) and shared reproduction tools are under [tools/](tools/). A package keeps the notes and scripts used to reproduce its results.

Each directory is named after the question it was written for, then its topic. [fischer2025-perfect.3-fixing-taxon-extremum](drafts/fischer2025-perfect.3-fixing-taxon-extremum/) proves the conjecture that question records. A draft that answers a question another draft leaves open is an extension of that draft and lives in its directory: [steel1995.1-fitch-minimum-support](drafts/steel1995.1-fitch-minimum-support/) holds the worst topologies and the dyadic constants that its paper leaves open.

Each draft's README links its manuscript, Lean sources and reproduction commands. The paper identifies the parts of the result proved in Lean, the arguments supplied in the text and any independent computational evidence. Where the literature answered a question before the draft, the paper credits the published answer and describes the extension examined here.

The [geometry research record](research/notes/geometry-priorities.md) explains the selection of four parallel geometry problems, the results developed, the formal boundaries, and the candidates deferred after screening.

The [draft list](drafts.tsv) gives each draft's directory and title, the question it was written for, the questions it settles and those it advances, and its review. A draft is Verified when it answers its question in the scope recorded in the last column, and Partial when a case, range, bound or model is established and part of the question remains open. The list also names the Lean modules and representative declarations of each draft.

[Pre-2000 theoretical questions](research/notes/PRE2000.md) records the selection priorities,
results, and verification boundaries for the Gusfield (1991), Tuffley and Steel
(1997), and Ukkonen (1985) batch.

[GDL research priorities and new results](research/notes/GDL_ROUND2.md) records three parallel investigations of questions from 2008–2011, their precise models, reproducible checks and remaining work.

The [statistics research pass](research/notes/STATISTICS_RESEARCH.md) records the selection, verification and remaining work for three statistics drafts.

The [second gene-tree research round](research/notes/GENE_TREE_ESTIMATION_ROUND2.md) records three new packages, the selection rationale, prior-work exclusions, and verification boundaries.

The [third gene-tree research round](research/notes/GENE_TREE_ESTIMATION_ROUND3.md) adds a fixed-penalty consensus hardness dichotomy, arbitrarily accurate parsimony reconstruction at the critical branching value, and sharp error-propagation bounds for standard neighbor joining. Its ledger records the remaining formalization and statistical boundaries.

The [second identifiability batch](research/notes/IDENTIFIABILITY_ROUND2.md) adds three research
packages and a parked checkpoint. All three Lean packages passed the pinned
build, axiom audit, and Comparator replay. Each package states its precise
formalization boundary.

The [third hardness batch](research/notes/HARDNESS_ROUND3.md) contains three packages. All three pinned Lean builds, axiom audits and Comparator replays passed. The [verification receipt](research/notes/VERIFICATION_ROUND3.md) records the checks, and the [Palomar index](research/notes/PALOMAR_ROUND3.md) links the submission archives.

The [second species-tree round](research/notes/SPECIES_TREE_ROUND2.md) records three verified Lean packages, their selection, literature corrections, and the independent checks.

The [third species-tree research batch](research/notes/SPECIES_TREE_ROUND3.md) records the verified MRP, SDM, and clade-summary STAR packages and the remaining mathematical questions.

The [third gene-family evolution batch](research/notes/GDL_ROUND3.md) records verified packages for fixed-speciation reconciliation, labelled RF distance and optimal removal sets.

The [second hardness batch](research/notes/HARDNESS_ROUND2.md) records four verified Lean packages, the reductions proved in Lean, and the remaining manuscript arguments.

## Fourth hardness and approximation batch

[Research ledger](research/notes/HARDNESS_ROUND4.md) · [Verification receipt](research/notes/VERIFICATION_ROUND4.md) · [Palomar packages](research/notes/PALOMAR_ROUND4.md)

This batch studies the bounded-subset median barrier for tree alignment,
the approximation behavior of rooted-triplet FastTree, and minimum shared
clusters of multifurcating trees. All three pinned Lean builds, axiom audits and Comparator replays passed. The catalogue distinguishes the scoped conclusions from
the remaining fixed-alphabet and general finite-size approximation questions.

The [combinatorics research record](research/notes/COMBINATORICS_NEW_RESULTS.md) describes the verified missing-data separator, overlap-LCA witness, and rational Colless obstruction formalizations.

The [triplet hardness and alignment trace batch](research/notes/HARDNESS_TRIPLETS_AND_TRACES.md) includes the common displayed tree formalization. All three pinned builds, axiom audits and Comparator replays passed. The [Palomar index](research/notes/PALOMAR_HARDNESS_ROUND2.md) links the verified source archives.

The [identifiability and estimation batch](research/notes/IDENTIFIABILITY_ESTIMATION_RESEARCH.md) contains verified packages for quartet overlap, finite-block switching, extra-leaf invariants, and strand-symmetric fibres.

The [second combinatorics batch](research/notes/COMBINATORICS_ROUND2.md) contains verified packages for frequency-filtered haplotyping, generator enumeration, and finite B₂ variance.

## License

[Apache License 2.0](docs/LICENSE).
