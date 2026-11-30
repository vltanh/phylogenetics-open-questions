# Open questions in phylogenetics

Research drafts on the questions that the papers of the [Formal Phylogenetics catalogue](https://formal-phylogenetics.vltanh.me/#questions) pose. Drafts document the scope of their manuscripts, Lean formalizations and independent checks. [Questions](questions.tsv) · [Drafts](drafts.tsv)

## The questions

The [question list](questions.tsv) gives every question the catalogue's papers pose, as their authors state them: the open problems a paper leaves and the further work it proposes, each read from the paper. A question is named by its paper's catalogue id and its place among that paper's questions, so `fischer2025-perfect.3` is the third question of Fischer et al. (2025). Each row gives the paper (hub, family, title, authors, year and link), whether the question is an open problem or further work, whether it is theoretical or experimental, the question and where the paper poses it, and what has become of it. A question is solved when a later published work settles it, claimed when a preprint or a draft here settles it, and partial when a case, a bound or a weaker form is settled; the row then says what is known and names the works that show it.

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
