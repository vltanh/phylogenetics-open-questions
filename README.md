# Open questions in phylogenetics

Research drafts on the questions that the papers of the [Formal Phylogenetics catalogue](https://formal-phylogenetics.vltanh.me/#questions) pose. Each draft has a manuscript, a Lean formalization of its main results and independent computational checks. [Questions](questions.tsv) · [Drafts](drafts.tsv)

## The questions

The [question list](questions.tsv) gives every question the catalogue's papers pose, as their authors state them: the open problems a paper leaves and the further work it proposes, each read from the paper. A question is named by its paper's catalogue id and its place among that paper's questions, so `fischer2025-perfect.3` is the third question of Fischer et al. (2025). Each row gives the paper (hub, family, title, authors, year and link), whether the question is an open problem or further work, whether it is theoretical or experimental, the question and where the paper poses it, and what has become of it. A question is solved when a later published work settles it, claimed when a preprint or a draft here settles it, and partial when a case, a bound or a weaker form is settled; the row then says what is known and names the works that show it.

## The drafts

Each directory is named after the question it was written for, then its topic. [fischer2025-perfect.3-fixing-taxon-extremum](fischer2025-perfect.3-fixing-taxon-extremum/) proves the conjecture that question records. A draft that answers a question another draft leaves open is an extension of that draft and lives in its directory: [steel1995.1-fitch-minimum-support](steel1995.1-fitch-minimum-support/) holds the worst topologies and the dyadic constants that its paper leaves open.

Each draft's README links its manuscript, Lean sources and reproduction commands. The paper identifies the parts of the result proved in Lean, the arguments supplied in the text and any independent computational evidence. Where the literature answered a question before the draft, the paper credits the published answer and describes the extension examined here.

The [draft list](drafts.tsv) gives each draft's directory and title, the question it was written for, the questions it settles and those it advances, and its review. A draft is Verified when it answers its question in the scope recorded in the last column, and Partial when a case, range, bound or model is established and part of the question remains open. The list also names the Lean modules and representative declarations of each draft.

## Fourth hardness and approximation batch

[Research ledger](HARDNESS_ROUND4.md) · [Verification receipt](VERIFICATION_ROUND4.md) · [Palomar packages](PALOMAR_ROUND4.md)

This batch studies the bounded-subset median barrier for tree alignment,
the approximation behavior of rooted-triplet FastTree, and minimum shared
clusters of multifurcating trees. Its Lean files are source-reviewed,
uncompiled drafts. The catalogue distinguishes the scoped conclusions from
the remaining fixed-alphabet and general finite-size approximation questions.

## License

[Apache License 2.0](LICENSE).
