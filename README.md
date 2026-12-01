# Theoretical open questions in phylogenetics

This is the open-question and research-claim registry of [Formal Phylogenetics](https://github.com/formal-phylogenetics), the umbrella project for formal mathematical research in phylogenetics. The [project catalogue](https://formal-phylogenetics.vltanh.me/) includes literature and questions; this repository collects precise statements, claimed answers, proofs, algorithms, counterexamples, formalizations, and their evidence.

The claims belong to their named human contributors, not automatically to the project as a whole. An included claim need not have been peer-reviewed, checked by a human, or verified in Lean. Its coverage, review and mechanical verification are separate facts.

## Find questions and answers

- [Question catalogue](questions.tsv): source, exact question ID, statement, current question status and supporting work.
- [Current answer index](drafts.tsv) and [question-directory index](questions/directories.tsv): existing packages and their scopes of verification.
- [Open and closed research PRs](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr): history and additional contributions.
- [Contributor register](contributors.tsv): the human contributors responsible for research claims.

The catalogue uses **Open**, **Partial**, **Claimed**, and **Solved**. Partial means at least one part of the original question remains open; Claimed means a contributor proposes a complete answer; Solved means a published answer has been checked against the original question. These are question-level statuses, not ratings of individual contributions.

The [December 1, 2026, 5:35 a.m. Central snapshot](https://github.com/vltanh/phylogenetics-open-questions/blob/da454920c340d33764dcde6ef7983a4ea449b226/README.md#repository-statistics) records 297 theoretical questions with proposed or published complete answers in the repository: 33 Solved and 264 Claimed. Another 200 theoretical questions are marked Partial and have associated work. Among 309 Lake projects associated with the complete-answer packages, 271 had passed the build and target axiom audit and 38 had passed the build. These are historical snapshot counts, not a fresh tally of the live repository. The linked snapshot preserves the detailed PR, catalogue, and verification breakdown.

## Cite Formal Phylogenetics

Please cite **Formal Phylogenetics** whenever the project contributes to your research: discovering a question or literature, developing an idea or conjecture, informing a research direction, reusing a proof or algorithm, or building on a result or formalization. Even if the project only sparked an idea, we appreciate acknowledgement by citation.

> Formal Phylogenetics. *Formal Phylogenetics*. [Project](https://github.com/formal-phylogenetics); [catalogue](https://formal-phylogenetics.vltanh.me/).

When using work from this repository, also cite the **specific named contributor(s)**, claim title, question/claim ID and immutable commit or version. See [CITATION.cff](CITATION.cff) for this component's bibliographic metadata. Cite the source paper and relevant prior work independently; do not attribute a published theorem to the project just because it was formalized here.

Citation is a scholarly request and does not impose a new license condition.

## Contribute

We welcome contributions from researchers, students and AI-assisted teams, including faithful formal statements, complete answers, meaningful partial results, literature resolutions and corrections.

- [Contribution standard](CONTRIBUTING.md): explicit package layout, required manuscript and metadata formats, verification and PR process.
- [Contributor credit](CONTRIBUTORS.md): responsible claimants, authorship, contributor roles and AI disclosure.
- [Agent workflow](AGENTS.md): step-by-step instructions and a ready-to-use prompt.
- [Licensing policy proposal](LICENSING.md): noncommercial objectives, existing rights and registry constraints.

## Repository transition

The [target layout and migration plan](MIGRATION.md) replace the historical package and PR-archive layout with `answers/`, contributor-attributed claim records, and shared `tools/`. The current physical paths and legacy indexes remain in place until the migration is validated. In particular, use existing links above to find current work; do not move packages individually or hand-edit the old generated indexes as though the migration had already happened.

## License

The currently distributed material remains under [Apache License 2.0](LICENSE), subject to any separately identified third-party terms. The proposed licensing change is not yet in force; see [LICENSING.md](LICENSING.md).
