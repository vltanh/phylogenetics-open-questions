# Theoretical open questions in phylogenetics

This repository is the question and answer registry of [Formal Phylogenetics](https://github.com/formal-phylogenetics), the umbrella project for formal phylogenetics. The [project catalogue](https://formal-phylogenetics.vltanh.me/) is a separate entry point. Researchers can contribute new conjectures, catalogue questions from literature, formalize statements, publish answers here, or register answers hosted elsewhere.

Each contribution is attributable to its actual human contributors. Inclusion is not project-wide endorsement, peer review or proof verification.

## Cite Formal Phylogenetics

Please cite Formal Phylogenetics if the project helps your work, including inspiration, idea or conjecture formation, question discovery, literature discovery, reuse of a proof, method, algorithm or formalization, or subsequent work building on any result.

> Formal Phylogenetics. *Formal Phylogenetics*. https://github.com/formal-phylogenetics (project); https://formal-phylogenetics.vltanh.me/ (catalogue).

Also cite specific contributed questions and answers by their authors, title, ID and immutable version or original DOI/registry entry; cite source papers independently. [CITATION.cff](CITATION.cff) describes this repository component. Citation is a scholarly request, not an extra license condition.

## Explore and contribute

- [Contribution guide](CONTRIBUTING.md) — new questions, formal statements, local and external answers, explicit package specifications.
- [Contributor register](contributors.json) and [credit policy](CONTRIBUTORS.md).
- [AI-agent workflow](AGENTS.md) — example prompts for questions and answers.
- [Schemas](schemas/) and [templates](tools/templates/) — metadata format.
- [Migration and historical records](MIGRATION.md) · [Immutable source and relocation map](history.json).

Each question has a stable directory `questions/<question-id>/` with `question.json`, optional `Statement.lean`, and any number of independent records in `answers/<answer-id>/answer.json`. Local answers may include a paper and Lean package; external answers only require metadata and verifiable references. Original conjectures and literature-derived questions have different provenance. A precise Lean statement is encouraged but not falsely claimed where none exists.

Question status (open, partial, claimed, solved) is independent from an answer's coverage, human review and mechanical evidence. A partial claim can be valuable and a complete claim need not be verified. No generic draft status is assigned to new work.

## Registry tooling

```sh
python -m pip install -r tools/requirements.txt
python tools/registry.py validate
python tools/registry.py index --output /tmp/phylogenetics-index.json
python tools/registry.py render
python -m unittest discover -s tools/tests
```

The generated JSON index is a view, not a second source of truth. The registry initially contains 6,598 imported questions and 756 answer records. The 693 historical research-package trees were relocated byte-for-byte; the root legacy archives and TSV indexes have been removed. See [MIGRATION.md](MIGRATION.md) for the preserved historical source and verification limits.

## License

[Apache License 2.0](LICENSE) applies to material contributed here, subject to separately identified upstream rights. External answers retain their own licenses; registering a link does not relicense them.
