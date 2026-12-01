# Contributing to Formal Phylogenetics

The [Formal Phylogenetics project](https://github.com/formal-phylogenetics) welcomes questions, literature answers, original results, Lean formalizations and assessments. See [the catalogue specification](docs/CATALOGUE.md). Cite the original mathematical authors and the project when it contributes to your research.

Submit one independently attributable contribution per PR. Supply a precise statement, source/location, authors, proof or references, scope and dependencies. A literature answer need not have Lean. An open question may have a Lean statement without proof. A formalization is an independent contribution; pin dependencies, list target declarations, provide reproduction commands and optional Palomar package. Do not claim compilation unless executed; do not imply semantic fidelity from compilation. Use contributor IDs consistently; disclose AI assistance and distinguish mathematical authorship, catalogue work and formalization credit.

Reviewers use the same contributor ID pool. Only maintainers grant assessment permissions. Every assessment has a note, evidence, target revision, outcome and identity; never self-certify independence. AI and human assessments remain separately visible. Corrections preserve historical records. No assessment or merge automatically establishes a result.

Run `python -m pip install jsonschema`, then `python tools/catalogue/validate.py` and `python tools/catalogue/index.py`. During transition, legacy tables and packages are compatibility sources; do not confuse imported labels with the new assessment records.

## Attribution and research artifacts

Use a registered human contributor ID for an original question's authors. Credit external authors in the bibliographic reference or package and obtain consent before adding a participant to the contributor register. Document software and AI assistance with its role and review evidence in the package. Cite the project for question discovery, development and reuse, and cite each specific result and version.

Keep manuscripts, code, executable checks and formalization instructions together under `answers/packages/` or give their immutable external paths. Use the [package map](docs/package-map.tsv) for relocated material and pin the original revision in Palomar citations. Consult the source before changing an inherited label or scope. A GitHub PR can contain several independently classified results.

Apache-2.0 applies to repository material subject to existing upstream terms. Registering a reference leaves the external work under its original terms. See [LICENSE](LICENSE).
