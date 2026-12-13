# Quadratic BioNJ with the neighbor-joining safety radius

Draft partial answer for elias2009.1. FNJ candidate selection with BioNJ variance weights reduces dense reconstruction to quadratic time. If the input is strictly within half the shortest internal edge of a positive binary tree, the method recovers that topology and agrees with full-search BioNJ's merges under the same tie order. The six-taxon example gives different unrestricted outputs.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python reconstruction](checks/fast_bionj.py) and [checks](checks/check.py)
- [Draft Lean definitions](lean/FastBioNJ/Defs.lean) and [theorems](lean/FastBioNJ/Main.lean)
- [Palomar metadata](lean/palomar/FastBioNJ/formalization.yaml) and [standalone archive](submission/palomar-submission.tar.gz)

From the package root, run:

    python3 checks/check.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

For reconstruction, supply a JSON square matrix with symmetric entries and a zero diagonal. Use integers or rational strings for exact arithmetic. The output gives edge triples and the number of evaluated join scores.

    python3 checks/fast_bionj.py distances.json

The native audit pins APE 5.4-1 at commit 390386e67f9ff6cd8e6e523b7c43379a1551c565, file src/BIONJ.c. Pass the unmodified source and a scratch build directory to the check. Only the allocation interface is adapted.

    python3 checks/check.py /path/to/BIONJ.c /path/to/native-build

Eight Lean proofs remain unfinished. Lean and Comparator compilation were deferred. The Lean draft focuses on the reduction algebra and per-stage correctness. The existing NJ global cherry theorem is cited in the paper.

Isaac Elias and Jens Lagergren posed the question. Olivier Gascuel developed BioNJ. The-Anh Vu-Le directed the research. OpenAI Codex developed the result, manuscript, checks, and draft Lean code.
