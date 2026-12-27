# Character certificates for terminal hybrid parents

Willson's Simple Homoplasy Model records a character's unique origin and permits losses at hybrid vertices. This draft proves that a private observed character originates at a leaf, and that a character shared by just a hybrid leaf and one other sampled vertex traces to a parent through a normal path. A separate test forces parents through sole carriers within a complete pool. If the backbone is given, local set and ancestry tests enumerate all legal terminal attachments.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Draft Lean statements](lean/CharacterAnchors/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 checks/solve.py checks/example.json`. Input `genomes` maps the entire sampled base set to lists of mutated characters and `target` names a known nonroot leaf. The optional `pool` is a supplied set of sampled labels containing every actual parent; it defaults to all other sampled vertices. The returned normal and hybrid lists are necessary candidate lists under this promise. The pair-support neighbors also have the normal-path interpretation in Theorem 2 for a known hybrid leaf.

To score exact attachments to a given normal backbone, supply `backbone_genomes` for every vertex, `arcs` as ordered pairs, and `target` and `target_genome` for the new leaf. Optional `pool` restricts the candidate attachment vertices. The backbone itself is presumed to satisfy the source axioms. `python3 -B checks/verify.py` checks both modes against small source-model cases.

Terminal status and whether the parent pool is complete require the hypotheses in the paper. The raw table can confuse a sampled anchor with an unobserved parent. The draft Lean has eight explicit unfinished proofs. Lean and Comparator compilation were deferred.
