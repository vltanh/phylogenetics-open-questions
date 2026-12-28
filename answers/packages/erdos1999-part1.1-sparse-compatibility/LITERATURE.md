# Literature and repository audit

Audit date: November 29, 2026 (America/Chicago).
Question: `erdos1999-part1.1`.

## Repository exclusion check

The parent research session checked the current repository tree and all 286
retrieved pull requests, including closed and merged work, before assigning
this question. No earlier question directory or PR for this question or the
sparse maximum-compatibility result was found. The inspected baseline was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.
This directory does not change `questions.tsv` or overwrite another result.

## Original statement

Erdős, Steel, Székely and Warnow, *A Few Logs Suffice to Build (Almost) All
Trees (I)*, Random Structures & Algorithms 14 (1999), 153–184, asks for an
upper bound after Theorem 4, p.161. The exact catalogue row is retained in
`SOURCE_QUESTION.json`.

- Primary PDF: https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf
- Theorem 4 supplies the `Ω(n log n)` MC obstruction.
- The preceding discussion already cites Felsenstein's inconsistency. Therefore
  lack of a uniform finite upper bound is **known**, not a new discovery here.

## Direct prior input

Mike Steel, *Sufficient Conditions for Two Tree Reconstruction Techniques to
Succeed on Sufficiently Long Sequences*, SIAM J. Discrete Math. 14(1) (2001),
36–48, DOI: https://doi.org/10.1137/S0895480198343571.

Primary PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/parsy.pdf

The publisher lists the issue as January 2001; the PDF copyright says 2000.
Theorem 1(B) gives sufficient consistency, including `p_min ≥ 12 p_max²`.
The proof's inequalities (3.12)–(3.14) give the individual pattern bounds used
in this project. They are inherited results. The publication does not state the
finite sample collision bound or the `Θ(n log n)` sparse-CFN conclusion of this
draft. The strict-frequency inequality is the same basic optimization principle
as Steel's Lemma 1(B).

## Nearby literature checked

- Felsenstein (1978), *Cases in which parsimony or compatibility methods will be
  positively misleading*, https://doi.org/10.2307/2412923. Known inconsistency;
  not claimed new.
- Scotland and Steel (2015), *Circumstances in Which Parsimony but not
  Compatibility will be Provably Misleading*,
  https://doi.org/10.1093/sysbio/syv008. Explicit MC analysis for a mixture of
  compatible and completely random binary characters. Different generating
  model; it does not give the sparse-CFN all-shape sample bound here.
- Wertheim, Steel and Sanderson (2022; online 2021), *Accuracy in Near-Perfect
  Virus Phylogenies*, https://doi.org/10.1093/sysbio/syab069. Closely relevant
  bounded/low total tree length, but its analysis targets false discovery rates
  of MP/ML and permits unresolved trees. Its asymptotic theorem uses
  `m ξ=Θ(n^β)` for `β<1/2` and `m ξ²=O(1)`, unlike the fully resolved MC regime.
- The 2017 exact maximum-compatibility search implementation,
  https://doi.org/10.1186/s12859-017-1520-4, concerns optimization on supplied
  character data. Its exact search does not supply a sequence-length theorem.
- Day and Sankoff (1986), https://doi.org/10.2307/2413434, establishes the
  worst-case optimization hardness. The present certificate may abstain.

Searches used both available web indexes, with phrases including:
`maximum compatibility sequence length upper bound`,
`compatibility n log n phylogeny`,
`maximum compatibility exponential sequence`,
`maximum compatibility mutation sample complexity`, and the exact titles above.
Author-hosted papers and publisher versions were read for claims used.

## Scope

The score bound is law-dependent and assumes positive expected gaps against every listed competitor. It applies to binary maximum compatibility by taking the competing internal split sets. The sparse CFN specialization gives an order n log n guarantee uniform over shapes under the specified edge probability bounds. General CFN laws can be inconsistent.
