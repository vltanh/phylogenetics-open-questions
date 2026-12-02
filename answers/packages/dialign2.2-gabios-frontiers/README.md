# Incremental consistency frontiers in DIALIGN 2.1

[Question `dialign2.2`](../../../questions/dialign2.2.json) asks
for the application of Abdeddaïm's 1997 incremental closure update
to DIALIGN's whole ungapped segments. The program's multiple alignment
phase proposes pairs of segments in greedy order. It uses the lowest
and highest alignable positions for each site against each sequence
and updates those bounds as it incorporates consistent matches.
[Morgenstern (1999), pp. 212–213 and 217](https://doi.org/10.1093/bioinformatics/15.3.211)

Abdeddaïm and Morgenstern implemented this exact replacement in
DIALIGN 2.1. Let $x \preceq_A y$ mean that the natural row orders
and current alignment equivalences, closed transitively, force
$x$ to be at or before $y$. The successor frontier of $x$
in a row is the first site of the row with $x \preceq_A y$, and
the predecessor frontier is the last site with $y \preceq_A x$.
If $x$ is already aligned to a site in that row, both frontiers
and both consistency bounds give that site. Otherwise the first
alignable site is one step after the predecessor, and the last
alignable site is one step before the successor, with the boundary
sentinels in the definitions. These relations make the old test
and the frontier test equivalent. [Abdeddaïm and Morgenstern
(2001), §§2.1–2.2 and Fig. 2](https://doi.org/10.1007/3-540-45727-5_1)

GABIOS-LIB's ANSI C implementation uses the 1997 EdgeAddition
routine when incorporating residue pairs. If a new equivalence
identifies $x$ with $y$, only predecessors of $x$ or $y$
can gain successors through the new equivalence. Observation 1
updates their successor frontiers by taking the relevant minimum.
There is a dual predecessor rule. The stored arrays are shared
by members of the same non-singleton alignment class. An unaligned
site can use the next non-singleton site to obtain its successor
frontier in the other rows. Pairs already implied by current
equivalences require no frontier update. The incorporated
fragment consists of all its corresponding residue pairs.
[Abdeddaïm and Morgenstern (2001), §§3.1–3.2, Observation 1
and §4](https://gobics.de/burkhard/papers/jobim.pdf)

## Reported performance

For $N$ sequences with total length $|X|$, §4 gives
$O(N^2m+|X|^2)$ time for frontier updates over $m$ newly
accepted residue pairs. Each genuinely new pair merges alignment
classes, so there are at most $|X|$ such updates. The resulting
frontier maintenance bound is $O(N^2|X|+|X|^2)$.
This accounts for update work, while the program also scores
pairwise segments and proposes candidate fragments.

The authors report identical output alignments for the compared
versions on the tested data. Table 1 reports 177,423 versus 1,429
seconds on 200 identical random sequences of length 100,
a 124.2-fold ratio. The abstract describes the peak in rounded
form as about 120-fold. For 100 immunoglobulin domains and 100
ribosomal L7/L12 C-terminal domains the ratios were 34.3 and 40.3.
Table 2 shows fewer stored integers for the reported samples, with
the same order of worst-case space for frontier storage.
These are measured ratios on the original machine and inputs.
[Abdeddaïm and Morgenstern (2001), §4, Tables 1–2](https://doi.org/10.1007/3-540-45727-5_1)

Saïd Abdeddaïm and Burkhard Morgenstern supplied the method and
implementation. The-Anh Vu-Le directed the catalogue research.
OpenAI Codex traced the 1997 update into the published DIALIGN
integration and checked the benchmark scope.
