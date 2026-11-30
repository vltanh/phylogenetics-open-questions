# Almost-linear inapproximability of duplication–loss supergene trees

**Status: Claimed.** Proposed resolution of the stated approximation-hardness question. Source-reviewed, uncompiled research draft; independent human review is pending.

Question **lafond2016.2** asks whether the reconciliation-cost supergene-tree problem has the strong inapproximability known for duplication cost. This directory gives a reduction ruling out an **N^(1−ε)** approximation, for every fixed 0 < ε < 1, unless P = NP, where N is the number of distinct genes.

The result uses the ordinary unit duplication-plus-loss objective. It holds with a bijective gene–species map and full species sampling. The input trees can all be rooted triples.

## Main construction

For an m-vertex graph, use two gene species per vertex in a balanced species tree of height h. Put B = (2m−1)(2h+1) and K = B+3. Stretch each species-root child edge by K dummy side species and force the dummy genes into a separate root child.

For every feasible candidate U, normalize its actual old/dummy split and extract a proper k-coloring with

**2Kk + 3 ≤ DL(U).**

A proper χ-coloring constructs a feasible tree of cost at most **2Kχ + B + 3**. Thus an α-approximate supertree gives a (3/2)α-approximate coloring. There are exactly **N = 2m + 2K = O(m log m)** genes. Zuckerman's coloring lower bound gives the claimed consequence.

The new contribution is the exact loss amplification with full sampling and a small gene-count increase. The four-triplet graph gadget and duplication-only hardness are credited to Lafond, Ouangraoua and El-Mabrouk (2015).

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Question and novelty audit](QUESTION.md).
- [Mathematical/source audit](AUDIT.md).
- [Paper–Lean correspondence](PROOF_CORRESPONDENCE.md).
- [Palomar preparation](SUBMISSION.md).
- [Complete source archive](submission.zip), with SHA256SUMS and archive checksum.

## Verification status

**Source-reviewed, uncompiled Lean draft.** Thirteen source modules contain 116 theorems. Eleven exact standalone Challenge/Solution targets cover the nine numbered finite paper statements, the chromatic lower-bound consequence and the exact gene count. Proof files contain no admissions or custom axioms; only the Challenge contains intentional placeholders.

The primary formal forest contains the fixed dummy subtree as an input. Replacing it with its determining rooted triples uses explicit classical background. Balanced species construction, polynomial-time accounting, logarithmic-factor absorption and the external chromatic-number hardness theorem are paper-level arguments, not a machine complexity formalization.

The independent checker passed 5,196 anchor-split tests, 2,883 literal cost identities, 2,410 frontier colorings, 130 coloring witnesses and 11 exact small-graph optimum gaps. Schema, exact statement synchronization and archive integrity are checked separately.

Lean elaboration, kernel verification, Comparator, NanoDa and external Palomar submission have not been performed. Specialist priority confirmation and human review remain pending.
