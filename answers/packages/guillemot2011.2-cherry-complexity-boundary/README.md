# The complexity jump from one cherry to two in MUL-tree reconstruction

For a loopless digraph D, turn every arc u → v into the rooted triplet zu|v for a common anchor z. When every taxon may repeat, the minimum duplication count is max(1, χ_d(D)) − 1. Every solution can be replaced at the same or lower cost by one that repeats only the anchor, with at most one more cherry than the original duplication count.

The common-anchor construction gives an exact reduction for NP-completeness with one duplication and at most two cherries. For one cherry, the rooted triplets encode ordered pairs, and the classical directed feedback vertex set algorithm applies. The classification of other tractable restrictions remains open.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted all nine original targets. They cover the arbitrary-tree coloring bound, the exact reconstruction, all duplication budgets, the normal form, the two-cherry reduction and the caterpillar display and cost identities.

    cd lean
    lake build

[Palomar metadata](lean/palomar/CherryBoundary/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
