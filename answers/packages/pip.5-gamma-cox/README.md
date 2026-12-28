# Gamma Cox Poisson indel process

Independent gamma variables specify the insertion intensities of branches and the root atom. On a designated rooted tree, the product of visible column intensities gives the conditional likelihood of an ordered homology alignment. Grouping columns by the common ancestor of their nongap leaves gives a polynomial recursion for integrating the branch intensities. Independent ordered blocks allow changes in rate across alignment regions and can have unobserved boundaries.

Lean verifies gamma tilting and power integration, the expectation and coefficient properties of the polynomial transform, the sign of the recursive messages and the exact discrete block sum. The manuscript proves the marked column factorization, the full independent-branch recursion and its operation count. Empirical evaluation and inference over unobserved homology alignments remain open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Lean scope](LEAN.md) · [Standalone source](palomar-source.zip)

Run `python3 checks/verify.py` for exact rational comparisons with direct source and block enumeration.

Alexandre Bouchard-Côté and Michael I. Jordan posed the Cox process question. The-Anh Vu-Le directed the study, with mathematical, software and Lean assistance from OpenAI Codex.
