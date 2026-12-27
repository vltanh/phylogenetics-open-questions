# How large can a minimal definitive quartet set be?

For every unrooted binary tree on $n\ge4$ labelled leaves, a set of quartet observations that uniquely specifies the tree and loses uniqueness upon any deletion has at most $\binom{n-2}{2}$ members. Together with the known lower bound $\lfloor(n-2)^2/4\rfloor$, this determines the quadratic growth order of the maximum. This answers catalogue question dowden2010.3. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Dowden's question](https://arxiv.org/abs/1101.5302)

For $ab\mid cd$, form the linear equation $D_{ac}+D_{bd}-D_{ad}-D_{bc}=0$ on pair distances. A tree that violates just this quartet supplies an edge cut detecting just this equation. Thus the equations are independent. The $2n-3$ independent edge cuts of the common tree lie in their joint kernel. Subtracting those dimensions from $\binom n2$ gives the bound.

Dietrich, McCartin and Semple had already improved Dowden's quartic upper bound to cubic and supplied the quadratic lower construction. Section 2 of the paper also derives the same quadratic upper bound from Keijsper and Pendavingh's cyclic-order equations. The proof checked here uses real edge cuts. [Dietrich, McCartin and Semple](https://www.math.canterbury.ac.nz/~c.semple/papers/DMS12.pdf) · [Keijsper and Pendavingh](https://arxiv.org/abs/1308.5206)

## Verification

The Lean development uses the Phylogenetics library's quartet display relation and unrooted binary trees. The theorem `minimalDefinitive_card_le` proves the stated bound for all $n\ge4$. The more general `card_le_of_irredundant` applies whenever there is a common tree and each observation has its own deletion witness. The theorem `minimalIncompatible_card_le` bounds a minimal incompatible system by $\binom{n-2}{2}+1$. The quadratic lower bound is taken from the published construction. [Lean proof](DefinitiveQuartets.lean)

With the pinned toolchain and dependencies available, run the following in this directory. A fresh checkout can obtain the compiled Mathlib dependencies with `lake exe cache get` before building.

```sh
lake build
python3 verify.py
```

The Python check enumerates every labelled binary tree and every subset of its displayed quartets for four, five and six leaves. The corresponding maxima are 1, 2 and 4. Two passes of `pdflatex paper.tex` rebuild the PDF. OpenAI Codex developed the four-point proof, manuscript, Lean code and finite check for this note.
