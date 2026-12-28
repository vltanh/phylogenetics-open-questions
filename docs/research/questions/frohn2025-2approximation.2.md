# Parental scoring and displayed-tree likelihood

On rooted binary tree-child networks of reticulation depth at most one, parental parsimony has a deterministic $2^{O(k)}$ times polynomial decision algorithm and a randomized polynomial $O(\sqrt{\log n})$ approximation. Even with leaf children at every reticulation, a polynomial factor below $8\sqrt{5}-15$ implies P = NP. For a binary symmetric process on a chosen displayed tree, constant-factor maximization of joint likelihood at fixed transition odds or marginal likelihood with input odds would imply P = NP.

The parental model chooses one copy of each taxon in the unfolding. The likelihood objective chooses one displayed tree with common transition odds on its suppressed arcs and a uniform root. This excludes a mixture over switchings. The argument concerns probability ratios and leaves the separate exact parental branch-and-bound algorithm unaffected.

[Manuscript](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/docs/paper.pdf) · [Formalization](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/docs/FORMALIZATION.md) · [Source analysis](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/SCOPE.md)
