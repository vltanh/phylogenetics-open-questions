# Unique realization of incomplete trinet reports

`huber2012.6` · Section 8 (Discussion), p. 735. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/paper.pdf#page=22) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/questions.toml#L67)

Is it NP-complete to decide whether an arbitrary set of 1-nested trinets encodes a 1-nested network?

Exact uniqueness among reduced 1-nested networks is US-complete in a draft on GitHub. It is NP-complete if and only if $\mathrm{NP}=\mathrm{coNP}$. The published binary level-one display theorem concerns existence. With unrestricted competitors invisible extensions preclude unique encoding.

The example in Figure 11 compares 1-nested networks. Under the definition on page 719 with arbitrary unrecoverable competitors, a network above the common stable ancestor escapes every restriction. Section 1 of the draft treats both readings.

[Huber et al., Theorem 4](https://doi.org/10.1007/s00453-015-0069-8) prove NP-hardness for [binary existence](../../../answers/literature--huber2012.6.json), including the one-reticulation restriction. The [draft reduction](../../../answers/packages/huber2012.5-sparse-completion/reduction.py) forces all realizations to have one cycle with the side orders fixed by the assignment. Complete tables certify solutions with no extra multiplicity. US uses an exact-one test, without a uniqueness promise.

## Scope and evidence

For the comparison among 1-nested networks in the example of Section 8, uniqueness is US-complete and is NP-complete exactly if $\mathrm{NP}=\mathrm{coNP}$. The literal unrestricted competitor convention permits invisible extensions and makes uniqueness impossible.

[Manuscript](../../../answers/packages/huber2012.5-sparse-completion/docs/paper.pdf) · [Lean proof map](../../../answers/packages/huber2012.5-sparse-completion/README.md) · [Answer](../../../answers/answer--huber2012.5-sparse-completion.json) · [Scope record](../../../relationships/huber2012.6--answer--huber2012.5-sparse-completion.json)
