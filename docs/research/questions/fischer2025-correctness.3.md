# Separate global and adjacent-tree uniqueness on exact parsimony layers

`fischer2025-correctness.3` · Section 4 (Discussion and Outlook), Conjecture 2, p. 632. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/paper.pdf#page=18) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/questions.toml#L18)

Conjecture 2: for a binary phylogenetic $X$-tree $T$ with $|X| = n$ and $k \le (n-3)/3$, $T$ is the unique maximum parsimony tree for $A_k(T)$, as suggested by simulations for $k = 3, 4, 5$.

Fischer’s results give global strict uniqueness at $k=1,2$ throughout the conjectured range $n\ge3k+3$. A draft on GitHub proves strict preference over every nearest-neighbor interchange in the whole range. Its global theorem uses cumulative layers. Global optimality on a single exact layer at $k\ge3$ remains open.

## Results and evidence

- **Sharp parsimony thresholds and global cumulative correctness** (partial answer). The draft answers/packages/fischer2025-correctness.4-nni-parsimony-bound proves strict exact-layer preference over every NNI neighbor on the full conjectured $n\ge 3k+3$ range. Its global result concerns a cumulative alignment. See answers/packages/fischer2025-correctness.3-global-scope/README.md. [Answer](../../../answers/answer--fischer2025-correctness.4-nni-parsimony-bound.json) · [Scope record](../../../relationships/fischer2025-correctness.3--answer--fischer2025-correctness.4-nni-parsimony-bound.json)
- **Global exact-layer parsimony at scores one and two** (partial answer). Covers all distant competitors for $k=1$ or $k=2$ throughout $n\ge 3k+3$. Larger exact layers remain open globally. [Answer](../../../answers/literature--fischer2025-correctness.3-small-layers.json) · [Scope record](../../../relationships/fischer2025-correctness.3--literature--fischer2025-correctness.3-small-layers.json)

Proofs and source comparisons are in [fischer2025-correctness.3-global-scope/README.md](../../../answers/packages/fischer2025-correctness.3-global-scope/README.md), [fischer2025-correctness.4-nni-parsimony-bound/README.md](../../../answers/packages/fischer2025-correctness.4-nni-parsimony-bound/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 18.
