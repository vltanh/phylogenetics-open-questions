# Per-locus quartet scores supported by the original gene-tree splits

A gene-tree refinement can accidentally supply a resolved vote even when the original four-copy restriction is a star. The score in this draft retains the original ASTRAL-Pro eligibility and class rules and requires an edge in the input gene tree that separates the four copies two against two. Distances with unit edges test this condition exactly. The resulting scorer agrees with the binary-input score when the scaffold has the same rooting and tags. Contraction cannot increase the score while that scaffold, the tags and the candidate species tree are fixed. [Draft paper](docs/paper.pdf)

The tagged binary scaffold is an input to the reference scorer. The code emits weighted species quartets for use with a weighted-quartet species-tree search. Its per-family enumeration examines at most $\binom{m}{4}$ copy sets. The implicit evaluator in `tripartitions.py` supplies the same score as tripartition weights for the original candidate-cluster recurrence. It uses species sets and pair counts at fixed anchors. Native ASTER integration and the choice of root and tags are outside this implementation.

## Implicit tripartition scoring

Build `SupportedTripartitions(edges, root, children, species, speciations)` once. Call `tripartition_weight(parts)` for each candidate partition into three species sets. Sum the weights at the internal unrooted nodes of a binary candidate tree to get its supported per-locus score. The constructor checks the original splits and disjoint child species in the provided speciation tags. It deduplicates species sharing the same marked-frontier signature. If a side edge is marked, its pairs are counted directly from intersection sizes.

Run `python checks/verify_tripartitions.py` to compare 1,760 candidate-tree scores with the original explicit enumerator. The checks include a class with both resolved and unresolved copy representatives, verification of split marking, and a run on a contracted scaffold with 3,840 copies.

## Checks

Run `python checks/verify.py` for 12,906 comparisons against explicit edge splits on contracted trees with four to six leaves, plus a multicopy class and contraction check. To run the scorer on a single tree, pipe JSON into `python supported.py`. The top-level keys are `edges` for the unrooted original, `root`, `children` and `speciations` for the binary scaffold, and `species` mapping unique copy IDs to species IDs. Edge endpoints and child lists are two-element arrays. For example, the four-copy star with a binary scaffold and distinct species is represented as follows and yields an empty list.

```json
{
  "edges": [["x","a"],["x","b"],["x","c"],["x","d"]],
  "root": "r",
  "children": {"r":["u","v"], "u":["a","b"], "v":["c","d"]},
  "speciations": ["r"],
  "species": {"a":"A","b":"B","c":"C","d":"D"}
}
```

## Check against the published multifurcation workflow

Zhang and Mirarab (2022), Methods item (iv), describe random refinements marked as duplication. The ASTRAL-Pro3 tutorial also accepts multicopy trees with unresolved branches. The reproduction observes constrained scores $(0,0,1)$ for $AB\mid CD$, $AC\mid BD$ and $AD\mid BC$ on the original input `((A,A)100,B,C,D);`. Every distinct-species quartet is unresolved in that input. The result was reproduced in ASTRAL-Pro2 at `6f987990e276c059598ee5ad037dda577bcef02c` and ASTRAL-Pro3 v1.25.3.8 at `ddc3dc6b28b20cecfec18cede8c6247decc82b77`, using x86-64 Linux and GCC. The candidate root on an auxiliary refinement edge has an unmarked polytomy flag. The duplication tags below that root do not prevent it from anchoring all four three-copy LCAs in this example. [Published ASTRAL-Pro2 method](https://doi.org/10.1093/bioinformatics/btac620) · [Pinned ASTRAL-Pro3 tutorial](https://github.com/chaoszhang/ASTER/blob/ddc3dc6b28b20cecfec18cede8c6247decc82b77/tutorial/astral-pro3.md) · [Pinned ASTRAL-Pro2 source](https://github.com/chaoszhang/ASTER/blob/6f987990e276c059598ee5ad037dda577bcef02c/src/astral-pro.cpp) · [Pinned ASTRAL-Pro3 root and tag code](https://github.com/chaoszhang/ASTER/blob/ddc3dc6b28b20cecfec18cede8c6247decc82b77/src/astral-pro.cpp#L221-L247)

Run `bash checks/native.sh /path/to/astral-pro` with either binary. The 2022 revision and the ASTRAL-Pro3 revision can each be built from the cited checkout with `g++ -std=c++17 -O2 -pthread src/astral-pro.cpp -o astral-pro`. The script fixes one thread and seed 233.

[Lean draft](LEAN.md) · [Standalone Palomar source](palomar-source.zip)

Chao Zhang, Celine Scornavacca, Erin K. Molloy and Siavash Mirarab posed the question. The-Anh Vu-Le directed the research, with OpenAI Codex assistance.
