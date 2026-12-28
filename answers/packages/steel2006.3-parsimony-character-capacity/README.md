# Character capacity and robustness of parsimony identification

For each fixed alphabet size $q\ge2$, every unrooted binary phylogenetic tree on $n$ leaves requires $\Theta(\log n)$ characters for unique maximum-parsimony identification and $\Theta(n)$ for unique homoplasy-free identification. The constants are uniform over tree shapes. This answers the growth-rate question catalogued as `steel2006.3`. The exact homoplasy-free minimum is $\lceil(n-3)/(q-1)\rceil$ for sufficiently large $n$ at fixed $q$. [Original question](https://doi.org/10.1093/acprof:oso/9780199297306.003.0009) · [Literature and source audit](LITERATURE.md)

The [manuscript](docs/paper.tex) proves a finite bound on the score gap and on deletion robustness. For a tree $T$ with $c(T)$ cherries and an identifying alignment of $m$ columns with score gap $g$, any $t$ deletions with $2t<g$ leave distinct rows on the representative set. Thus $n-c(T)\le q^{m-t}$. The inequality also holds when identification survives every deletion of $t$ columns.

## Lean verification

The pinned build, axiom audit, and default-kernel Comparator passed all four abstract counting targets: `margin_bound`, `unique_bound`, `erasure_bound`, and `leaf_count_bound`. They assume the swap-score properties established in the manuscript. The shipped Comparator configuration also enables NanoDa.

```sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ParsimonyCapacity/comparator.json
```

The [character-growth variant](variants/steel2006.3-character-growth/README.md) formalizes the abstract cherry bound and convex edge budget.
