# Parametric module allocation on graphs of bounded pathwidth

**Draft resolution of `bodlaender2000.1`.** For $m$ modules, $p$ processors and pathwidth $k$, the optimum has at most $f(p,k,\varepsilon)m^{1+\varepsilon}$ affine pieces for every $\varepsilon>0$. The draft gives the same arithmetic bound for enumerating the pieces with allocation pointers and $O(mL)$ additional time to print all $L$ assignments. The proof applies to arbitrary affine cost tables.

Section 3.5 of Bodlaender et al. bounds pathwidth. For this input class the draft removes processor dependence from the exponent even for explicit assignments. Its parameter dependence permits superpolynomial output at $p=m$. The generalization to bounded treewidth without a pathwidth bound lies outside the theorem.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Allocation algorithm](solve.py) · [Exact checks](check.py) · [Lean statements](lean/palomar/Alloc/Solution.lean)

## How do disjoint paths bound the output?

A bag of a path decomposition has at most $p^{k+1}$ possible assignments. The optimum is a shortest path through layers of these assignments. In a layer of fixed size, only boundedly many disjoint shortest paths fit at the same parameter. The proof counts collections of these paths, working down from larger collections.

If an extra path fits throughout a block, the larger collections help bound how many different smaller collections can occur. Otherwise competitors must meet. When the same pair meets again, their costs between meetings determine which can be optimal. These comparisons force common boundary sets within short sequences of blocks. Charging changes to overlapping windows controls the exponent.

## Exact computation

`solve.py` takes JSON with module indices starting at zero. Supply the path decomposition as a list of bags. The entry `unary[v][i]` is the slope and intercept at module $v$ and processor $i$. An edge entry `[u,v,table]` uses `table[i][j]` in that endpoint order. Use integers or quoted rational numbers. Each output row gives the left endpoint of an optimal interval on $[0,\infty)$, the cost line and a representative assignment.

```sh
echo '{"unary":[[[3,0],[1,4]],[[1,0],[0,9]]],"bags":[[0,1]],"edges":[[0,1,[[[0,0],[0,2]],[[0,1],[0,0]]]]]}' | python3 -B solve.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The example changes allocations at $5/2$ and $8$. The checks compare exact breakpoints and witnesses against all assignments on small graphs. They test ties and invalid decompositions, shortest path contact intervals and the exchange bound on disjoint paths.

## Verification

Lean proves the permutation bound from excess costs, meeting and spare path lemmas, agreement from local comparisons, interval and window accounting, the numerical recurrence bound given the row inequalities, and the allocation cost identity. The manuscript constructs the sample lists and comparison cells, derives the hypotheses and row inequalities from the paths, and gives the algorithm, runtime and growing width reduction.

The [Challenge](lean/palomar/Alloc/Challenge.lean) contains independent statement placeholders for the [comparator](lean/palomar/Alloc/comparator.json). The audit covers the library and Solution.

| Declaration in `AllocChallenge` | Manuscript |
|---|---|
| `no_return` | Lemma 6, comparison between contacts |
| `miss` | Lemma 6, a missing vertex at a scarce start |
| `fresh` | Lemma 6, two contacts of the same strands |
| `common` | Lemma 6, equal sets in a window |
| `agreement` | Lemma 6, equality of all arc sets |
| `spare` | Lemma 4, a strand avoiding the smaller tuple |
| `augment` | Lemmas 4 and 6, adjoining a disjoint strand |
| `flip_mem` | Section 2, activity changes |
| `variation` | Section 2, interval boundaries |
| `meetings` | Lemma 4, number of changes |
| `calm` | Lemma 4, constant relation on a block |
| `line_interval` | Section 2, affine comparisons |
| `exchange` | Lemma 3, cumulative permutations and excess |
| `concentrate` | Lemma 5, zero weights outside a full child |
| `charged` | Lemma 7, bounded multiplicity |
| `count` | Lemma 7, counting by boundary sets and cells |
| `window_cost` | Lemma 7, local refinement cost |
| `overlay` | Section 2, combined activity changes |
| `active` | Section 2, lists within a cell |
| `envelope` | Theorem 2, triangular recurrence |
| `exponent` | Theorem 2, subdivision factor |
| `near_linear` | Theorem 2, exponent after padding |
| `accumulate` | Theorem 2, cumulative row estimate |
| `overlap` | Theorem 1, equality on a vertex interval |
| `allocation` | Theorem 1, cost of the induced allocation |
| `lattice` | Section 6, normalized slopes |
| `penalty` | Section 6, excluding illegal assignments |
| `scarce` | Lemma 6, every competing strand meets the tuple |
| `frequency` | Lemma 7, window incidence |
| `join_count` | Lemma 5, indexing candidates within cells |
| `split_cost` | Lemma 5, combining the cases |
| `local_row` | Lemma 7, contribution of earlier rows |
