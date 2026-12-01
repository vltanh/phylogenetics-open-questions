# Simultaneous phylofactorization: exact variance reduction and a hardness boundary

Question [`washburne2017.5`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed in 2017, asks for simultaneous
selection of ILR phylofactors because a greedy sequence may explain less total
variation than another factor set. This directory studies **the original
least-squares explained-variance objective with one fixed metadata design**.

## Results

- **Order independence.** The sum of factor gains is the final-bin potential
  minus the initial potential. The order of a feasible edge set does not change
  its combined gain.
- **Exact star characterization.** Selecting `n-r` factors on a star is exactly
  minimum-variance selection of `r` fitted log-abundance vectors.
- **Hardness with actual abundance data.** An explicit graph-to-star reduction
  gives an exact CLIQUE threshold and a `4/r` gap for each missing unordered
  edge. Paired rows realize it with **only counts 1 and 2**, `n` taxa and `4n²`
  samples. Thus exact simultaneous optimization is NP-hard when metadata rank
  may grow. The design is saturated and fixed for the whole search; its growing
  dimension is an explicit part of the restriction.
- **Exact affine-line algorithm.** If fitted taxon effects lie on an affine
  line, sorting and scanning consecutive residual windows is globally optimal,
  including ties and budgets zero through `n-1`. The implementation uses
  `O(n log n)` comparisons and `O(n)` subsequent arithmetic for one budget.
- **Strict greedy failure.** Five effects `(0,0,2,3,4)` and two cuts give greedy
  gain `152/15`, whereas the exact solution gives `54/5`, a gap of `2/3`.

The generic variance identity, one-mean-with-outliers hardness and scalar
consecutive-window principle are classical. The contribution here is their
precise transfer to the authors' objective, the explicit tiny-entry abundance
encoding and its verified mathematical specializations. See the manuscript's
prior-work discussion; no generic clustering theorem is claimed as new.

## Status and scope

**Source-reviewed, uncompiled Lean draft.** No Lean elaboration, kernel
verification, axiom-audit execution or Palomar Comparator execution has been
performed. The library and Solution have no proof holes or custom axioms;
the independent Challenge intentionally has holes. This is a reviewable
submission package, not a claim of machine verification.

The mathematical arguments and finite checks establish the stated restricted
results. They do not settle simultaneous optimization for arbitrary nonlinear
GLM objectives, fixed metadata rank on general trees, approximation guarantees,
or statistical significance after factor selection. The unrestricted question
is therefore **partially addressed**, with a hardness characterization and an
exact algorithm on a substantive special class. The catalogue is not modified.

The Lean formalization proves the finite graph-to-positive-count threshold
equivalence. The standard external NP-completeness of CLIQUE and polynomial
encoding-size analysis supply the complexity consequence; complexity classes
and Turing-machine encodings are not formalized.

## Paper and theorem alignment

The complete manuscript is in [`docs/paper.pdf`](docs/paper.pdf), with source
[`docs/paper.tex`](docs/paper.tex).

| Paper | Lean declarations |
| --- | --- |
| Lemma 1: squared ILR gain and potential change | `balance_gain`, `split_identity` |
| Theorem 2: telescoping and order independence | `refinement_score`, `refinement_scatter_score`, `order_independent` |
| Theorem 3: star/minimum-variance equivalence | `star_scatter_identity` |
| Theorem 4: exact graph gap and clique threshold | `graph_gap`, `graph_threshold_iff`, `clique_reduction` |
| Theorem 5: positive counts, row normalization, exact threshold | `paired_counts_exact`, `paired_balance_zero_mean`, `paired_regression_gain`, `paired_star_gain`, `row_normalization`, `positive_count_clique_reduction`, `count_table_size` |
| Theorem 6: all scalar/affine-line budgets | `consecutive_window_optimal`, `rank_one_star`, `rank_one_window_optimal` |
| Theorem 7: strict five-taxon greedy failure | `strict_greedy_counterexample` |

The refinement object is the binary history of splitting finite bins, not a
binary phylogeny assumption. The graph features are constructed from adjacency;
the reduction does not assume the desired Gram identity or optimization result.
The consecutive-window theorem proves global optimality by an endpoint exchange
and minimum-span argument, including tied effects. The vector rank-one bridge
is explicit.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/package_audit.py
python3 checks/solver.py --effects 0 0 2 3 4 --cuts 2
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The finite checks use exact rational arithmetic and passed **7,848 checks**:
120 split identities, 2,903 graph subsets and their 2,903 abundance embeddings,
1,848 scalar global optima and 74 valid orders of edge sets on a binary tree.
These finite checks support the universal proofs; they do not replace them.

The solver accepts rational fitted effect vectors in JSON. On a star it uses
the exact window algorithm for scalar effects and a clearly labeled exhaustive
reference solver for higher dimension. A general-tree reference solver
enumerates feasible edge sets once each. It does not claim polynomial runtime
when the number of factors varies. The preceding regression fit and handling
zero counts are outside the implementation.

## Lean and Palomar

The project and dependencies are pinned to the Fischer reference toolchain,
Lean/Mathlib `v4.37.0-rc1`. The following are provided for subsequent validation:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SimultaneousFactors/comparator.json
```

`palomar/SimultaneousFactors/Challenge.lean` independently copies the definitions
and imports no proof module. `Solution.lean` restates the target signatures
literally and proves them using the library. `checks/package_audit.py` checks
that the shared definition blocks and signatures match and that the library
and Solution contain no proof holes or custom axioms. The enforcing Lean axiom
audit checks all package declarations when executed. No automatic submission
or external paper publication has occurred.

The Palomar project path is
`washburne2017.5-simultaneous-factors/lean`. Metadata, comparator configuration,
proof files, dependency pins, paper and checks are included.

## Source and novelty audit

The original question is in [Washburne et al. 2017](https://doi.org/10.7717/peerj.2969),
Future work, p. 19. The [2019 graph formulation](https://doi.org/10.1002/ecm.1353)
and [placement adaptation](https://doi.org/10.1371/journal.pone.0217050) were checked.
The relevant classical comparison problems are explicitly credited:

- [Yi et al., 2024](https://arxiv.org/abs/2312.12835): one-mean clustering with
  outliers and its hardness.
- [Sudoso and Aloise, 2026](https://arxiv.org/abs/2611.13220): exact SDP methods
  for minimum-variance subset selection.
- [Fogel et al., 2015](https://doi.org/10.1137/130947362), Lemma 2.8:
  the one-dimensional consecutive-subset principle.
- [Karp, 1972](https://doi.org/10.1007/978-1-4684-2001-2_9): CLIQUE NP-completeness.

Searches did not identify an earlier publication of this exact phylofactor
transfer or count-table reduction. This is a limited literature assessment,
not a certified priority claim. Existing repository PRs on BWPD rarefaction,
cross-tree KR normalization and PTP optimization were excluded before selection.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT (GPT-6 Astra Pro), in a
multi-agent session, developed the mathematics, draft proof source, manuscript
and checks. No independent human line-by-line review is claimed.

Apache-2.0; see [`LICENSE`](../../../LICENSE).
