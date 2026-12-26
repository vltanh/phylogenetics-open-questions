# Similarity-guided multiple neighbor joining

The algorithm applies split similarity to locally length-admissible
neighbor-joining choices. It addresses [da Silva et al., p. 533](https://geneticsmr.com/wp-content/uploads/2024/04/4-3-wob03.pdf#page=9).

- Exact search retains a record per split set. A sharp Robinson–Foulds
  lower bound over compatible refinements and a BME length lower bound
  prune branches that violate a reference radius or score cap.
- The bounded search starts with the shortest candidate in each
  eligible frontier and selects further states by farthest-first
  split distance. It guarantees half the best minimum pairwise
  split distance in that frontier. Early beam choices determine
  which later candidates are available.

[Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), [theorem map](docs/theorem-map.tsv) and [standalone Palomar archive](submission/palomar-submission.tar.gz).

## Primary sources

Da Silva et al. define the local total-length threshold and observe
duplicate outputs on pp. 529–530. Their example on p. 531 uses relative
slack 0.0002, measured from the best pairing at the same state. Pearson,
Robins and Zhang use separate quality and diversity quotas, with the
diversity tiers indexed by split distance to a best partial solution.
Their partition-distance convention counts splits missing from one side
on final binary trees. The distance here counts the symmetric difference.
Matsen's Theorem 19 bounds rooted subtree-prune-and-regraft distance
sharply over completions, and Algorithm 22 uses the bound in a
multiple-matrix tree search. Davidson and Martín del Campo distinguish
agglomeration orders from unrooted outputs in their NJ decision-cone
analysis. [Da Silva et al.](https://geneticsmr.com/wp-content/uploads/2024/04/4-3-wob03.pdf),
[Pearson et al.](https://doi.org/10.1093/oxfordjournals.molbev.a026165),
[Matsen](https://matsen.fhcrc.org/papers/matsen2010constnj.pdf),
[Davidson and Martín del Campo](https://arxiv.org/abs/2007.09345).

## Run the search

Use a JSON square array of symmetric rational dissimilarities with a
zero diagonal. Integers, finite decimals and rational strings are
accepted. Each tree has an unweighted Newick topology labelled `t0`,
`t1`, and so on, with a separate exact BME length and list of
nontrivial split masks. A mask uses the smaller integer of its
complementary sides. A reference must specify a complete binary split set.

```sh
python3 checks/mnj.py checks/quartet.json --relative 0.0002
python3 checks/mnj.py checks/quartet.json --absolute 2 --max-length 6 --reference 3 --radius 0
python3 checks/mnj.py checks/quartet.json --absolute 2 --beam 2 --beam-slack 1
python3 -B checks/verify.py
python3 -B checks/check_frontier.py
```

The checkers compare history expansion, graph-based BME and partial
star lengths, exact reference and length corridors, and integrated beam
selection. The exact search can take exponential time. Evaluation
of biological accuracy and reproduction of the published case study
remain open.

## Lean verification

Lean proves the reachable-state distance and settled-sum invariants,
the join scoring equation, the reference lower bound and its equality
criterion, the row-minimum inequality under row-normalized coefficients,
and the farthest-first bound. The manuscript supplies the split
reconstruction and topology deduplication argument, existence of a
compatible refinement attaining the reference bound, the BME
coefficient normalization, and the cherry counting argument.

The [axiom audit](lean/scripts/Audit.lean) covers the solution declarations.
Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
