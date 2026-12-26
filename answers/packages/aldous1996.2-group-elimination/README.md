# Group elimination for Markov branching cladograms

**Partial · aldous1996.2.** The only exchangeable, sampling-consistent binary Markov branching families with group elimination are the comb, uniform (PDA), and Yule families. Four tests through eight leaves restrict the probability of a balanced quartet to zero, one fifth, or one third. Group elimination at larger sizes determines every root split from that probability. An explicit infinite branching rule passes every test through seven leaves and has a different quartet probability. [Draft paper](docs/paper.pdf) · [Manuscript source](docs/paper.tex)

Aldous allowed arbitrary exchangeable families in Conjecture 2. Markov branching requires the two subtrees to evolve independently given the root split. The unrestricted conjecture remains open. For mixtures that choose one of the three families once per tree, a six-leaf calculation excludes every nontrivial mixture, including any such mixture outside the Markov branching class.

## Prior work

Aldous gave the three examples, the unrestricted conjecture, and a six-leaf calculation against infinite-parameter beta splitting. McKenzie's thesis proves group elimination for the named examples. McCullagh, Pitman and Winkel give the consistent root-split recursion in Proposition 1 and identify the binary Gibbs product-form class with beta splitting in Theorem 2. The classification here requires no Gibbs product form. The repository catalogue, drafts, historical PR titles and bodies, and primary literature searches for the conjecture, deletion of a clade, and group elimination did not yield this classification or its eight-leaf threshold. [Aldous, §§3–4](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf) · [McKenzie, 2000](https://doi.org/10.26021/1542) · [McCullagh, Pitman and Winkel, 2008](https://arxiv.org/pdf/0704.0945) · [Steel's 2012 statement of the conjecture](https://www.lirmm.fr/mceb2012/slides/Steel.pdf#page=9)

## Manuscript and Lean

| Manuscript | Compared declarations |
| --- | --- |
| Theorem 1, the two presentations of a sampling-consistent splitting rule | `normalized_representation`, `pascal_representation` |
| Theorem 2, elimination on every specified survivor pattern | `elimination_iff_root` |
| Theorem 3, quartet equation | `quartet_equation` |
| Theorem 4, uniqueness from a prescribed quartet split | `determined_by_four` |
| Theorem 5, four explicit finite tests | `four_tests_trichotomy` |
| Theorem 6, existence and classification at every size | `model_examples`, `classification` |
| Theorem 7, fixed mixtures | `mixture_classification` |
| Theorem 8, sharp seven-to-eight-leaf obstruction | `seven_leaf_obstruction` |

The Lean table indices are one smaller than the corresponding leaf counts in the manuscript. The function `split` uses ordinary leaf counts. In particular `split W 2 2` denotes one specified balanced bipartition. Three choices of that bipartition give the probability of the balanced shape. [Shared model](lean/GroupElimination/Defs.lean) · [Challenge](lean/palomar/GroupElimination/Challenge.lean) · [Solution](lean/palomar/GroupElimination/Solution.lean)

## Reproduction

The independent Python check enumerates rooted shapes, deletes each possible clade by traversal, and compares the exact rational joint law with its prescribed marginal product. It checks 600 combinations of sizes, clade sizes, survivor shapes and models through ten leaves, plus the six-leaf trie counterexample. The axiom audit checks all 946 declarations of the libraries and solution. The only placeholders are the ten independent Challenge goals.

```sh
python3 checks/verify.py
(cd docs && latexmk -pdf paper.tex)
cd lean
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GroupElimination/comparator.json
```

The standalone package contains a root Apache 2.0 license and uses project path `lean`. The repository-relative configuration is `lean/palomar/GroupElimination/comparator.json` and metadata is `lean/palomar/GroupElimination/formalization.yaml`. [Metadata](lean/palomar/GroupElimination/formalization.yaml) · [License](LICENSE) · [Credits](docs/CREDITS.md)
