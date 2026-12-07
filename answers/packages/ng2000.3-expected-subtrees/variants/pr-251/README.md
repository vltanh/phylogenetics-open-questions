# Uniform half-probabilities make rooted-subtree coherence NP-complete

For every fixed rational **0 < c ≤ 1/2**, the `c-EXPECTED SUBTREES` problem of Ng, Steel and Wormald (2000) is NP-complete. The hardness holds when every requested subtree is a rooted triple and **every prescribed marginal is exactly 1/2**.

A linear-size reduction transforms `m` BETWEENNESS constraints on `n` labels into one extra label and **8m raw triple requests**, with duplicate requests removable. Every feasible reduced instance has a witness of **two equally weighted caterpillars**. Conversely, every tree with positive mass in any feasible distribution yields a satisfying order through its ancestor depths relative to the extra label, with unrelated ties broken by label index.

This is a partial resolution of catalogue question **ng2000.3**. The original paper gives a polynomial compatibility test at the all-one endpoint.

## Paper and proof

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof source](lean/ExpectedSubtrees/Reduction.lean), using actual prefix-free binary leaf addresses and longest-common-prefix ancestor depths.
- [Independent Palomar Challenge](lean/palomar/ExpectedSubtrees/Challenge.lean), [Solution](lean/palomar/ExpectedSubtrees/Solution.lean), [Comparator configuration](lean/palomar/ExpectedSubtrees/comparator.json), and [v0.4 metadata](lean/formalization.yaml).
- [Research and scope record](RESEARCH.md) and [verification record](VERIFICATION.md).

The formal core proves the unrestricted equivalence between the constructed real-valued tree-mixture instance and BETWEENNESS, the two-tree witness equivalence, the exact `8m` raw-record count, and proper-query specification. It does not define Turing-machine NP-completeness. The published hardness of BETWEENNESS, the polynomial implementation cost, and the general rational certificate-size argument are explicitly identified paper arguments.

## Verification

Lean verifies the reduction and Comparator checks the Challenge against the Solution using Lean, NanoDa and verified Con-Ron. The project audit checks each library and Solution declaration against the permitted standard axioms. The [verification record](VERIFICATION.md) explains the formal scope.

The exact Python checks compare literal induced-tree restrictions with the ancestor comparison, enumerate betweenness instances on four labels and check the order-and-reversal witnesses.

These checks test the construction and its finite inequalities; they do not enumerate all real distributions.

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
cd docs && pdflatex paper.tex && pdflatex paper.tex
```

The pinned project uses Lean/Mathlib `v4.37.0-rc1`. To build and audit the proof:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ExpectedSubtrees/comparator.json
```

The submission project is `lean`, with `lean/formalization.yaml` and Comparator configuration `lean/palomar/ExpectedSubtrees/comparator.json`. The archive contains the standalone source package.

## Attribution

The original positive-confidence problem is in [Ng–Steel–Wormald (2000), Section 4](https://doi.org/10.1016/S0166-218X(99)00160-2). The reduction starts from [Opatrný's BETWEENNESS NP-completeness theorem](https://doi.org/10.1137/0208008). Exact-title and related-topic searches found no matching positive-confidence result, but priority remains subject to expert review.

The-Anh Vu-Le directed the work. OpenAI agents developed the proof, manuscript, source draft and checks; a coordinating agent independently reviewed the mathematical reduction and source. License: Apache-2.0, following the repository license.
