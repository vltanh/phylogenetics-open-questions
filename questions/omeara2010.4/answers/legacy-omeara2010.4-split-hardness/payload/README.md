# Exact species-split moves: signed cuts and default-weight hardness

**Question:** `omeara2010.4` — better joint-delimitation search moves, especially splitting one species into two. **Catalogue status: Partial. Result status: Claimed.**

For **both the published total-locus score and the per-species represented-locus score found in Brownie**, with exact neutral probabilities, the best split is NP-hard even when every gene has only three samples and the weight is the original default `1/2`. Both decision versions are NP-complete. For the total-locus score, a simple graph with `m` edges gives two triplet loci per edge and optimum

\[
\frac{m-\operatorname{MaxCut}(G)}{2m}.
\]

For the total-locus score, every arbitrary triplet profile has an exact signed graph-cut representation. This provides a practical exact oracle: pin a vertex cover of the negative coefficient graph, then solve ordinary minimum cuts. A cover of size `k` needs at most `(n−1) 2^k` flow calls. All-nonnegative coefficients give a polynomial case. The package includes an exact rational implementation.

**The represented-locus gap is now closed.** Add `m²+1` disjoint graph edges and use the same two-copy construction. With `M=m²+m+1`, graph cut target `K`, and `t=m−K`, the represented-locus score is at most `t/[2(M−t)]` exactly when the original graph has a cut of size at least `K`. The strict threshold forces active clone agreement and separates consecutive uncut-edge counts. This reduction has polynomial size.

**Scope matters.** Both results use exact neutral probabilities. Finite-precision software execution, a realized Monte Carlo lookup table, general gene trees, and every split placement in a larger species tree are outside the claims. The broad 2010 heuristic question remains Partial. The minimum-cut oracle applies to total-locus normalization; represented-locus examples use an explicitly exponential reference oracle.

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Research and prior-art ledger](RESEARCH.md), including work already answered in literature.
- [Verification and exact formal boundary](VERIFICATION.md).
- [Lean library](lean/SpeciesSplit/Main.lean), [standalone Challenge](lean/palomar/SpeciesSplit/Challenge.lean), and [Solution](lean/palomar/SpeciesSplit/Solution.lean).
- [Palomar submission instructions](SUBMISSION.md), comparator, v0.4 metadata, and deterministic archive builder.
- [Exact solver](tools/split.py), [independent literal-tree checks](checks/independent_review.py), and [solver checks](checks/verify.py).

## Run the exact solver

From this directory, using Python 3.10 or newer and its standard library:

```sh
python tools/split.py examples/triangle_loci.json
python tools/split.py examples/mixed_triplets.json
python tools/split.py examples/mixed_triplets_represented.json
python checks/verify.py
```

Input is JSON with `genes`, each `[a,b,c]` meaning `((a,b),c)`. Repeated arrays represent distinct loci. Optional rational strings `weight` and `null_match_probability` default to `1/2` and `1/3`. Output contains an exact rational optimum, a proper split, signed coefficients, the chosen negative-edge cover, and number of flow subproblems. The triangle example has optimum `1/6`.

```sh
python tools/split.py examples/triangle_graph.json --make-gadget
```

This generates the six-locus total-locus reduction. For the represented-locus padded reduction, run `python tools/split.py examples/triangle_graph_represented.json --make-gadget`; the output has 26 loci and threshold `1/24`. Set `"normalization": "represented"` to use the small-instance exhaustive reference oracle. The solver uses a greedy negative-edge cover; it makes no empirical speed claim for large biological data.

## Proof status

The paper and Lean draft follow the same finite proofs. **Lean was source-reviewed, not compiled.** No kernel-check, comparator-run, human peer-review, or Palomar acceptance is claimed. There are no placeholders in the library or Solution; the standalone Challenge deliberately contains theorem holes. The package is prepared for submission and a subsequent build/review, rather than being represented as already accepted.

The formal library proves literal triplet duplication, the finite neutral experiment, the canonical-profile signed-cut identity, clone scoring and alignment, both finite decision equivalences, explicit polynomial padding, represented-locus ratio bounds, and conditional-cut certificates. Grouping a parsed biological input into canonical rows, Simple Max Cut NP-completeness, polynomial bit complexity, and the standard max-flow algorithm are explained or cited in the paper, not asserted as formalized facts. The precise correspondence is in `VERIFICATION.md`.

## Relation to earlier work

The source problem is [O'Meara (2010), pp. 69–70](https://doi.org/10.1093/sysbio/syp077). Duplication-only bipartition methods already appear in [Ouangraoua–Swenson–Chauve (2011)](https://doi.org/10.1089/cmb.2011.0108); we do not claim them as new. [Fujisawa–Aswad–Barraclough (2016)](https://doi.org/10.1093/sysbio/syw028) solve a different Bayesian objective on a fixed guide tree. The claimed contributions are the combined-score default-weight reductions for both normalizations and the total-locus signed-cut oracle. Searches found no earlier repository approach to this question and no matching literature result; the ledger records the search limits.

AI-assisted draft; authorship and final submission approval remain for the repository maintainer. No source authors were contacted.
