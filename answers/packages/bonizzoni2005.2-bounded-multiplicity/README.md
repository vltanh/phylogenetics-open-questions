# One bounded-copy gene tree: an exact consequence of five-tree hardness

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal reductions concern explicit binary trees, common-label and uniqueness predicates, prefix LCAs and objective identities. Computational hardness of the source problem is external. The transfer uses conventional LCA duplication counting and the published common-label source family. Unique labelling yields zero self-cost. The intermediate multiplicity bounds two through four are unresolved.

**Status: Partial.** This package concerns `bonizzoni2005.2` under the conventional **LCA minimum-duplication (MDP)** interpretation. The bounded-copy hardness conclusion is an explicit corollary of published work, not a claim to have discovered a new hardness framework.

## Result

Join five uniquely labelled gene trees that share one species under any binary backbone. For **every** candidate species tree,

\[
d(\text{joined tree},S)=\sum_{i=1}^5d(G_i,S)+4.
\]

The joined tree has at most five copies of each species and **exactly four apparent duplications**, all at the joining vertices. Each apparent duplication is detected by overlap of its two child species sets. The species labels and all input leaf occurrences are preserved.

[Blin et al. (2014)](https://doi.org/10.1016/j.tcs.2014.02.025) prove APX-hardness for five uniquely labelled gene trees. Their hard instances have shared scaffold species. The exact composition therefore gives:

- NP-completeness for the threshold version of **single-gene-tree MDP**, even with at most five copies of each species and exactly four apparent duplications.
- APX-hardness on the same class, and therefore on every multiplicity-at-most-`b` class with fixed `b >= 5`.
- Preservation of every optimal species topology, every threshold after adding four, and every additive approximation error.
- L-reduction constants `alpha = 5`, `beta = 1` on the positive-optimum published source family.

The reduction works more generally for every binary joining plan whose child subfamilies overlap at each join. The accompanying program constructs such a plan whenever the input-tree species-overlap graph is connected, even without one species shared by all inputs.

A uniquely labelled **single** gene tree has optimum zero by choosing itself as the species tree. Multiplicities two through four, exemplar-constrained variants, weak-map MDMT, and other event objectives are not settled here. In particular, this is separate from the existing `bonizzoni2005.1` MDMT package.

## Paper, code and formal statements

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Primitive definitions](lean/BoundedDup/Defs.lean) and [proof entry point](lean/BoundedDup/Main.lean).
- [Independent Challenge](lean/palomar/BoundedDup/Challenge.lean), [matching Solution](lean/palomar/BoundedDup/Solution.lean), [metadata](lean/palomar/BoundedDup/formalization.yaml), and [Comparator configuration](lean/palomar/BoundedDup/comparator.json).
- [Exact composition program](algorithm/compose.py), [example](algorithm/example.json), [independent checker](checks/verify.py), and [results](checks/results.json).
- [Source/model/novelty audit](AUDIT.md), [question record](QUESTION.json), and [submission instructions](SUBMISSION.md).

The Lean library derives the LCA as the greatest common prefix of actual binary root addresses. It proves that a shared species makes the two child LCAs comparable, so the joining vertex satisfies the conventional duplication predicate. No per-connector duplication premise is substituted for this argument. It also proves leaf multiplicity, apparent-event counts, exact optimization transfers, and invariance under finite unused-species edge expansions.

The paper's final section maps the mathematical statements to declarations. The published hardness theorem and its construction are credited external background. Complexity-class interpretation, ordinary graph pruning/address identification, and Python implementation/runtime accounting remain paper-level arguments.

## Verification status

The independent checker uses explicit species-tree vertices and parent-pointer LCAs. It tests objective shifts, minimizers, excess scores, thresholds, multiplicities, joining plans and unused-species insertions.

```sh
python3 checks/verify.py
python3 checks/static_audit.py
python3 algorithm/compose.py algorithm/example.json
python3 checks/package.py
```

[Local verification](SUBMISSION.md) gives the pinned Lean project and comparison configuration.

## Credits

The source hardness belongs to Blin, Bonizzoni, Dondi, Rizzi and Sikora; the apparent-duplication observation is standard and credited in the paper. Apache-2.0 applies to this package's new source material.
