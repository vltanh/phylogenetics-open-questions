# One bounded-copy gene tree: an exact consequence of five-tree hardness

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

The Lean draft derives the LCA as the greatest common prefix of actual binary root addresses. It proves that a shared species makes the two child LCAs comparable, so the joining vertex satisfies the conventional duplication predicate. No per-connector duplication premise is substituted for this argument. It also proves leaf multiplicity, apparent-event counts, exact optimization transfers, and invariance under finite unused-species edge expansions.

There are **25 standalone Palomar targets**. The paper's final section maps the mathematical statements to declarations. The published hardness theorem and its construction are credited external background. Complexity-class interpretation, ordinary graph pruning/address identification, and Python implementation/runtime accounting remain paper-level arguments.

## Verification status

**Lean is source-reviewed and uncompiled.** Static review does not certify elaboration or kernel acceptance. No Comparator, NanoDa, actual axiom extraction, human peer review, or Palomar submission/acceptance is claimed. Only the standalone Challenge has intentional proof holes.

Independent exact checks use explicit species-tree vertices and parent-pointer LCAs, separate from the program's address calculation. They pass 59,375 objective identities across 4,775 instances, 18,048 threshold checks, 4,775 apparent-count checks, 480 five-copy instances, 2,733 connected forests and 642 disconnected rejections, 1,070 unique-label zero cases, 3,452 unused-species insertions, and 14,088 exact rational approximation implications. Each finite optimization comparison also checks the complete minimizer set and additive excesses.

```sh
python3 checks/verify.py
python3 checks/static_audit.py
python3 algorithm/compose.py algorithm/example.json
python3 checks/package.py
```

The future machine-checking commands are in [SUBMISSION.md](SUBMISSION.md). Dependencies are pinned to Lean/Mathlib `v4.37.0-rc1`; no cache or compiled object is included.

## Credits

The-Anh Vu-Le directed the investigation. OpenAI ChatGPT agents performed the literature/repository audit, derived the explicit corollary and structural refinements, wrote the proof drafts and checker, and reviewed the source correspondence. The source hardness belongs to Blin, Bonizzoni, Dondi, Rizzi and Sikora; the apparent-duplication observation is standard and credited in the paper. Apache-2.0 applies to this package's new source material.
