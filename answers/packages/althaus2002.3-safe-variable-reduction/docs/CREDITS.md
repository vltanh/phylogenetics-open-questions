# Credits and correspondence

Ernst Althaus, Alberto Caprara, Hans-Peter Lenhof and Knut Reinert posed the question and developed the gapped-trace ILP, pairwise upper bounds and candidate reductions. Ernst Althaus and Stefan Canzar developed the later Lagrangian approach. [Original paper](https://doi.org/10.1093/bioinformatics/18.suppl_2.s4) · [Journal sequel](https://doi.org/10.1007/s10107-005-0659-3) · [Lagrangian sequel](https://doi.org/10.1007/s10878-008-9139-z)

The-Anh Vu-Le directed the research. OpenAI Codex derived the gap-aware bounds and counterexamples, verified the full-column box-dual certificate, and prepared exact checks and draft Lean. Related catalogue work records the published improvements to solving the LP relaxation. [PR #1046](https://github.com/vltanh/phylogenetics-open-questions/pull/1046)

| Manuscript result | Draft Lean target |
| --- | --- |
| Theorem 1, pair graph and trace bijection | `canonicalWalk` |
| Theorem 1, forced variable splits its path at an arc | `forcedDecomposition` |
| Equations (1)–(2), gap-splitting correction | `cutPremium` |
| Theorem 2, common-cut sum bound | `sharedCut` |
| Theorem 3, full-variable box-dual bound | `fullDualBound` |
| Theorem 3, forced-one bound | `forcedDualBound` |
| Theorem 3, simultaneous separation and pricing certificate | `pricedOptimum` |

Lean encodes both gap orientations and the actual indexed run labels. The common-cut sum uses the supplied realized cut and the cap bounds on its two projections. Running time, the finite active-set loop and benchmark scope are described in the paper. All seven proofs remain unfinished. Lean and Comparator compilation were deferred.
