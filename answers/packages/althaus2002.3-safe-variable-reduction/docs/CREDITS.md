# Credits and Lean correspondence

Ernst Althaus, Alberto Caprara, Hans-Peter Lenhof and Knut Reinert posed the question and developed the gapped-trace ILP, pairwise upper bounds and candidate reductions. Ernst Althaus and Stefan Canzar developed the Lagrangian approach. [Original paper](https://doi.org/10.1093/bioinformatics/18.suppl_2.s4) · [Journal sequel](https://doi.org/10.1007/s10107-005-0659-3) · [Lagrangian approach](https://doi.org/10.1007/s10878-008-9139-z)

The-Anh Vu-Le directed the research.

| Manuscript result | Lean declaration in `SafeTrace` |
| --- | --- |
| Theorem 1, pair graph and trace bijection | `canonicalWalk` |
| Theorem 1, forced variable splits its path at an arc | `forcedDecomposition` |
| Equation (1), gap-splitting premium in both directions | `cutPremium` |
| Equation (2), pair bound from the fragment bounds and unrestricted pair optimum | `projectedCutCap` |
| Theorem 2, common-cut sum bound | `sharedCut` |
| Theorem 3, full-variable box-dual bound | `fullDualBound` |
| Theorem 3, forced-one bound | `forcedDualBound` |
| Theorem 3, stopping certificate for full row feasibility and omitted-column prices | `pricedOptimum` |

The common-cut sum takes the realized cut and both projection caps as inputs. The manuscript supplies the alignment-wide cut construction, dynamic programming maxima, running time, and finite active-set iteration. The executable checks compare exact pair optimizations and scoring bounds on synthetic inputs, and evaluate finite LP certificates using rational arithmetic.
