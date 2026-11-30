# Source, scope, and verification audit

Audit date: 29 November 2026. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Source interpretation

| Primary source | Checked content | Consequence for this draft |
| --- | --- | --- |
| Nipperess and Matsen (2013), [DOI](https://doi.org/10.1111/2041-210X.12042), [author PDF](https://matsen.fhcrc.org/papers/nipperess2013mean.pdf) | Exact rarefaction mean and variance for Faith's PD; concluding nonlinear abundance-sensitive extensions | The intended target is the distribution of a statistic under finite sampling without replacement. |
| Chao, Chiu and Jost (2010), [DOI](https://doi.org/10.1098/rstb.2010.0272) | Hill-number phylogenetic diversity, order-one exponential form, total diversity versus mean diversity | Include the factor T in total D1, hence T^s in every real moment. |
| Hsieh and Chao (2017), [DOI](https://doi.org/10.1093/sysbio/syw073), equations (3a,b), (4), (6), (8) | Realized normalization depends on weighted lineage lengths; rarefaction curves transform expected branch-frequency profiles | On clock trees the lineage normalizer is constant. The transformed-profile curve differs from the mean of the realized nonlinear statistic. The Jensen comparison concerns different targets. |
| Kschischang, Frey and Loeliger (2001), [DOI](https://doi.org/10.1109/18.910572), [author PDF](https://www.isiweb.ee.ethz.ch/papers/arch/aloe-2001-1.pdf) | Sum-product computation on factor graphs | Credit the generic computational principle as classical; claim only this exact specialization and its accompanying guarantees. |

The Chao and Hsieh papers were read from the public PDFs linked by the authors' [publication page](https://sites.google.com/view/chao-lab-website/publication2025-04-16), as publisher/PMC access was intermittent. The author-hosted Nipperess PDF was also read. A focused search of these primary papers, their citations and current related rarefaction references found no identical exact nonlinear-moment tree recurrence. This is not an exhaustive literature review or a certification of novelty. The catalogue itself marks the broader question as partially resolved.

## Exact scope

The observation model is finite and conditional on the observed individuals and fixed reference tree. Repeated observations at a taxon remain distinguishable. Every m-subset has equal probability. Branch counts are dependent; their dependence is handled by an actual subset bijection at each fork.

The generic product theorem allows any finite binary tree, any finite tip abundances, any real local count response, and any target count. Binary refinements let length-based responses represent arbitrary branching degrees. The clock specialization proves the normalizer from the length identity, rather than replacing a random nonclock normalizer by its observed mean. Its biological assumptions are nonnegative lengths, a common positive root-to-tip length T, and 1 ≤ m ≤ N. The algebraic Lean theorem is slightly more general: the fixed-scale statistic is defined for any tree, and total division sets an empty-family average to zero. The paper states these conventions explicitly.

The draft does not compute realized q=1 moments on arbitrary nonclock trees. Nor does it resolve q=2, whose reciprocal of a sum does not factor into these local responses. Additional state or another argument would be needed. No uncertainty over placements or reference trees, unseen-species extrapolation, or unconditional sampling variance is included.

## Correspondence and review

The 17 exported results are mapped to all numbered paper results in `checks/exports.json`, the README and the manuscript. The library `Defs.lean` is copied literally into the standalone Challenge, which imports only Mathlib. The Solution imports the substantive library and restates every Challenge signature literally. The paper proves the recurrence from actual subsets, then specializes the product weight to the exponential of normalized entropy; the Lean draft follows the same route. The paper's complexity explanation concerns arrays filled once in postorder, whereas the formal cost target proves the explicitly specified recursive budget bound. No extracted-code runtime theorem is claimed.

The drafting agent reviewed the algebra, proof structure and Mathlib declaration signatures against source at the pinned revision. A separate coordinating agent reviewed the finite-subset counting/convolution model and Jensen API uses, and caught corrections to convexity namespace qualification and unary-input handling. This is agent source review, not kernel validation or human peer review.

## Checks actually executed

- Independent direct enumeration of actual individual subsets: 224 signed rational product cases, exactly equal to the recurrence.
- 224 exact binomial normalizations.
- 756 nonlinear moment comparisons at 70 decimal digits, including negative and fractional orders, with relative/absolute tolerance 1e-60.
- Per-subset clock-lineage identities, direct central variance, Jensen comparisons, the (2,1) example, unary/multifurcating adapters and explicit nonclock rejection.
- Literal definitions and theorem-signature comparisons; 17 comparator targets; source scan excluding intentional Challenge holes; dependency-pin checks.
- Metadata validation against the formalization.yaml v0.4 schema.
- PDF compilation with pdflatex, text extraction, and visual inspection of all five rendered pages.

## Checks deliberately not executed

Lean compilation/elaboration, kernel verification, the enforcing axiom audit, Palomar Comparator/NanoDa, and external Palomar submission have not been run. The proof library and Solution have no intentional `sorry`, `admit`, custom `axiom`, or `unsafe` declarations; this source observation does not prove successful elaboration. The intended permitted axiom set is `propext`, `Classical.choice`, `Quot.sound`; actual dependency closure awaits the included audit. The Challenge's 17 `sorry` placeholders are intentional, independent theorem statements.

The Python nonlinear calculations are numerical Decimal calculations, not exact transcendental or interval-certified values. Fraction-valued generic product checks are exact. Finite computations validate examples and implementation behavior, not the universal mathematics. The unit-cost operation count excludes bit complexity and exp/log evaluation cost.
