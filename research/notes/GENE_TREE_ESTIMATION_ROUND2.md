# Gene-tree estimation research round 2

Date: 29 November 2026. Catalogue: [`questions.tsv`](../../questions.tsv).

Three agents investigated separate questions in parallel, with mathematical cross-review by the integration agent. The first priority was a longstanding question with a broad complexity consequence; the other tracks sought a small explicit optimization obstruction and a general distance-method characterization. Each result has its own directory, following the repository's Fischer–Pott reference layout.

## Results and priority

| Priority | Question | Result | Package |
| --- | --- | --- | --- |
| 1 | `dcm2.2` (1999), repeated as `wu2008.2` (2009) | Binary, fully observed, unweighted optimal parsimony refinement is NP-complete already at maximum degree four, with all unresolved vertices on a path. The reduction has exact optimum `2n² + (2n−2)m − α(G)` and explicit certificates in both directions. Hardness persists with linearly many sites. | [Degree-four refinement](../../drafts/dcm2.2-bounded-degree-parsimony/variants/dcm2.2-binary-degree-four-refinement/) |
| 2 | `fastdnaml.1` (1994) | A three-taxon, thirteen-site K2P likelihood has two strict interior peaks and a strictly suboptimal Newton fixed point, including in ordinary branch-length coordinates. Replication gives arbitrarily long examples; a fifty-two-site version has uniform empirical base frequencies in every taxon. | [Branchwise Newton obstruction](../../drafts/fastdnaml.1-three-taxon-newton/) |
| 3 | `kim2019.1` (2019) | With two-source linear admixture, every five-taxon NJ output whose new taxon is central restricts to a minimizing original quartet. The statement allows all NJ ties and nonadditive distances. A strict-metric three-source example, together with scaling and pendant extensions, proves that the two-source hypothesis matters. | [Central-leaf NJ stability](../../drafts/kim2019.1-central-admixture-stability/) |

The catalogue marks the parsimony and two-source NJ questions **claimed**, meaning settled by these research drafts rather than by a published, independently reviewed result. The fastDNAml question remains **partial**: an explicit branchwise obstruction does not analyze its complete implementation, safeguards, branch cycling, or topology search. The two parsimony catalogue rows describe the same mathematical question and therefore share one package.

## Why these questions

The bounded-degree problem was explicitly posed in the [1999 DCM2 paper](https://cdn.aaai.org/ISMB/1999/ISMB99-015.pdf) and repeated for degree four by [Wu, Moulton, and Steel](https://doi.org/10.1109/TCBB.2008.102). Degree three has no unresolved internal vertex, so degree four is the first possible hardness threshold. The new reduction fixes the alphabet to two states and derives its score from actual globally labelled site trees. The earlier bounded-degree hardness in [Bonet et al.](https://doi.org/10.1089/cmb.1998.5.391) concerns compatibility; their binary parsimony hardness permits unbounded degree. For the linear-site strengthening, [Garey, Johnson, and Stockmeyer, Theorem 2.6](https://www.acs.uwinnipeg.ca/ychen2/journalpapers/Garey-Johnson-2maxsat.pdf) gives Node Cover hardness at maximum graph degree three. Taking complements gives Independent Set on those same graphs, where `m ≤ 3n/2`.

The Newton question dates to [Olsen et al. (1994)](https://doi.org/10.1093/bioinformatics/10.1.41). Single-branch K2P multimodality is already established by [Dinh and Matsen (2017)](https://doi.org/10.1214/16-AAP1240). The contribution here is the small, directly evaluable alignment and its exact nondegenerate suboptimal-peak certificate, not a first proof of multimodality. No minimum-site claim is made.

The NJ question in [Kim et al. (2019), Section 4.1](https://doi.org/10.1007/s11538-018-0444-0) concerns a structural exclusion observed in simulations. The [2024 geometric analysis by Zhang et al.](https://doi.org/10.1101/2024.10.18.619141) supplies relevant clustering-order results and leaves source-tree stability as a further direction. The present comparison identities prove the central-leaf exclusion for arbitrary source entries, subject only to a positive donor distance and an interior mixture. They also identify a sharp failure when three donors contribute.

## Deferred and excluded routes

* The four packages in [existing PR #14](https://github.com/vltanh/phylogenetics-open-questions/pull/14), addressing `tuffley1997.1`, `neyman1971.1`, `huggins2011.1`, and `tria2010.3`, were excluded to avoid duplicate work.
* For `gascuel2010.1`, the subcritical Yule/parsimony monotonicity conjecture already has a proof claim in Heyang Li's [*Ancestral Reconstruction: Comparing Majority Rule with Parsimony*, Theorem 2.0.2](https://www.canterbury.ac.nz/content/dam/uoc-main-site/documents/pdfs/d-other/Ancestral%20state%20reconstruction.pdf). We stopped this route rather than present that case as new. The existing catalogue row was left unchanged; this round did not review the whole manuscript or settle every parameter regime.
* For `farach1995.1`, [Agarwala et al., *On the Approximability of Numerical Taxonomy*](https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf) already give a quadratic-time 3-approximation and hardness below 9/8 for unrestricted additive infinity-norm fitting ([journal version](https://doi.org/10.1137/S0097539795296334)). The bridge to the catalogue's exact one-sided minimum-increment formulation was not established: a proposed pendant-padding reverse direction can violate metric or nonnegative-edge requirements. This route was parked; neither that exact formulation nor the intermediate bounded-rate models of `farach1995.2` are claimed settled here.
* For `bionj.2` and `bionj.3`, [Gascuel's 2000 optimization-principle paper](https://doi.org/10.1093/oxfordjournals.molbev.a026319), the [minimum-variance-reduction paper](https://doi.org/10.1007/s003570000005), and [Criscuolo–Gascuel (2008)](https://doi.org/10.1186/1471-2105-9-166) already develop closely related variance/least-squares generalizations. We stopped because of substantial prior-work overlap, without claiming a new solution or changing those catalogue statuses.

## Verification performed

All three pinned Lean builds and axiom audits passed. Lean and NanoDa accepted 10 parsimony, eight likelihood and 22 neighbor-joining Comparator targets.

The following checks were performed:

* Parsimony: independent Fitch and Sankoff evaluations on 4,647 actual site trees; all 254,253 graph/refinement pairs for the 1,099 simple graphs through five vertices; score identities and independent-set extraction. A separate integration-side Sankoff derivation also checked every graph through four vertices.
* Likelihood: exact rational four-state probability sums, the derivative polynomial, interval monotonicity certificates, a likelihood ratio exceeding `1001/1000`, and the fifty-two-site base counts. The integration agent independently rederived the probabilities and quartic; another agent reviewed the analysis argument and its pinned Mathlib APIs.
* NJ: exact algebraic comparison identities; 1,000 rational two-source instances; the strict-metric three-parent witness and nine scaled/pendant variants. Another agent independently recomputed all eight comparison identities and the entire two-stage counterexample.
* Packaging: theorem signatures agree between Challenge and Solution; shared definitions are either copied identically or imported from a theorem-free module; proof libraries and Solutions contain no `sorry`, `admit`, or custom axioms. Intentional specification holes occur only in Challenge files. Metadata is validated against the formalization registry v0.4 schema. The manuscripts are rendered and visually inspected.

Each package gives the exact paper-to-Lean correspondence. In the parsimony package, Fitch correctness, the elementary translation from local resolutions to graph refinements, polynomial-time encoding, and published Independent Set hardness are explicit background or paper-level steps. The formal reduction does not assume its own score formula or certificate equivalence.

## Palomar handoff

| Package | Lean project directory | Comparator configuration | Target count |
| --- | --- | --- | ---: |
| Parsimony | `drafts/dcm2.2-binary-degree-four-refinement/lean` | `palomar/DegreeFour/comparator.json` | 10 |
| Likelihood | `drafts/fastdnaml.1-three-taxon-newton/lean` | `palomar/ThreeTaxonNewton/comparator.json` | 8 |
| NJ | `drafts/kim2019.1-central-admixture-stability/lean` | `palomar/CentralAdmixture/comparator.json` | 22 |

The packages contain manuscript source/PDF, Lean source, independent Challenge and Solution modules, pinned dependency manifests, audit commands, comparator configurations, v0.4 metadata, and submission instructions. Use the immutable PR commit as the submission revision. The packages are prepared for the next verification/submission step; no Palomar submission or acceptance is asserted.

## Remaining questions

The parsimony result settles the maximum-degree dichotomy for an unrestricted number of binary sites; it leaves useful parameterized algorithms and practical heuristics to study. The likelihood example leaves the behavior of the full fastDNAml implementation and the minimum size of such a witness open. The NJ theorem concerns exactly four original taxa plus one admixed taxon; it does not establish preservation for larger trees, nonlinear admixture, zero donor distance, or one-parent endpoints. Independent mathematical review and a fuller novelty assessment remain appropriate for all three drafts.
