# Source and verification report

The package claims a deterministic polynomial-time factor-n approximation for complete, unweighted Minimum Quartet Inconsistency, and factor cn for every fixed c>0 and sufficiently large n. It answers the factor-n alternative of `gramm2001.1`. The constant-factor alternative is not claimed. The result remains **Claimed** because this is an unpublished answer of this project. Published ingredients are credited as ingredients rather than a published resolution of the original question.

## Original question and model

Gramm and Niedermeier, *Minimum Quartet Inconsistency Is Fixed Parameter Tractable*, CPM 2001, Section 1, p.242, define an input with exactly one topology for each four-taxon subset. They ask whether the known quadratic approximation can be improved to factor at most n or a constant. The complete unweighted model in `Models.lean` matches that question: `Profile` gives one of three topology tags; `choose 4 (List.range n)` is the exact input domain; `onLabels n` requires a permutation of all n distinct labels; `score` counts exact disagreements on that domain. The rooted problem similarly uses all three-subsets. A rooted binary representation encodes an unrooted quartet tree by suppressing its root; the tag invariance and outgroup rerooting bridges are proved.

Primary source PDF SHA-256: `d043200813127d096846baca3b2eae98d03ab1f2824cff8daca1d31ff3f4f548`. [Original source](https://doi.org/10.1007/3-540-48194-x_23).

`polyApprox` retains the original quantifier order: one finite-state tape machine, polynomial coefficient and exponent for each fixed approximation factor, then every positive taxon count and every input profile. `executes` counts actual transitions on the original three-symbol tape alphabet. Theorems do not assume the availability of a solver, a capacity matrix, a candidate tree or a polynomial-time execution.

## Original statements and definitions

All 129 declarations in the nine original Lean files preserve their original definition bodies or theorem types after whitespace normalization, the two parsing fixes and the mechanical module relocation below. The original declaration bodies in Defs and Models are consolidated into one shared `Defs.lean` block; `Models.lean` is a public-import compatibility shim. This shared block is byte-identical to the independent Challenge prefix. The original toolchain, Lake configuration, dependency manifest and 17-target Comparator configuration remain byte-identical. The independent Challenge retains every original statement. [Machine-readable comparison](original-fidelity.json).

| Packaging or parsing fix | Scope | Mathematical effect |
| --- | --- | --- |
| Rename local binder `matches` to `isMatching` | `predict` in Models and its independent Challenge copy | Alpha-renaming only; identical first-match and default-edge computation |
| Write `≤ m` instead of `≤m` | The same `good_backbone` hypothesis in library, Challenge and Solution | Prevents parsing as a different imported notation; the intended inequality is unchanged |
| Consolidate the original Models definitions into Defs | Identical shared declaration order in the library and independent Challenge; Models remains a public-import shim | No definition body changes; prevents different generated matcher names (`labels.match_1` versus `summarize.match_1`) from failing exact constant comparison |

No original target was weakened, removed or replaced by a numerical surrogate. All five original research obligations are proved, including the original uniform machine statements.

## Proof inventory and route

| Manuscript result | Original declaration | Main checked construction |
| --- | --- | --- |
| Theorem 1 | `anchored_approx` | Four-leaf witness classification, anchored error averaging, rerooting, literal rooted-input conversion, machine calls, full quartet score and minimum selection |
| Lemma 2 | `good_backbone` | Labeled-tree depth-first intervals, one anchor per block, finite product sampling, unique attachment prediction and bounded erroneous placements |
| Lemma 3 | `weighted_decomposition` | Marked local fragments, actual installation contexts, all group-membership cases, unique owning edge and exact weighted loss identity |
| Theorem 4 | `dense_rooted` | Balanced backbone/corrections, explicit projected requests and sanitation, weighted Min-Cut-Split, local installation and global density split |
| Theorem 5 | `quartet_linear` | The same anchored transfer with ε=c/8, the explicit large-n inequality and exact finite exceptions |

The twelve original supporting targets remain in the 17-target comparison. Additional reusable proofs connect every implementation representation to these original objects: tree codecs, sorted subset streams, finite edge IDs and renamed clades, marker encoding, classes and local request streams, indexed local families and the installed output tree.

The constructive objective `projectedProblem` is not chosen from the existential decomposition theorem. It computes each query's owner, fixed cost and local request and proves the same exact identity by the same cases. Sanitation handles uncovered or repeated labels as fixed loss, preserving the objective; proper covered requests reach the solver. The original decomposition theorem keeps its source hypotheses even where a helper is more general.

The weighted backend constructs actual unary capacity bytes from the encoded vertex/request list, searches residual paths, performs unit augmentations, selects an all-terminal global cut and builds a binary tree using a recursive agenda. It proves both the exact labels and the weighted `(s−2)` approximation. The runtime is polynomial in the unary wire length; request weights are bounded by the original input and are not amplified exponentially.

The rooted frontend enumerates a finite family of fixed backbone templates. Its actual mixed-bound loops enumerate anchor labels and numeric corrections. An adjacent-comparison controller rejects non-increasing anchors. Each accepted body reads the literal profile to compute prediction, applies corrections, constructs all local problems, calls the proved backend, installs their actual output trees, computes the exact full rooted score and keeps the minimum. The finite template/count family contains concrete controllers for all branches. A proof-only token history records which branches were visited; no history table, mathematical profile function or certification test is used as a runtime instruction.

The low-error branch follows the source backbone sampling and correction argument. The high-error branch uses the universal complete-input score bound. The selected candidate is no worse than the certified good branch, including when the local solver has several valid minimum cuts. `source_parameters` chooses the fixed backbone and correction budget before the runtime input is quantified.

The word-register language contains only fixed-register bit push, pop and halt instructions. Its verified finite-control compiler simulates these on the original tape alphabet, with an explicit polynomial clock and exact input/output placement. Supplied original machine calls have an explicit two-stack simulation. For the finitely many small taxon counts, a fixed finite-control table realizes exact minimizers; the table is independent of runtime input. The final original theorem uses this actual finite-exception construction.

## Representation and implementation details

The mathematical proof route is preserved. The verified controller keeps large-group and duplicate-correction candidates rather than applying the optional group-size discard in the manuscript's high-level description. This enlarges the candidate set; the source good candidate is still present and full-score minimum selection is at least as good. The polynomial degree remains fixed because the backbone size and maximum number of corrections depend only on the chosen coefficient. This detail is stated in the manuscript and metadata.

Fixed templates use labels `0,…,b−1`, renamed by an increasing runtime anchor tuple. Local marker labels use `none ↔ 0` and `some x ↔ x+1`; inverse, exact-label and score bridges are proved. The local minimum-cut implementation may select any genuine minimum cut, rather than being definitionally equal to an earlier functional tie choice. The soundness theorem quantifies over every actual local family satisfying the proved certificates, so tie behavior is immaterial.

The route checker records the five named result wrappers. The rooted implementation invokes the corresponding lower-level sampling and explicit decomposition constructions directly; their wrapper declarations are not dependencies in the compiled term. Any accepted wrapper-level route difference is documented in `route_differences.tsv`, and the constructive route is described above.

## Verification

The pinned full build and exact 17-target axiom audit pass. The exhaustive import-all audit checks 13,566 declarations; con-ron accepts 19,149 declarations in verified mode, and NanoDa and Lean also accept the solution. Original-type comparison and actual kernel results are recorded in `checks/kernel-verification.json`. Every checked library declaration, including private/generated helpers, is restricted to `propext`, `Classical.choice` and `Quot.sound`. Only the independent Challenge contains its 17 intentional holes. Static checks are reported separately from actual compiler/kernel executions.

The Python companion passed 105 decorated-tree decompositions, 225 pairs of rooted four-leaf restrictions, 1,050 three-anchor placement cases and 85 finite solver-oracle checks. These are reproducible finite checks rather than evidence for the asymptotic theorem. The complete proofs do not depend on their output. The rebuilt four-page manuscript was checked as extracted text and visually on its first and final pages. The archive builder checks exact source parity, every payload SHA-256 and CRC, fixed metadata and the external archive checksum.

## Literature and duplicate review

The original question is theoretical and concerns complete unweighted MQI. A search refreshed on 2026-12-01 reviewed minimum rather than maximum quartet consistency, linear-factor approximation, cleaning, low-error exact recovery, weighted consensus and rooted-triplet approximation. No independently published factor-n answer or independent formalization of this result was located. This is a search result, not a proof of novelty; the catalogue classification remains Claimed.

Byrka, Guillemot and Jansson, *New results on optimizing rooted triplets consistency*, Discrete Applied Mathematics 158 (2010), §2, p.1139, explicitly give the weighted `(n−2)` Min-Cut-Split approximation. This is prior literature, proved constructively here and credited in the manuscript and metadata. Author PDF SHA-256: `72142d7ec0b03adf812e2f50e4f56143196cde7c4a1107afe2d61f9a9d9a450b`. The similarly named local library paper by a different Byrka coauthor group is not used as this source. [Primary author PDF](https://www.df.lth.se/~jj/Publications/MaxRTC6_DAM_2010.pdf) · [DOI](https://doi.org/10.1016/j.dam.2010.03.004).

Wu, You and Lin (2006) provide low-error anchor averaging and exact recovery when the error budget is a fixed linear function of the taxa count. The maximum-agreement PTAS supplies an additive bound for the complementary minimum objective. Della Vedova et al. (2002) give a cleaning guarantee and conjecture a linear guarantee for a different pair-merging procedure. Lin's 2026 preprint concerns subexponential exact computation. These sources do not supply the claimed full-input approximation. Weighted quartet consensus has a different tree-collection input. [Wu et al.](https://doi.org/10.1016/j.ipl.2006.05.013) · [Maximum-agreement PTAS](https://doi.org/10.1137/S0097539799361683) · [SODA abstract](https://doi.org/10.1145/545381.545497) · [Exact algorithm](https://arxiv.org/abs/2611.01569).

The internal catalogue/history review found this package to be the canonical submission of this claimed answer, rather than a separate duplicate contribution. Historical source snapshots are retained outside this standalone package by the integration repository.

## Remaining questions

A constant-factor guarantee for arbitrary complete MQI remains open here. A much smaller search degree, a useful implementation, or an analysis of the distinct pair-merging conjecture would be further results. Practical benchmarking is not required for the present theoretical claim. Earlier hardness results, maximum-agreement PTAS proofs and the cited exact algorithms are contextual background, not additional claims formalized by this package.
