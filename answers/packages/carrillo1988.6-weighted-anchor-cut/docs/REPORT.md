# Source and formalization audit

The package gives a complete mathematical classification for its stated single-anchor problem. Its contribution is **Claimed**, and all 16 original formal targets are **Verified**. Carrillo–Lipman’s broader historical proposal to study pair-weighted and pair-specific scoring already has published literature answers. The new restricted threshold is not represented as a literature solution.

## Literal question and prior models

Carrillo–Lipman Section 8, p. 1081, proposes studying nonuniform pair weights and distance measures specific to subsets of sequences. It does not ask for the single-anchor restriction, or for a complete classification of every weighted alignment problem. Altschul–Lipman (1989), p. 199, explicitly defines sum-of-pairs alignment with separately calculated pairwise projection costs and different pair weights. The official NCBI MSA description confirms an implemented weighted sum algorithm using Altschul–Carroll–Lipman’s tree-based weighting. [Original question](https://doi.org/10.1137/0148063), [Altschul–Lipman](https://doi.org/10.1137/0149012), [NCBI MSA](https://www.ncbi.nlm.nih.gov/research/staff/schaffer/msa/)

Manthey’s primary manuscripts prove prior binary-weight hardness and hardness for arbitrary metrics on a binary alphabet. Section 3.1 of the arbitrary-metric paper uses a long control word and separate nonsingleton vertex and edge words. Their lengths are bounded for each fixed scoring metric, but there are many nonsingleton words. This does not establish the present restriction with only one nonsingleton row. Takács–Grolmusz treats unweighted equally short rows: singleton rows under an arbitrary common metric and length-two rows under the unit metric. [Manthey (2003)](https://ris.utwente.nl/ws/portalfiles/portal/6538706/Manthey03non.pdf), [Manthey (2005)](https://ris.utwente.nl/ws/files/275801305/Manthey2003non_approximability.pdf), [Takács–Grolmusz (2021)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8255854/)

Kleinberg–Tardos’s Sections 3 and 5.1, Corollary 3.4 and Theorem 5.2, supply a deterministic factor-two algorithm for uniform metric labeling with arbitrary nonnegative unary and separation costs. These are exactly the derived labeling costs here. The paper’s unused general-metric/HST approximation is not needed. [Primary author manuscript](https://www.cs.cornell.edu/home/kleinber/focs99-mrf.pdf)

Dahlhaus et al.’s primary 1992 conference version states unit-edge hardness for fixed three terminals in Theorem 3 and MAX SNP-hardness in Theorem 5. Its isolating-set Lemmas 4.2–4.3, printed p. 249, explain contraction while preserving a source optimum. The package independently gives and formalizes the needed cut comparison. The accessible author-uploaded primary PDF was read through the web PDF service; direct download failed and no local PDF hash is invented. [Author-uploaded conference paper](https://www.researchgate.net/profile/Elias-Dahlhaus/publication/221591875_The_Complexity_of_Multiway_Cuts_Extended_Abstract/links/0f31753b15fca27c94000000/The-Complexity-of-Multiway-Cuts-Extended-Abstract.pdf)

The ACL tree-weighting paper was checked through its primary abstract and official implementation description; its image-only author PDF was located but is not claimed as a full-paper reading. The local library folder named `altschul1989` contains the different paper *Gap Costs for Multiple Sequence Alignment*. It was not used as the ACL weighting source. Exact local source paths, reviewed locators and reading limits are in the source receipt. [ACL primary record](https://pubmed.ncbi.nlm.nih.gov/2760928/)

## Exact model and completed proofs

The anchor is nonempty and may repeat symbols. Every other row consists of one letter, possibly absent from the anchor. A row pair carries a nonnegative weighted metric on letters and the gap. Zero pair weights are allowed. Formal `metricCost` permits the resulting degenerate metrics. Placements retain increasing anchor columns and one singleton column per row; globally empty columns are harmless because their score is zero.

The same map sends all singleton columns to representative occurrences of anchor symbols. It preserves existing coincidences. Merging previously separated singleton letters cannot increase a metric score, and an off-anchor singleton can be moved to an anchor letter by the triangle inequality. The actual finite column sums are evaluated before using these comparisons; no assumed normalization oracle is introduced. Evaluating the canonical placement gives precisely the stated nonnegative unary and uniform separation energy.

For hardness the anchor is exactly `012`. All graph vertices and edge subdivisions carry `0`; terminal pins carry their terminal letter. The bridge `hardScore_as_score` proves that the original raw gadget score is exactly an instance of the original general column score. Separate proved unit-score identities reduce it to the finite natural-number gadget expression. Auxiliary minimization, actual terminal updates, decoding of an arbitrary raw placement and attainment of both infima then establish the original optimum equality.

The formal graph is a list, retaining parallel-edge occurrences. Its theorems also allow loops. The paper’s binary-pair-weight construction uses loop-free source graphs and discards loops during contraction, so each occurrence has its own subdivision row and each supported row pair appears once. The broader list-based score identities remain valid for loop-containing lists; they do not claim binary physical pair weights for such lists.

| Original targets | Exact coverage |
| --- | --- |
| `capacity_nonnegative`, `snap_pair` | Triangle-inequality capacity and common-map coincidence comparison. |
| `normalization`, `canonical_score` | Actual raw alignment normalization and exact canonical energy, including off-anchor letters. |
| `binary_cut`, `two_approximation` | Cut-energy identity and conditional arithmetic transfer of a rounding guarantee. |
| `isolating_normalization`, `partition_boundaries`, `degree_sum`, `recolor_cost` | Actual graph cut comparison and boundary counts; `degree_sum` retains the original explicit reduced-isolating-degree premise. |
| `pin_value`, `graph_edge_value`, `auxiliary_minimum` | Local gadget minima, attainment and lower bound for the original canonical column score. |
| `decoded`, `hardness_identity`, `reduction_constants` | Actual arbitrary-placement decoding, exact optimum identity and the original L-reduction arithmetic constants. |

All six original implementation admissions are completed. Published max-flow and metric-labeling algorithms, the complete repeated-contraction program, rational-input bit bounds and NP/MAX SNP language encodings are outside the 16 original Lean targets. The source algorithms and reductions are reviewed manuscript arguments, not custom axioms of the formal proof. This boundary is stated in README, metadata and the PDF. It does not force a complete manuscript answer into the Partial category.

## Original fidelity and verification

All 48 original Results, Challenge and Solution theorem headers are byte-identical to raw PR head `2dbc480f3b65b46d3568218cd404233709d71f16`. The original compiler pin, Lake configuration, manifest, Comparator configuration and Solution are unchanged. Nine reused dependency checkouts match the original manifest revisions exactly. There is no compiler port or changed theorem assumption.

Two mechanical repairs were required in both Defs and the independent Challenge: the unavailable `OrderEmbedding.refl` spelling becomes the identical identity embedding `(OrderIso.refl _).toOrderEmbedding`; parentheses keep both addends of each `hardScore` summation inside its bound variable’s scope. The raw draft otherwise leaves `j` and `a` unbound. The manuscript, comments and actual score equations uniquely specify this intended sum. No mathematical model is substituted. The complete repaired definition block matches the independent Challenge byte for byte. [Fidelity receipt](../checks/target-fidelity.json)

The full pinned build and all 16 target axiom audits passed in batch 3964. The enforcing whole-library audit imports every library module with its proofs and checks 214 declarations, including private and generated helpers. Only `propext`, `Classical.choice` and `Quot.sound` occur. The actual originally configured NanoDa and Lean default kernels both accepted with captured exit code zero. [Kernel receipt](../checks/kernel-verification.json)

Proof-constant traversal covers all 16 original targets and the three manuscript theorem groups. The hardness proof reaches normalization exactly as its explicit Theorem 1 citation requires; there are no numbered-result route differences. The original three theorem statements and three proof environments are preserved byte for byte. [Routes](../checks/runtime/route-check.txt)

The unchanged independent checker passed 160 raw alignment grids, 130 exact cuts, 100 actual isolating contractions, 11,556 reduction labelings and one complete raw gadget grid. It verifies returned alignments spell the original strings and have their reported column score. It also checks contraction optima, distinct supported row pairs, degree sums, repaired-label bounds and the full gadget optimum. These finite checks supplement the general Lean and manuscript proofs. [Independent output](../checks/runtime/independent-checks.txt)

## Independent reader pass and catalogue scope

A separate reader pass began with the complete original manuscript and original target/model signatures. It checked the column map, absent-anchor symbols, triangle inequalities, cut capacities, contraction preservation, terminal degrees, actual pin formula, constants 14 and 1/2, zero source optimum and polynomial row counts. No counterexample or missing mathematical hypothesis was found.

The bounded catalogue and canonical draft search found this package and its archived PR 577 provenance copy, with no independent duplicate of the complete single-anchor threshold. Other weighted and short-alignment results have the different scopes described above. No complete matching published single-anchor classification was verified; this is a bounded search, not a global novelty claim.

Recommended treatment: historical weighted-variant direction **Literature** (published answers verified), our stated single-anchor extension **Claimed**, proof artifact **Verified**. The result leaves unrestricted weighted metric classification and the unweighted metric PTAS problem outside its claim. The coordinating agent owns catalogue decisions and final publication review.

The coordinating agent independently repeated the original pinned full build and all 16 target audits in batch 3679, the 214-declaration enforcing audit, and both actual configured Comparator kernels; each process exited zero. The original Carrillo–Lipman p. 1081 and Altschul–Lipman p. 199 were reread directly from their PDFs to verify the historical scope. The [coordinator receipt](../checks/root-verification.json) binds this replay to the current proof files.
