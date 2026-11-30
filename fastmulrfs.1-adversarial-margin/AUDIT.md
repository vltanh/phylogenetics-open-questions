# Mathematical and source audit

## Source model

Primary source: Molloy and Warnow (2020), DOI [10.1093/bioinformatics/btaa444](https://doi.org/10.1093/bioinformatics/btaa444), especially Sections 2.1–2.4, Theorem 2, Section 3, Theorem 6, and Conjecture 7. Full text: [PMC7355287](https://pmc.ncbi.nlm.nih.gov/articles/PMC7355287/).

The source's compression removes edges separating repeated species labels and keeps one copy per species. Its objective counts distinct compatible splits, not copy-weighted split occurrences. The default constrained search space contains the splits of every complete compressed family. Extra splits are permitted. Our proof requires inclusion of the true splits, never exact convergence of the search space to the truth.

The source defines a broad model with gene- and edge-specific duplication and loss probabilities below one. Independence of families is explicit in our positive theorem and our counterexample. An independent Bernoulli single-duplication process on the ancestral `abc` edge satisfies those stated generic conditions. No claim is made that its special two-history distribution equals a fixed homogeneous birth–death process.

The split representation is exact for the RF objective. Candidate binary trees have the same number of internal splits; restrictions can merge splits, and the image-difference inequality handles those collisions. Trivial restricted splits cannot contribute to the internal-split observation set. All arguments remain valid with missing taxa and arbitrary copy counts before compression.

## Proof boundaries checked

1. **No assumed margin.** `score_gain_le` derives the per-family influence bound from finite image and intersection counts.
2. **Search-space availability.** `truth_in_search_space` derives inclusion from actual positive witness weights. `estimator_correct` uses the published exact-optimization guarantee once a full witness is present.
3. **No assumed concentration.** `expectation` defines exact finite categorical product probabilities; `tail_le_moment` proves their tilt bound recursively. `familyExpectation` constructs actual observation product laws, and `category_pushforward` derives the categories. `estimator_iid_consistent` is convergence of actual selected-split-system error probabilities.
4. **Literal GDL examples.** The multrees are explicit. `complementary_losses_realize_alternative` prunes an actual copy-indexed duplicated tree and erases copy tags, rather than simply defining the wrong quartet as the output.
5. **Actual decision-theoretic obstruction.** `worldLaw` is a normalized product law on compressed observations; `worldLaw_star_mass` computes its common atom. `common_atom_error_bound` proves the lower bound for randomized decisions, and `nonidentical_selector_obstruction` proves impossibility for actual selectors under the two laws.
6. **No hidden proof imports.** The Challenge imports only `FastMulRFS.Defs`. Its inline structure-validity proofs establish normalization/nonnegativity of model definitions; no research-result proof module is imported.
7. **Sharpness scope.** The `p-q` threshold is sharp over arbitrary mixtures of valid histories with given clean/adversarial masses. Homogeneous birth–death parameter-space sharpness is unproved.

## Birth–death extension (November 29, 2026)

Primary references: [Arvestad–Lagergren–Sennblad (2009), DOI 10.1145/1502793.1502796](https://doi.org/10.1145/1502793.1502796), and [Rasmussen–Kellis (2011), DOI 10.1093/molbev/msq189](https://doi.org/10.1093/molbev/msq189). The latter's [author-hosted PDF](https://compbio.mit.edu/publications/Rasmussen_MolecularBiologyAndEvolution_11.pdf), Equations 7–8 and 11, supplies the endpoint transitions and independent-lineage generating-function background.

`BoundaryHistory` uses actual capped internal boundaries, extinct subtrees, and arbitrary monochromatic terminal copy genealogies. Contextual edge cuts prove compression equals a loss-only pruning; completeness gives the true species split set. No compatible-output predicate is assumed in this structural proof.

`bd_endpoint_recursion` derives all four local formulas from endpoint count sums; `familyExpectation_all` derives powers from independent finite product laws. `bd_recursion_from_endpoints` assembles the local calculations over the entire finite tree. Its premises are classical single-edge distribution identities and independent branching, not a global assumed consistency condition. The final estimator transfer states the resulting event-marginal identities transparently.

`bd_event_probability_bounds` uses the actual finite joint law of observations and latent event flags, with no independence between them. `conditionedLaw` is explicitly normalized and handles extinction or taxon-coverage filtering when complete capped witnesses are retained. The no-loss PGF sums every endpoint copy count.

The arithmetic O(n) traversal bound and critical-rate continuity are mathematical arguments in the paper. The draft does not construct the continuous-time Markov chain in Lean or claim a formal runtime/roundoff proof. The executable's ordinary floating-point results are illustrative numerical evaluations, not interval certificates.

Independent checks record 192 kernel comparisons against a separately uniformized killed Markov generator, six whole-tree comparisons, and 15,000 continuous-time genealogies, including three adverse cases. All history-event/compression implications passed separate graph-cut checks. The parent independently reviewed the boundary-history and birth–death source, the complete-tree recursion, and the manuscript.

## Literature and novelty check

Primary searches on 2026-11-29 included exact `FastMulRFS Conjecture 7`, adversarial consistency, and later 2025/2026 mentions. The 2022 DISCO and SpeciesRax papers still describe the no-adversarial guarantee. No later primary proof of Conjecture 7 or explicit FastMulRFS birth–death rate region was located. This is a bounded literature search, not a certification of novelty. The RF optimization and compression principles are explicitly attributed to prior work.

- Vachaspati and Warnow (2017), [FastRFS, DOI 10.1093/bioinformatics/btw600](https://doi.org/10.1093/bioinformatics/btw600).
- Willson et al. (2022), [DISCO, DOI 10.1093/sysbio/syab070](https://doi.org/10.1093/sysbio/syab070).
- Morel et al. (2022), [SpeciesRax, DOI 10.1093/molbev/msab365](https://doi.org/10.1093/molbev/msab365).

## Review and execution record

The research agent reviewed the proof and source, the parent agent independently reviewed the mathematics and pinned Mathlib APIs, and a separate GDL research agent reread the original model and audited the manuscript and principal modules. No mathematical gap was reported. The expanded nine-page PDF was rendered and every page was independently inspected by the parent. Exact finite checks and static admission/signature/metadata checks pass.

Lean source is **uncompiled**. `sorry_count: 0` records the absence of admitted development proofs, excluding the intentional Challenge holes; it is not a kernel-verification claim. The metadata's `proved` statement status means a completed source proof is supplied. No executed kernel axiom report, Comparator report, or NanoDa report exists. No Palomar submission was made.
