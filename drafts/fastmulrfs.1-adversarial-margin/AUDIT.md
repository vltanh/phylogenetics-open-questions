# Current pinned verification and source fidelity

**Partial scope retained.** Partial answer to fastmulrfs.1: finite split margins and probability/estimator transfers, explicit sufficient birth–death rate regions, a nonidentical information obstruction, and an IID branch-dependent seven-taxon counterexample to an absolute threshold on adverse probability alone. The source conjecture does not quantify the threshold relative to informative signal; globally homogeneous rates and sharper signal-relative guarantees remain open.

The full original pinned Lean 4.37.0-rc1 / Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` build passes in **batch 7162**, with all **82 original target axiom checks**. The explicit import-all inventory includes **24 library modules plus Solution**, including all seven finite-data/count helpers. The enforcing audit checks **1,107 public/private/generated declarations**, permitting only `propext`, `Classical.choice`, `Quot.sound`. Actual **con-ron verifies 17,559 exported declarations in --verified mode**, and NanoDa and Lean accept. Only independent Challenge specifications contain intentional placeholders.

Con-ron's default concurrent workers exceeded the enforced 9 GiB limit. The completed full check uses **--verified --jobs=1** with unchanged Nat pins, target list and axiom policy; the portable Comparator configuration records it. NanoDa and Lean run with the same standard axiom policy. No checker whitelist, trusted mode, sandbox bypass or kernel-result substitution is used.

## Faithful compiler repairs

Uniform module/public exposure and exact import-all auditing retain the original interfaces. The original Σ and hΣ identifier names are quoted, and two typed singleton split literals are parenthesized: nine old library/Challenge/Solution headers differ only by these three parser restorations; the other 307 are byte-identical. BoundaryHistory originally declared Type0 despite α:Type*; Type_ infers the required result universe without restricting α, preserving every constructor and original theorem quantifier. Missing section/noncomputable annotations, explicit constructor/instance inference, finite-sum/field algebra, order API calls and decision-instance equalities are repaired along the original argument. All original model equations, mathematical hypotheses, pins/Lakefile and the 82 target names/policy are retained. The original 2,700-history counts are verified through 15 exact first-merger rows of 180 histories each; all 75 row certificates and their assembly are kernel-checked in a linear module chain. No native evaluator, supplied count oracle, admission or custom axiom was added.

The [fidelity report](checks/source-fidelity.json) records all **316 original headers** (152 library and 164 specification/wrapper headers), distinguishing the nine parser restorations from the 307 byte-identical headers. The two original model files compare exactly after the explicitly listed syntax, visibility, section and universe repairs. All **28 original manuscript statement/proof environments** are byte-identical. Verification prose and the PDF are refreshed. [The current source/evidence record](checks/build-repair-verification.json) lists every Lean source hash; [portable logs](checks/integration-evidence) include raw/normalized SHA receipts.

## Routes and exact scope

The original finite-law counterexample uses SingletonYHKContract, listing exact event/split marginals, the defect PGF and complete-rival witness mass. Lean derives the literal counts, cancellation, positive score drift and actual-selector inconsistency. The continuous-time process and proof that its pushforward realizes the contract remain manuscript/classical-background bridges. The rate transfer likewise takes the original compression/event and endpoint identities as explicit premises. The capped-history compression theorem is independently proved. No continuous-time construction, formal runtime or floating-point accuracy theorem is claimed.

The route inventory maps finite cores associated with all **14 numbered paper results**. Five source-specific route differences are recorded in [docs/route_differences.tsv](docs/route_differences.tsv), including the explicit compression-to-continuous-time bridge boundary; two additional differences are explained by route closure. This is not a claim that every unconditional continuous-time consequence in the manuscript has been formalized. The original mathematical argument and explicit contract premises are retained.

## Executed companion checks and source review

The independent checks pass: 450 restrictions, 6,750 influences, 27,000 profiles, 727 rational probability cases, five literal genealogies and 101 telescope products; 192 independently uniformized generator comparisons, six whole-tree recursions and 15,000 simulated genealogies; 2,700 independent ranked histories, 128 restrictions, 63 partial histograms, 36 exact PGF checks and three rational parameter cases. These checks supplement the general proofs. These mathematical checkers do not themselves run Lean; their reports point to the separate current compilation/kernel record in build-repair-verification.json.

The original primary source, YHK sampling/exchangeability and birth–death background were reviewed; [checks/source-review.json](checks/source-review.json) links the exact scope and primary sources. A bounded primary search found no verified complete later answer. No exhaustive novelty certification, complete verified-literature resolution, human endorsement or Literature/Solved promotion is claimed. Exactly one current whole-contribution package is listed under this question ID.

## Reproduce

From `lean/`: `lake build`; `lake env lean scripts/Audit.lean`; `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. Run the original three Python checkers from the package directory, then `checks/audit.py` and `checks/verify_package.py` with PyYAML/jsonschema installed. The included official v0.4 schema is validated. `checks/package.py` produces the deterministic archive and checksum manifest; repeated archive hashes and every ZIP/source member are checked. TSV columns are preserved; only trailing whitespace in prose logs is normalized, with raw SHA receipts.

The PR remains open and Partial. No catalogue edits, staging, commits, PR updates, external submission or acceptance are performed by this package verifier.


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
6. **No hidden proof imports.** The Challenge imports only `FastMulRFS.CounterexampleDefs`, which imports the original pure `FastMulRFS.Defs`. Its inline structure-validity proofs establish normalization/nonnegativity of model definitions; neither definitions module imports a research-result proof module.
7. **Sharpness scope.** The `p-q` threshold is sharp over arbitrary mixtures of valid histories with given clean/adversarial masses. Homogeneous birth–death parameter-space sharpness is unproved.

## Birth–death extension (November 29, 2026)

Primary references: [Arvestad–Lagergren–Sennblad (2009), DOI 10.1145/1502793.1502796](https://doi.org/10.1145/1502793.1502796), and [Rasmussen–Kellis (2011), DOI 10.1093/molbev/msq189](https://doi.org/10.1093/molbev/msq189). The latter's [author-hosted PDF](https://compbio.mit.edu/publications/Rasmussen_MolecularBiologyAndEvolution_11.pdf), Equations 7–8 and 11, supplies the endpoint transitions and independent-lineage generating-function background.

`BoundaryHistory` uses actual capped internal boundaries, extinct subtrees, and arbitrary monochromatic terminal copy genealogies. Contextual edge cuts prove compression equals a loss-only pruning; completeness gives the true species split set. No compatible-output predicate is assumed in this structural proof.

`bd_endpoint_recursion` derives all four local formulas from endpoint count sums; `familyExpectation_all` derives powers from independent finite product laws. `bd_recursion_from_endpoints` assembles the local calculations over the entire finite tree. Its premises are classical single-edge distribution identities and independent branching, not a global assumed consistency condition. The final estimator transfer states the resulting event-marginal identities transparently.

`bd_event_probability_bounds` uses the actual finite joint law of observations and latent event flags, with no independence between them. `conditionedLaw` is explicitly normalized and handles extinction or taxon-coverage filtering when complete capped witnesses are retained. The no-loss PGF sums every endpoint copy count.

The arithmetic O(n) traversal bound and critical-rate continuity are mathematical arguments in the paper. The draft does not construct the continuous-time Markov chain in Lean or claim a formal runtime/roundoff proof. The executable's ordinary floating-point results are illustrative numerical evaluations, not interval certificates.

Independent checks record 192 kernel comparisons against a separately uniformized killed Markov generator, six whole-tree comparisons, and 15,000 continuous-time genealogies, including three adverse cases. All history-event/compression implications passed separate graph-cut checks. The parent independently reviewed the boundary-history and birth–death source, the complete-tree recursion, and the manuscript.

## Concrete IID counterexample continuation

**Question status: Partial. Claimed result:** no absolute positive adverse-probability threshold suffices, even on the fixed seven-taxon tree specified in the paper. The genuine parameter construction starts with one root gene, uses an ordinary ingroup ancestral branch rather than an unstated stem, and allows branch-dependent rates as in the original source. The adverse probability tends to zero both before and after empty-family filtering. Globally homogeneous rates, and a vanishing adverse probability after complete-coverage filtering, are outside this claim.

The author's [preprocessing script](https://github.com/ekmolloy/fastmulrfs/blob/master/python-tools/preprocess_multrees_v3.py), inspected at blob `4c4078a526d8a9dd4f0bdb752f2b6db143454aca`, also discards compressed families with fewer than four species. Such families have zero score difference and cannot be complete seven-species witnesses, so this filtering does not restore consistency. Our vanishing adverse-probability bound uses the raw or nonempty-family denominator; it is not a bound conditional on this additional four-species filter.

Classical topology source: Zhu, Degnan and Steel (2011), [DOI 10.1016/j.tpb.2011.03.002](https://doi.org/10.1016/j.tpb.2011.03.002), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/clans.pdf). Section 3 gives YHK topology equivalence, exchangeability and sampling consistency. Sections 4 and 6 give clade and clan formulas, independently confirming the six-tip enumeration.

The source audit checks the following substantive boundaries:

1. The two actual candidate split sets differ in exactly one split. The resulting `[-1,1]` bound holds even when the coupling changes the observed taxon set.
2. `partial_exchangeable_cancellation` derives cancellation from the actual restricted candidate split sets and common pair-split marginals, partitioned by the retained species set. It does not assume a zero total partial-family mean.
3. `full_six_expectation` derives the sixth-count contribution from two literal split indicators, the 2,700-history counts, and the distinct-mark factor. It does not assume a positive drift.
4. `defect_bound` starts from the exact geometric PGF of the event that any ancestral copy retains multiple species or the outgroup survives. It derives the `16/C⁷` bound. `adverse_event_cover` derives the adverse-probability bound from the four-copy tail and empty ideal split sets.
5. `rivalCount=2` is computed over actual rooted genealogies. The complete-rival witness has an explicit positive valid-history lower bound, so the default split search space includes the rival with probability tending to one.
6. `estimator_true_probability_bound` uses the actual integer score-difference categories and an independent family product law. The two geometric terms represent nonpositive empirical drift and absence of a complete rival witness. `seven_taxon_inconsistent` proves the actual selector's true-tree probability tends to zero.
7. `retained_seven_taxon_inconsistent` handles normalization after discarded zero-score observations. The final quantifier theorem permits arbitrarily small adverse probability while holding the two candidate trees fixed.

The numbered finite-law statements explicitly assume `SingletonYHKContract`. That contract lists actual split/event marginals, exchangeability-derived common split masses, the defect PGF and the complete-rival history lower bound. The paper separately derives it for the continuous-time process from standard pure-birth transitions, independent terminal survival and the cited sampling theorem. Lean does **not** construct the process or prove its pushforward realizes the contract. This is an explicit formalization boundary, not an axiom or an implicit claim of full continuous-time verification.

The independent graph-cut checker confirms all 2,700 histories, all 128 taxon restrictions, 63 partial-species histograms, four binomial models, 36 exact rational PGF identities, and three rational parameter cases. At `C=10000` it confirms the conservative gap `3919/75937500000000000000000000000 > 0`. No large-population simulation or copy-count truncation is used for this certificate.

## Literature and novelty check

Primary searches on 2026-11-29 included exact `FastMulRFS Conjecture 7`, adversarial consistency, and later 2025/2026 mentions. The 2022 DISCO and SpeciesRax papers still describe the no-adversarial guarantee. No later primary proof of Conjecture 7 or explicit FastMulRFS birth–death rate region was located. This is a bounded literature search, not a certification of novelty. The RF optimization and compression principles are explicitly attributed to prior work.

The continuation also searched for FastMulRFS inconsistency and birth–death counterexamples and reopened the original model and the YHK primary source. No prior primary proof of this small-adverse parametric counterexample was located. Specialist novelty review remains necessary.

- Vachaspati and Warnow (2017), [FastRFS, DOI 10.1093/bioinformatics/btw600](https://doi.org/10.1093/bioinformatics/btw600).
- Willson et al. (2022), [DISCO, DOI 10.1093/sysbio/syab070](https://doi.org/10.1093/sysbio/syab070).
- Morel et al. (2022), [SpeciesRax, DOI 10.1093/molbev/msab365](https://doi.org/10.1093/molbev/msab365).

## Review and execution record

The research agent reviewed the proof and source, the parent agent independently reviewed the mathematics and pinned Mathlib APIs, and a separate GDL research agent reread the original model and audited the earlier manuscript and principal modules. No mathematical gap was reported. The previous nine-page PDF was rendered and every page was independently inspected by the parent. The expanded thirteen-page PDF was rendered and every page was inspected by the research agent; the parent independently inspected its opening page and new counterexample/correspondence pages 8–13. The parent reviewed all seven new counterexample modules, the split/marginal and estimator bridges, and the cited YHK sampling-consistency statement. Exact finite checks and static admission/signature/metadata checks pass with 82 matched targets and no development admissions.

Current pinned build and independent kernel checks pass, as recorded above. The preceding paragraphs retain the original mathematical review provenance. No external Palomar submission or human peer review is claimed.
